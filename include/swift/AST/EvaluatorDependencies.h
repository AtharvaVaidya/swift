//===--- EvaluatorDependencies.h - Auto-Incremental Dependencies -*- C++ -*-===//
//
// This source file is part of the Swift.org open source project
//
// Copyright (c) 2014 - 2020 Apple Inc. and the Swift project authors
// Licensed under Apache License v2.0 with Runtime Library Exception
//
// See https://swift.org/LICENSE.txt for license information
// See https://swift.org/CONTRIBUTORS.txt for the list of Swift project authors
//
//===----------------------------------------------------------------------===//
//
// This file defines data structures to support the request evaluator's
// automatic incremental dependency tracking functionality.
//
//===----------------------------------------------------------------------===//

#ifndef SWIFT_AST_EVALUATOR_DEPENDENCIES_H
#define SWIFT_AST_EVALUATOR_DEPENDENCIES_H

#include "swift/AST/AnyRequest.h"
#include "swift/AST/DependencyCollector.h"
#include "swift/AST/RequestCache.h"
#include "swift/Basic/NullablePtr.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SetVector.h"
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/SmallVector.h"
#include <memory>
#include <iterator>
#include <vector>

namespace swift {

class SourceFile;

namespace evaluator {

namespace detail {
// Remove this when the compiler bumps to C++17.
template <typename...> using void_t = void;
} // namespace detail

// A \c DependencySource is currently defined to be a primary source file.
//
// The \c SourceFile instance is an artifact of the current dependency system,
// and should be scrapped if possible. It currently encodes the idea that
// edges in the incremental dependency graph invalidate entire files instead
// of individual contexts.
using DependencySource = swift::NullablePtr<SourceFile>;

/// The references recorded while evaluating one request, in the order they
/// were added: each item is either a reference or the recorded references of
/// a request that was evaluated or replayed meanwhile. Recorded references
/// are immutable, so replaying a request only has to point at them; they are
/// expanded (keeping the first occurrence of each reference) only once per
/// primary file, when a dependency source request finishes.
struct RecordedReferences {
  struct Item {
    /// If set, this item stands for all of these nested references.
    const RecordedReferences *nested;
    /// Otherwise, the reference itself.
    DependencyCollector::Reference ref;

    static Item forNested(const RecordedReferences *nested) {
      return {nested, DependencyCollector::Reference::empty()};
    }
    static Item forReference(const DependencyCollector::Reference &ref) {
      return {nullptr, ref};
    }
    bool isSameAs(const Item &other) const {
      if (nested || other.nested)
        return nested == other.nested;
      return DependencyCollector::Reference::Info::isEqual(ref, other.ref);
    }
  };

  std::vector<Item> items;
};

/// A \c DependencyRecorder is an aggregator of named references discovered in a
/// particular \c DependencyScope during the course of request evaluation.
class DependencyRecorder {
  friend DependencyCollector;

public:
  using RecordedItem = RecordedReferences::Item;

private:
  /// Whether we are performing an incremental build and should therefore
  /// record request references.
  bool shouldRecord;

  struct FileReferences {
    llvm::SetVector<DependencyCollector::Reference,
                    llvm::SmallVector<DependencyCollector::Reference>,
                    llvm::DenseSet<DependencyCollector::Reference,
                                   DependencyCollector::Reference::Info>>
        refs;

    /// Recorded references already expanded into \c refs.
    llvm::DenseSet<const RecordedReferences *> expanded;
  };

  /// References recorded while evaluating a dependency source request for each
  /// source file. This map is updated upon completion of a dependency source
  /// request, and includes all references from each downstream request as well.
  llvm::DenseMap<SourceFile *, FileReferences> fileReferences;

  /// References recorded while evaluating each request. This map is populated
  /// upon completion of each request, and includes all references from each
  /// downstream request as well. Note that uncached requests don't appear as
  /// keys in this map; their references are charged to the innermost cached
  /// active request.
  RequestReferences requestReferences;

  struct ActiveReferences {
    std::vector<RecordedItem> items;
    /// Nested recorded references and references already in \c items. Adding
    /// them again would not change the expansion.
    llvm::SmallPtrSet<const RecordedReferences *, 4> nested;
    llvm::SmallDenseSet<DependencyCollector::Reference, 2,
                        DependencyCollector::Reference::Info>
        refs;
  };

  /// Stack of references from each cached active request. When evaluating a
  /// dependency sink request, we update the innermost entry. Upon completion
  /// of a request, its references are added to the next innermost entry.
  std::vector<ActiveReferences> activeRequestReferences;

  /// Owns every recorded set of references.
  std::vector<std::unique_ptr<RecordedReferences>> allRecordedReferences;

  struct Capture {
    size_t depth;
    std::vector<RecordedItem> *out;
  };

  /// Active captures of the items added to the innermost active request.
  llvm::SmallVector<Capture, 2> captures;

#ifndef NDEBUG
  /// Used to catch places where a request's writeDependencySink() method
  /// kicks off another request, which would break invariants, so we
  /// disallow this from happening.
  bool isRecording = false;
#endif

  void noteAdded(const RecordedItem &item) {
    for (auto &capture : captures)
      if (capture.depth == activeRequestReferences.size())
        capture.out->push_back(item);
  }

  void addNested(const RecordedReferences *nested) {
    noteAdded(RecordedItem::forNested(nested));
    auto &active = activeRequestReferences.back();
    if (active.nested.insert(nested).second)
      active.items.push_back(RecordedItem::forNested(nested));
  }

  void addReference(const DependencyCollector::Reference &ref) {
    noteAdded(RecordedItem::forReference(ref));
    auto &active = activeRequestReferences.back();
    if (active.refs.insert(ref).second)
      active.items.push_back(RecordedItem::forReference(ref));
  }

  /// Add the expansion of \p recorded to \p file.
  void expandInto(FileReferences &file, const RecordedReferences *recorded);

public:
  DependencyRecorder(bool shouldRecord) : shouldRecord(shouldRecord) {}

  /// Whether dependency recording is enabled.
  bool isRecordingEnabled() const { return shouldRecord; }

  /// Whether references are currently being added to an active request.
  bool hasActiveReferences() const {
    return shouldRecord && !activeRequestReferences.empty();
  }

  /// Start appending to \p out, in order, every item that is added to the
  /// innermost active request (including ones it already contains), so a
  /// caller that memoizes some work can later replay its references with
  /// replayReferences().
  void beginCapture(std::vector<RecordedItem> &out) {
    captures.push_back({activeRequestReferences.size(), &out});
  }

  void endCapture() { captures.pop_back(); }

  /// Add \p items, in order, to the innermost active request.
  void replayReferences(ArrayRef<RecordedItem> items) {
    if (!shouldRecord || activeRequestReferences.empty())
      return;
    for (const auto &item : items) {
      if (item.nested)
        addNested(item.nested);
      else
        addReference(item.ref);
    }
  }

  /// Push a new empty entry onto the activeRequestReferences stack.
  template<typename Request>
  void beginRequest();

  /// Pop the activeRequestReferences stack, and record its references
  /// in the requestReferences map, as well as in the next innermost entry in
  /// activeRequestReferences.
  template<typename Request>
  void endRequest(const Request &req);

  /// When replaying a request whose value has already been cached, we need
  /// to update the innermost entry in the activeRequestReferences stack.
  template<typename Request>
  void replayCachedRequest(const Request &req);

  /// Upon completion of a dependency source request, we update the
  /// fileReferences map.
  template<typename Request>
  void handleDependencySourceRequest(const Request &req,
                                     SourceFile *source);

  /// Clear the recorded dependencies of a request, if any.
  template<typename Request>
  void clearRequest(const Request &req);

private:
  /// Add an entry to the innermost entry on the activeRequestReferences stack.
  /// Called from the DependencyCollector.
  void recordDependency(const DependencyCollector::Reference &ref);

public:
  using ReferenceEnumerator =
      llvm::function_ref<void(const DependencyCollector::Reference &)>;

  /// Enumerates the set of references associated with a given source file,
  /// passing them to the given enumeration callback.
  ///
  /// Only makes sense to call once all dependency sources associated with this
  /// source file have already been evaluated, otherwise the map will obviously
  /// be incomplete.
  ///
  /// The order of enumeration is completely undefined. It is the responsibility
  /// of callers to ensure they are order-invariant or are sorting the result.
  void enumerateReferencesInFile(const SourceFile *SF,
                                 ReferenceEnumerator f) const ;
};

template<typename Request>
void evaluator::DependencyRecorder::beginRequest() {
  if (!shouldRecord)
    return;

  if (!Request::isEverCached && !Request::isDependencySource)
    return;

  activeRequestReferences.emplace_back();
}

template<typename Request>
void evaluator::DependencyRecorder::endRequest(const Request &req) {
  if (!shouldRecord)
    return;

  if (!Request::isEverCached && !Request::isDependencySource)
    return;

  // Grab all the dependencies we've recorded so far, and pop
  // the stack.
  auto items = std::move(activeRequestReferences.back().items);
  activeRequestReferences.pop_back();

  // If we didn't record anything, there is nothing to do.
  if (items.empty())
    return;

  auto recorded = std::make_unique<RecordedReferences>();
  recorded->items = std::move(items);
  const RecordedReferences *ptr = recorded.get();
  allRecordedReferences.push_back(std::move(recorded));

  // The recorded dependencies bubble up to the parent request.
  if (!activeRequestReferences.empty())
    addNested(ptr);

  // Finally, record the dependencies so we can replay them
  // later when the request is re-evaluated.
  requestReferences.insert<Request>(std::move(req), ptr);
}

template<typename Request>
void evaluator::DependencyRecorder::replayCachedRequest(const Request &req) {
  assert(req.isCached());

  if (!shouldRecord)
    return;

  if (activeRequestReferences.empty())
    return;

  auto found = requestReferences.find_as<Request>(req);
  if (found == requestReferences.end<Request>())
    return;

  addNested(found->second);
}

template<typename Request>
void evaluator::DependencyRecorder::handleDependencySourceRequest(
    const Request &req,
    SourceFile *source) {
  auto found = requestReferences.find_as<Request>(req);
  if (found != requestReferences.end<Request>()) {
    expandInto(fileReferences[source], found->second);
  }
}

template<typename Request>
void evaluator::DependencyRecorder::clearRequest(
    const Request &req) {
  requestReferences.erase(req);
}

} // end namespace evaluator

} // end namespace swift

#endif // SWIFT_AST_EVALUATOR_DEPENDENCIES_H
