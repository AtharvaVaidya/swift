//===--- CachedParameterListInfo.h - Memoized ParameterListInfo -*- C++ -*-===//
//
// This source file is part of the Swift.org open source project
//
// Licensed under Apache License v2.0 with Runtime Library Exception
//
// See https://swift.org/LICENSE.txt for license information
// See https://swift.org/CONTRIBUTORS.txt for the list of Swift project authors
//
//===----------------------------------------------------------------------===//

#ifndef SWIFT_SEMA_CACHEDPARAMETERLISTINFO_H
#define SWIFT_SEMA_CACHEDPARAMETERLISTINFO_H

#include "swift/AST/ASTContext.h"
#include "swift/AST/Types.h"
#include "llvm/ADT/DenseMap.h"
#include <memory>
#include <utility>

namespace swift {
namespace constraints {

/// Returns the ParameterListInfo for \p params of \p owner.
///
/// ParameterListInfo only depends on the parameter owner, on whether its
/// curried self is skipped and on the number of parameters, yet the solver
/// recomputes it for every overload choice each time it matches call
/// arguments (disjunction pruning, label filtering, argument matching,
/// ranking). Memoize it for the lifetime of the ASTContext.
inline const ParameterListInfo &
getCachedParameterListInfo(ASTContext &ctx,
                           ArrayRef<AnyFunctionType::Param> params,
                           const ValueDecl *owner, bool skipCurriedSelf) {
  struct Cache {
    ASTContext *ctx = nullptr;
    llvm::DenseMap<std::pair<const ValueDecl *, unsigned>,
                   std::unique_ptr<ParameterListInfo>>
        map;
  };
  static thread_local Cache cache;
  if (cache.ctx != &ctx) {
    cache.map.clear();
    cache.ctx = &ctx;
    ASTContext *registered = &ctx;
    ctx.addCleanup([registered] {
      if (cache.ctx == registered) {
        cache.map.clear();
        cache.ctx = nullptr;
      }
    });
  }
  std::pair<const ValueDecl *, unsigned> key = {
      owner, (unsigned(params.size()) << 1) | unsigned(skipCurriedSelf)};
  auto found = cache.map.find(key);
  if (found != cache.map.end())
    return *found->second;
  // Building the info evaluates requests that can come back here and grow
  // the map, so insert only once it is built. The returned reference is to
  // the heap-allocated info, which does not move when the map grows.
  auto info =
      std::make_unique<ParameterListInfo>(params, owner, skipCurriedSelf);
  auto &entry = cache.map[key];
  if (!entry)
    entry = std::move(info);
  return *entry;
}

} // end namespace constraints
} // end namespace swift

#endif
