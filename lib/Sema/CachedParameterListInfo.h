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
  auto &entry =
      cache.map[{owner, (unsigned(params.size()) << 1) | unsigned(skipCurriedSelf)}];
  if (!entry)
    entry = std::make_unique<ParameterListInfo>(params, owner,
                                                skipCurriedSelf);
  return *entry;
}

} // end namespace constraints
} // end namespace swift

#endif
