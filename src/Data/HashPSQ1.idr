||| Linear mutable HashPSQ queues.
module Data.HashPSQ1

import public Data.HashPSQ1.Internal
import Data.HashPSQ
import Data.Linear.Ref1
import Data.Hashable

%hide Prelude.null
%hide Prelude.toList

%default total

||| Run a computation with an abstract store region.
export
withStore : (forall region . HashPSQStore1 s region k p v -> F1 s b)
         -> F1 s b
withStore = Data.HashPSQ1.Internal.withStore

||| Run an IO computation with an abstract store region.
export
withStoreIO : (forall region . HashPSQStore1 World region k p v -> IO b)
           -> IO b
withStoreIO = Data.HashPSQ1.Internal.withStoreIO

||| Allocate a queue from an immutable snapshot.
export
fromPSQ : HashPSQStore1 s region k p v
  -> HashPSQ k p v
  -> F1 s (HashPSQ1 s region k p v)
fromPSQ = allocateQueue

||| Allocate a queue from an immutable HashPSQ snapshot.
export
fromHashPSQ : HashPSQStore1 s region k p v
  -> HashPSQ k p v
  -> F1 s (HashPSQ1 s region k p v)
fromHashPSQ = fromPSQ

||| Allocate an empty queue.
export
empty : HashPSQStore1 s region k p v
  -> F1 s (HashPSQ1 s region k p v)
empty store = fromPSQ store Data.HashPSQ.empty

||| Allocate a singleton queue.
export
singleton : Hashable k => Ord k => Ord p => k
  -> p
  -> v
  -> HashPSQStore1 s region k p v
  -> F1 s (HashPSQ1 s region k p v)
singleton k p v store = fromPSQ store (Data.HashPSQ.singleton k p v)

||| Allocate only after successful construction; failure consumes no ID.
export
fromList : Hashable k => Ord k => Ord p => List (k, p, v)
  -> HashPSQStore1 s region k p v
  -> F1 s (Maybe (HashPSQ1 s region k p v))
fromList xs store t =
  case Data.HashPSQ.fromList xs of
    Nothing => Nothing # t
    Just q =>
      let handle # t := fromPSQ store q t
       in Just handle # t

||| Return an immutable snapshot of a queue.
export
freeze : HashPSQ1 s region k p v
  -> F1 s (Maybe (HashPSQ k p v))
freeze = queryQueue id

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
null : HashPSQ1 s region k p v
  -> F1 s (Maybe Bool)
null = queryQueue (Data.HashPSQ.null)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
size : HashPSQ1 s region k p v
  -> F1 s (Maybe Nat)
size = queryQueue (Data.HashPSQ.size)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
lookup : Hashable k => Ord k => Ord p => k
  -> HashPSQ1 s region k p v
  -> F1 s (Maybe (Maybe (p, v)))
lookup k = queryQueue (Data.HashPSQ.lookup k)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
member : Hashable k => Ord k => Ord p => k
  -> HashPSQ1 s region k p v
  -> F1 s (Maybe Bool)
member k = queryQueue (Data.HashPSQ.member k)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
notMember : Hashable k => Ord k => Ord p => k
  -> HashPSQ1 s region k p v
  -> F1 s (Maybe Bool)
notMember k = queryQueue (Data.HashPSQ.notMember k)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
findMin : Hashable k => Ord k => Ord p => HashPSQ1 s region k p v
  -> F1 s (Maybe (Maybe (k, p, v)))
findMin = queryQueue (Data.HashPSQ.findMin)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
toList : Hashable k => Ord k => Ord p => HashPSQ1 s region k p v
  -> F1 s (Maybe (List (k, p, v)))
toList = queryQueue (Data.HashPSQ.toList)

||| Query one immutable snapshot; outer Nothing means invalid handle.
export
keys : Hashable k => Ord k => Ord p => HashPSQ1 s region k p v
  -> F1 s (Maybe (List k))
keys = queryQueue (Data.HashPSQ.keys)

||| Atomically modify the queue; False means failure.
export
insert : Hashable k => Ord k => Ord p => k
  -> p
  -> v
  -> HashPSQ1 s region k p v
  -> F1 s Bool
insert k p v = modifyQueue (\q => Data.HashPSQ.insert k p v q)

||| Atomically modify the queue; False means failure.
export
delete : Hashable k => Ord k => Ord p => k
  -> HashPSQ1 s region k p v
  -> F1 s Bool
delete k = modifyQueue (\q => Data.HashPSQ.delete k q)

||| Atomically modify the queue; False means failure.
export
deleteMin : Hashable k => Ord k => Ord p => HashPSQ1 s region k p v
  -> F1 s Bool
deleteMin = modifyQueue (\q => Data.HashPSQ.deleteMin q)

||| Commit the change and return the result of that same CAS.
export
insertView : Hashable k => Ord k => Ord p => k
  -> p
  -> v
  -> HashPSQ1 s region k p v
  -> F1 s (Maybe (Maybe (p, v)))
insertView k p v = updateQueue $ \q => do
  (previous, q') <- Data.HashPSQ.insertView k p v q
  Just (q', previous)

||| Commit the change and return the result of that same CAS.
export
alter : Hashable k => Ord k => Ord p => (Maybe (p, v) -> (b, Maybe (p, v)))
  -> k
  -> HashPSQ1 s region k p v
  -> F1 s (Maybe b)
alter f k = updateQueue $ \q => do
  (result, q') <- Data.HashPSQ.alter f k q
  Just (q', result)

||| Commit the change and return the result of that same CAS.
export
alterMin : Hashable k => Ord k => Ord p
         => (Maybe (k, p, v) -> (b, Maybe (k, p, v)))
  -> HashPSQ1 s region k p v
  -> F1 s (Maybe b)
alterMin f = updateQueue $ \q => do
  (result, q') <- Data.HashPSQ.alterMin f q
  Just (q', result)

||| Commit the change and return the result of that same CAS.
export covering
atMostView : Hashable k => Ord k => Ord p => p
  -> HashPSQ1 s region k p v
  -> F1 s (Maybe (List (k, p, v)))
atMostView p = updateQueue $ \q => do
  (items, q') <- Data.HashPSQ.atMostView p q
  Just (q', items)

||| Remove a key; inner Nothing means absent, outer Nothing means failure.
export
deleteView : Hashable k => Ord k => Ord p => k
  -> HashPSQ1 s region k p v
  -> F1 s (Maybe (Maybe (p, v)))
deleteView k = updateQueue $ \q =>
  case Data.HashPSQ.lookup k q of
    Nothing => Just (q, Nothing)
    Just _ => do
      (p, v, q') <- Data.HashPSQ.deleteView k q
      Just (q', Just (p, v))

||| Remove the minimum; inner Nothing means empty, outer Nothing means failure.
export
minView : Hashable k => Ord k => Ord p => HashPSQ1 s region k p v
  -> F1 s (Maybe (Maybe (k, p, v)))
minView = updateQueue $ \q =>
  if Data.HashPSQ.null q then Just (q, Nothing)
  else do
    (k, p, v, q') <- Data.HashPSQ.minView q
    Just (q', Just (k, p, v))

||| Clear the queue atomically.
export
clear : HashPSQ1 s region k p v
  -> F1 s Bool
clear = modifyQueue (const (Just Data.HashPSQ.empty))

||| Swap distinct queues atomically; identical handles are rejected.
export
swap : HashPSQ1 s region k p v
  -> HashPSQ1 s region k p v
  -> F1 s (Maybe ())
swap = updateQueues (\x, y => Just (y, x, ()))

||| Move a binding atomically, replacing any destination binding.
export
transfer : Hashable k => Ord k => Ord p => k
  -> HashPSQ1 s region k p v
  -> HashPSQ1 s region k p v
  -> F1 s (Maybe Bool)
transfer k = updateQueues $ \src, dest =>
  case Data.HashPSQ.lookup k src of
    Nothing => Just (src, dest, False)
    Just (p, v) => do
      src' <- Data.HashPSQ.delete k src
      dest' <- Data.HashPSQ.insert k p v dest
      Just (src', dest', True)

||| Map a source snapshot into a newly allocated destination queue.
export
map : HashPSQStore1 s destRegion k p w
  -> (v -> w)
  -> HashPSQ1 s region k p v
  -> F1 s (Maybe (HashPSQ1 s destRegion k p w))
map dest f src t =
  let result # t := freeze src t
   in case result of
        Nothing => Nothing # t
        Just q =>
          let handle # t := fromPSQ dest (Data.HashPSQ.map f q) t
           in Just handle # t

||| Fold bindings from a single immutable snapshot.
export
fold : Hashable k => Ord k => Ord p => (k -> p -> v -> b -> b)
  -> b
  -> HashPSQ1 s region k p v
  -> F1 s (Maybe b)
fold f z = queryQueue (\q =>
  Prelude.foldl (\acc, (k, p, v) => f k p v acc) z (Data.HashPSQ.toList q))

||| Atomically transform values without changing keys or priorities.
export
mapInPlace : (v -> v)
          -> HashPSQ1 s region k p v
          -> F1 s Bool
mapInPlace f = modifyQueue (Just . Data.HashPSQ.map f)
