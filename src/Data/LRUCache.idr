||| Least Recently Used (LRU) Cache
module Data.LRUCache

import public Data.HashPSQ
import public Data.LRUCache.Internal

import Data.List
import Data.Hashable
import Data.Maybe
import Data.Zippable

%default total

--------------------------------------------------------------------------------
--          Construction
--------------------------------------------------------------------------------

||| Create an empty LRUCache of the given capacity.
||| A cache with zero capacity immediately evicts inserted elements.
export
empty :  Nat
      -> LRUCache k v
empty capacity =
  MkLRUCache capacity
             0
             0
             HashPSQ.empty

--------------------------------------------------------------------------------
--          Insertion
--------------------------------------------------------------------------------

private
compress :  List (k, Priority, v)
         -> List (k, Priority, v)
compress q =
  let sortedq = sortBy compareByPriority q
    in zipWith (\(k, _, v), p => (k, p, v))
               sortedq
               [1..(length sortedq)]
  where
    compareByPriority :  (k, Priority, v)
                      -> (k, Priority, v)
                      -> Ordering
    compareByPriority (_, p, _) (_, p', _) =
      compare p p'

||| Restore LRUCache invariants.
||| Returns Nothing if eviction fails.
||| For performance reasons this is not snd <$> trim'.
private
trim :  Hashable k
     => Ord k
     => LRUCache k v
     -> Maybe (LRUCache k v)
trim cache@(MkLRUCache c s t q) =
  case s > c of
    True => do
      q' <- HashPSQ.deleteMin q
      Just (MkLRUCache c
                       (s `minus` 1)
                       t
                       q')
    False =>
      Just cache

||| Insert an element into the LRUCache.
||| Returns Nothing if insertion or eviction fails.
export
insert :  Hashable k
       => Ord k
       => k
       -> v
       -> LRUCache k v
       -> Maybe (LRUCache k v)
insert key val (MkLRUCache c s t q) = do
  (mboldval, queue) <- HashPSQ.insertView key t val q
  let s' = case isNothing mboldval of
             True  => s `plus` 1
             False => s
  trim (MkLRUCache c
                   s'
                   (t `plus` 1)
                   queue)

--------------------------------------------------------------------------------
--          Views
--------------------------------------------------------------------------------

||| Restore LRUCache invariants returning the evicted element,
||| if any.
||| Returns Nothing if eviction fails.
private
trim' :  Hashable k
      => Ord k
      => LRUCache k v
      -> Maybe (Maybe (k, v), LRUCache k v)
trim' cache@(MkLRUCache c s t q) =
  case s > c of
    True => do
      (k, _, v, q') <- HashPSQ.minView q
      Just ( Just (k, v)
           , MkLRUCache c
                        (s `minus` 1)
                        t
                        q'
           )
    False =>
      Just (Nothing, cache)

||| Insert an element into the LRUCache returning the evicted
||| element, if any.
|||
||| Returns Nothing if insertion or eviction fails.
||| Returns Just (Nothing, cache) if insertion succeeds without
||| eviction.
||| Returns Just (Just (k, v), cache) if insertion succeeds and
||| an element is evicted.
export
insertView :  Hashable k
           => Ord k
           => k
           -> v
           -> LRUCache k v
           -> Maybe (Maybe (k, v), LRUCache k v)
insertView key val (MkLRUCache c s t q) = do
  (mboldval, queue) <- HashPSQ.insertView key t val q
  let s' = case isNothing mboldval of
             True  => s `plus` 1
             False => s
  trim' (MkLRUCache c
                    s'
                    (t `plus` 1)
                    queue)

--------------------------------------------------------------------------------
--          Query
--------------------------------------------------------------------------------

||| Lookup an element in the LRUCache and mark it as the most
||| recently accessed.
|||
||| Returns Nothing if an internal operation fails.
||| Returns Just (Nothing, cache) if the key is not present.
||| Returns Just (Just v, cache) if the key is present and its
||| priority is successfully updated.
|||
||| On a cache miss, the original cache is returned unchanged.
export
lookup :  Hashable k
       => Ord k
       => k
       -> LRUCache k v
       -> Maybe (Maybe v, LRUCache k v)
lookup k cache@(MkLRUCache c s t q) = do
  (mbval, queue) <- HashPSQ.alter lookupAndBump k q
  case mbval of
    Nothing =>
      Just (Nothing, cache)
    Just x => do
      cache' <- trim (MkLRUCache c
                                 s
                                 (t `plus` 1)
                                 queue)
      Just (Just x, cache')
  where
    lookupAndBump :  Maybe (a, b)
                  -> (Maybe b, Maybe (Priority, b))
    lookupAndBump Nothing =
      (Nothing, Nothing)
    lookupAndBump (Just (_, x)) =
      (Just x, Just (t, x))
