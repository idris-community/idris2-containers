||| Linear Least Recently Used (LRU) Cache
module Data.LRUCache1

import public Data.HashPSQ
import public Data.LRUCache.Internal
import public Data.LRUCache1.Internal

import Data.List
import Data.Hashable
import Data.Maybe
import Data.So
import Data.Zippable
import Data.Linear.Ref1

%default total

--------------------------------------------------------------------------------
--          Construction
--------------------------------------------------------------------------------

||| Create an empty LRUCache1 of the given size.
export
empty :  (capacity : Nat)
      -> F1 s (LRUCache1 s k v)
empty capacity t =
  let lrucache # t := ref1 ( MkLRUCache capacity
                                        0
                                        0
                                        Data.HashPSQ.empty
                           ) t
    in (MkLRUCache1 lrucache) # t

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

||| Calculate the updated cache and optionally return an evicted
||| binding. Returns Nothing if insertion or eviction fails.
private
insertChecked :  Hashable k
              => Ord k
              => k
              -> v
              -> LRUCache k v
              -> Maybe (LRUCache k v, Maybe (k, v))
insertChecked key val (MkLRUCache c s tc q) = do
  (mboldval, queue) <- HashPSQ.insertView key tc val q
  let s1  = case isNothing mboldval of
              True  => s `plus` 1
              False => s
      tc1 = tc `plus` 1
  case s1 > c of
    True => do
      (k, _, v, queue') <- HashPSQ.minView queue
      Just ( MkLRUCache c (s1 `minus` 1) tc1 queue'
           , Just (k, v)
           )
    False =>
      Just ( MkLRUCache c s1 tc1 queue
           , Nothing
           )

||| Insert an element into the LRUCache1.
||| Returns Nothing if insertion or eviction fails.
||| On failure, the original cache remains unchanged.
export
insert :  Hashable k
       => Ord k
       => k
       -> v
       -> LRUCache1 s k v
       -> F1 s (Maybe (LRUCache1 s k v))
insert key val (MkLRUCache1 cache) t =
  casupdate1 cache
    (\current =>
      case insertChecked key val current of
        Nothing =>
          (current, Nothing)
        Just (updated, _) =>
          (updated, Just (MkLRUCache1 cache))
    ) t

--------------------------------------------------------------------------------
--          Views
--------------------------------------------------------------------------------

||| Insert an element into the LRUCache1 returning the evicted
||| element, if any.
||| Returns Nothing if insertion or eviction fails.
||| On failure, the original cache remains unchanged.
export
insertView :  Hashable k
           => Ord k
           => k
           -> v
           -> LRUCache1 s k v
           -> F1 s (Maybe (Maybe (k, v), LRUCache1 s k v))
insertView key val (MkLRUCache1 cache) t =
  casupdate1 cache
    (\current =>
      case insertChecked key val current of
        Nothing =>
          (current, Nothing)
        Just (updated, evicted) =>
          (updated, Just (evicted, MkLRUCache1 cache))
    ) t

--------------------------------------------------------------------------------
--          Query
--------------------------------------------------------------------------------

||| Lookup an element in the LRUCache1 and mark it as the most
||| recently accessed.
|||
||| Returns Nothing if an internal operation fails.
||| Returns Just (Nothing, cache) if the key is not present.
||| Returns Just (Just v, cache) if the key is present and its
||| priority is successfully updated.
export
lookup :  Hashable k
       => Ord k
       => k
       -> LRUCache1 s k v
       -> F1 s (Maybe (Maybe v, LRUCache1 s k v))
lookup k (MkLRUCache1 cache) t =
  casupdate1 cache
    (\current@(MkLRUCache c s tc q) =>
      case HashPSQ.alter
             (\x =>
               case x of
                 Nothing =>
                   (Nothing, Nothing)
                 Just (_, x') =>
                   (Just x', Just (tc, x'))
             ) k q of
        Nothing =>
          (current, Nothing)
        Just (Nothing, _) =>
          (current, Just (Nothing, MkLRUCache1 cache))
        Just (Just x, queue) =>
          let tc1 = tc `plus` 1
           in case s > c of
                True =>
                  case HashPSQ.deleteMin queue of
                    Nothing =>
                      (current, Nothing)
                    Just queue' =>
                      ( MkLRUCache c (s `minus` 1) tc1 queue'
                      , Just (Just x, MkLRUCache1 cache)
                      )
                False =>
                  ( MkLRUCache c s tc1 queue
                  , Just (Just x, MkLRUCache1 cache)
                  )
    ) t

--------------------------------------------------------------------------------
--          Creating a List from a LRUCache1
--------------------------------------------------------------------------------

||| Convert an LRUCache1 to a list of (key, value) pairs.
export
toList :  Hashable k
       => Ord k
       => LRUCache1 s k v
       -> F1 s (List (k, v))
toList (MkLRUCache1 cache) t =
  let (MkLRUCache _ _ _ q) # t := read1 cache t
      lst                      := map (\(k, _, v) => (k, v)) (HashPSQ.toList q)
    in lst # t
