||| Least Recently Used (LRU) Cache Internals
module Data.LRUCache.Internal

import Data.HashPSQ
import Derive.Prelude

%default total
%language ElabReflection

--------------------------------------------------------------------------------
--          Priority
--------------------------------------------------------------------------------

||| Logical time at which an element was last accessed.
public export
Priority : Type
Priority = Nat

--------------------------------------------------------------------------------
--          LRUCache
--------------------------------------------------------------------------------

||| Least Recently Used (LRU) Cache based on hashing.
public export
data LRUCache : (k : Type) -> (v : Type) -> Type where
  MkLRUCache :  (capacity : Nat)               -- The maximum number of elements the queue can hold.
             -> (size : Nat)                   -- The current number of elements in the queue.
             -> (tick : Priority)              -- The next logical time.
             -> (queue : HashPSQ k Priority v) -- The underlying priority queue.
             -> LRUCache k v

%runElab derive "LRUCache" [Show]

public export
(Ord k, Eq v) => Eq (LRUCache k v) where
  (MkLRUCache c1 s1 t1 q1) == (MkLRUCache c2 s2 t2 q2) =
    c1 == c2 &&
    s1 == s2 &&
    t1 == t2 &&
    q1 == q2

public export
(Ord k, Ord v) => Ord (LRUCache k v) where
  compare (MkLRUCache c1 s1 t1 q1)
          (MkLRUCache c2 s2 t2 q2) =
    case compare c1 c2 of
      EQ =>
        case compare s1 s2 of
          EQ =>
            case compare t1 t2 of
              EQ  => compare q1 q2
              res => res
          res => res
      res => res
