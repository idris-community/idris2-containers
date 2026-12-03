||| Linear Finite Maps
module Data.Map1

import public Data.Map1.Internal

import Data.Map
import Data.Map.Internal
import Data.SortedMap
import Data.Linear.Ref1

%hide Prelude.null
%hide Prelude.toList

%default total

--------------------------------------------------------------------------------
--          Construction
--------------------------------------------------------------------------------

||| Execute a computation with a fresh, abstract store region.
||| Handles from separately scoped stores cannot be combined.
export
withStore :
     (forall region . MapStore1 s region k v -> F1 s b)
  -> F1 s b
withStore = Data.Map1.Internal.withStore

||| Execute an IO computation with a fresh, abstract store region.
||| Store handles cannot escape the polymorphic callback directly.
export
withStoreIO :
     (forall region . MapStore1 World region k v -> IO b)
  -> IO b
withStoreIO = Data.Map1.Internal.withStoreIO

||| Allocate a new map from an immutable value, using one CAS.
||| Returns a handle with a unique store-local identifier. O(log n)
export
fromMap :  MapStore1 s region k v
          -> Map k v
          -> F1 s (Map1 s region k v)
fromMap = Data.Map1.Internal.allocateMap

||| Allocate an empty map in an existing store. O(log n)
export
empty :  MapStore1 s region k v
      -> F1 s (Map1 s region k v)
empty store t = fromMap store Data.Map.empty t

||| Allocate a singleton map in an existing store. O(log n)
export
singleton :  k
          -> v
          -> MapStore1 s region k v
          -> F1 s (Map1 s region k v)
singleton k v store t =
  fromMap store (Data.Map.Internal.singleton k v) t

||| Allocate a map from a list.
||| If the list contains more than one value for the same key,
||| the last value for the key is retained.
||| Returns Nothing if map construction fails.
||| On failure, no identifier is allocated and the store
||| remains unchanged.
export
fromList :  Ord k
         => Eq v
         => Eq (Map k v)
         => List (k, v)
         -> MapStore1 s region k v
         -> F1 s (Maybe (Map1 s region k v))
fromList xs store t =
  case Data.Map.fromList xs of
    Nothing =>
      Nothing # t
    Just m =>
      let result # t := fromMap store m t
        in Just result # t

--------------------------------------------------------------------------------
--          Conversion
--------------------------------------------------------------------------------

||| Return an immutable snapshot, Nothing indicates an invalid handle.
export
freeze :  Map1 s region k v -> F1 s (Maybe (Map k v))
freeze = queryMap id

--------------------------------------------------------------------------------
--          Insertion
--------------------------------------------------------------------------------

||| Atomically perform insert.
||| False means an invalid handle or failed insertion.
export
insert :  Eq (Map k v) => Eq v => Ord k => k -> v -> Map1 s region k v -> F1 s Bool
insert =
  \k => \v => modifyMap (Data.Map.insert k v)

||| Atomically perform insertWith.
||| False means an invalid handle or failed insertion.
export
insertWith :  Ord k => (v -> v -> v) -> k -> v -> Map1 s region k v -> F1 s Bool
insertWith =
  \f => \k => \v => modifyMap (Data.Map.insertWith f k v)

||| Atomically perform insertWithKey.
||| False means an invalid handle or failed insertion.
export
insertWithKey :  Ord k
              => (k -> v -> v -> v)
              -> k -> v -> Map1 s region k v -> F1 s Bool
insertWithKey =
  \f => \k => \v => modifyMap (Data.Map.insertWithKey f k v)

||| Atomically insert and return the previous value, when present.
||| Outer Nothing means an invalid handle or failed insertion.
||| Inner Nothing means the key was not previously present.
||| On failure, the map remains unchanged.
export
insertLookupWithKey :  Ord k
                    => (k -> v -> v -> v)
                    -> k
                    -> v
                    -> Map1 s region k v
                    -> F1 s (Maybe (Maybe v))
insertLookupWithKey f k v =
  updateMap (\m => do
    (old, m') <- Data.Map.insertLookupWithKey f k v m
    Just (m', old))

--------------------------------------------------------------------------------
--          Deletion/Update
--------------------------------------------------------------------------------

||| Atomically perform delete.
||| False means an invalid handle or failed deletion.
export
delete :  Eq (Map k v) => Eq k => Ord k => k -> Map1 s region k v -> F1 s Bool
delete =
  \k => modifyMap (Data.Map.delete k)

||| Atomically adjust the value associated with a key.
||| False means an invalid handle.
export
adjust :  Ord k
       => (v -> v)
       -> k
       -> Map1 s region k v
       -> F1 s Bool
adjust =
  \f => \k => modifyMap (Just . Data.Map.adjust f k)

||| Atomically adjust the value associated with a key.
||| The supplied function also receives the key.
||| False means an invalid handle.
export
adjustWithKey :  Ord k
              => (k -> v -> v)
              -> k
              -> Map1 s region k v
              -> F1 s Bool
adjustWithKey =
  \f => \k => modifyMap (Just . Data.Map.adjustWithKey f k)

||| Atomically perform update.
||| False means an invalid handle or failed update.
export
update :  Ord k => (v -> Maybe v) -> k -> Map1 s region k v -> F1 s Bool
update =
  \f => \k => modifyMap (Data.Map.update f k)

||| Atomically perform updateWithKey.
||| False means an invalid handle or failed update.
export
updateWithKey :  Ord k => (k -> v -> Maybe v) -> k -> Map1 s region k v -> F1 s Bool
updateWithKey =
  \f => \k => modifyMap (Data.Map.updateWithKey f k)

||| Atomically perform alter.
||| False means an invalid handle or failed update.
export
alter :  Ord k => (Maybe v -> Maybe v) -> k -> Map1 s region k v -> F1 s Bool
alter =
  \f => \k => modifyMap (Data.Map.alter f k)

||| Atomically update an existing binding and return its value.
||| Returns the replacement value when updated, or the previous
||| value when deleted.
||| Outer Nothing means an invalid handle or failed update.
||| Inner Nothing means the key was absent.
||| On failure, the map remains unchanged.
export
updateLookupWithKey :  Ord k
                    => (k -> v -> Maybe v)
                    -> k
                    -> Map1 s region k v
                    -> F1 s (Maybe (Maybe v))
updateLookupWithKey f k =
  updateMap (\m => do
    (value, m') <- Data.Map.updateLookupWithKey f k m
    Just (m', value))

--------------------------------------------------------------------------------
--          Query
--------------------------------------------------------------------------------

||| Query lookup, outer Nothing indicates an invalid map handle.
export
lookup :  Ord k => k -> Map1 s region k v -> F1 s (Maybe (Maybe v))
lookup =
  \k => queryMap (Data.Map.lookup k)

||| Query member, outer Nothing indicates an invalid map handle.
export
member :  Ord k => k -> Map1 s region k v -> F1 s (Maybe Bool)
member =
  \k => queryMap (Data.Map.member k)

||| Query notMember, outer Nothing indicates an invalid map handle.
export
notMember :  Ord k => k -> Map1 s region k v -> F1 s (Maybe Bool)
notMember =
  \k => queryMap (Data.Map.notMember k)

||| Query find, outer Nothing indicates an invalid map handle.
export
find :  Ord k => k -> Map1 s region k v -> F1 s (Maybe (Maybe v))
find =
  \k => queryMap (Data.Map.lookup k)

||| Query findWithDefault, outer Nothing indicates an invalid map handle.
export
findWithDefault :  Ord k => v -> k -> Map1 s region k v -> F1 s (Maybe v)
findWithDefault =
  \def => \k => queryMap (Data.Map.findWithDefault def k)

||| Query null, outer Nothing indicates an invalid map handle.
export
null :  Map1 s region k v -> F1 s (Maybe Bool)
null =
  queryMap Data.Map.null

||| Query size, outer Nothing indicates an invalid map handle.
export
size :  Map1 s region k v -> F1 s (Maybe Nat)
size =
  queryMap Data.Map.Internal.size

||| Look up ordered neighbor lookupLT, outer Nothing means invalid handle.
export
lookupLT :  Ord k => k -> Map1 s region k v -> F1 s (Maybe (Maybe (k, v)))
lookupLT =
  \k => queryMap (Data.Map.lookupLT k)

||| Look up ordered neighbor lookupGT, outer Nothing means invalid handle.
export
lookupGT :  Ord k => k -> Map1 s region k v -> F1 s (Maybe (Maybe (k, v)))
lookupGT =
  \k => queryMap (Data.Map.lookupGT k)

||| Look up ordered neighbor lookupLE, outer Nothing means invalid handle.
export
lookupLE :  Ord k => k -> Map1 s region k v -> F1 s (Maybe (Maybe (k, v)))
lookupLE =
  \k => queryMap (Data.Map.lookupLE k)

||| Look up ordered neighbor lookupGE, outer Nothing means invalid handle.
export
lookupGE :  Ord k => k -> Map1 s region k v -> F1 s (Maybe (Maybe (k, v)))
lookupGE =
  \k => queryMap (Data.Map.lookupGE k)

--------------------------------------------------------------------------------
--          Indexed
--------------------------------------------------------------------------------

||| Total lookupIndex, missing keys and invalid handles are distinguished.
export
lookupIndex :  Ord k => k -> Map1 s region k v -> F1 s (Maybe (Maybe Nat))
lookupIndex =
  \k => queryMap (Data.Map.lookupIndex k)

||| Total findIndex, missing keys and invalid handles are distinguished.
export
findIndex :  Ord k => k -> Map1 s region k v -> F1 s (Maybe (Maybe Nat))
findIndex =
  \k => queryMap (Data.Map.lookupIndex k)

||| Safely index an ordered list without any partial functions.
private
atList : Nat -> List a -> Maybe a
atList Z (x :: xs) = Just x
atList (S k) (_ :: xs) = atList k xs
atList _ [] = Nothing

||| Retrieve the indexed key/value pair if present.
||| Outer Nothing means an invalid handle.
||| Inner Nothing means the index is out of range.
||| O(log n) tree lookup.
export
elemAt :  Nat
       -> Map1 s region k v
       -> F1 s (Maybe (Maybe (k, v)))
elemAt i =
  queryMap (Data.Map.elemAt i)

||| Atomically update an entry by index, if it exists.
||| Returns Nothing for an invalid handle or failed update.
||| Returns Just False if the index is out of range.
||| Returns Just True if the entry was updated or deleted.
||| On failure, the map remains unchanged.
export
updateAt :  (k -> v -> Maybe v)
         -> Nat
         -> Map1 s region k v
         -> F1 s (Maybe Bool)
updateAt f i =
  updateMap (\m =>
    case i < Data.Map.Internal.size m of
      False =>
        Just (m, False)
      True => do
        m' <- Data.Map.updateAt f i m
        Just (m', True))

--------------------------------------------------------------------------------
--          Min/Max
--------------------------------------------------------------------------------

||| Total lookupMin, an outer Nothing means invalid handle, inner empty map.
export
lookupMin :  Map1 s region k v -> F1 s (Maybe (Maybe (k, v)))
lookupMin =
  queryMap Data.Map.lookupMin

||| Total lookupMax, an outer Nothing means invalid handle, inner empty map.
export
lookupMax :  Map1 s region k v -> F1 s (Maybe (Maybe (k, v)))
lookupMax =
  queryMap Data.Map.lookupMax

||| Total findMin, an outer Nothing means invalid handle, inner empty map.
export
findMin :  Map1 s region k v -> F1 s (Maybe (Maybe (k, v)))
findMin =
  queryMap Data.Map.lookupMin

||| Total findMax, an outer Nothing means invalid handle, inner empty map.
export
findMax :  Map1 s region k v -> F1 s (Maybe (Maybe (k, v)))
findMax =
  queryMap Data.Map.lookupMax

||| Atomically remove the minimum entry.
||| Empty maps remain unchanged.
||| False means an invalid handle or failed removal.
export
deleteMin :  Map1 s region k v -> F1 s Bool
deleteMin =
  modifyMap Data.Map.deleteMin

||| Atomically remove the maximum entry.
||| Empty maps remain unchanged.
||| False means an invalid handle or failed removal.
export
deleteMax :  Map1 s region k v -> F1 s Bool
deleteMax =
  modifyMap Data.Map.deleteMax

||| Atomically update the minimum entry.
||| Empty maps remain unchanged.
||| False means an invalid handle or failed update.
export
updateMin :  (v -> Maybe v) -> Map1 s region k v -> F1 s Bool
updateMin =
  \f => modifyMap (Data.Map.updateMin f)

||| Atomically update the maximum entry.
||| Empty maps remain unchanged.
||| False means an invalid handle or failed update.
export
updateMax :  (v -> Maybe v) -> Map1 s region k v -> F1 s Bool
updateMax =
  \f => modifyMap (Data.Map.updateMax f)

||| Atomically update the minimum entry.
||| Empty maps remain unchanged.
||| False means an invalid handle or failed update.
export
updateMinWithKey :  (k -> v -> Maybe v) -> Map1 s region k v -> F1 s Bool
updateMinWithKey =
  \f => modifyMap (Data.Map.updateMinWithKey f)

||| Atomically update the maximum entry.
||| Empty maps remain unchanged.
||| False means an invalid handle or failed update.
export
updateMaxWithKey :  (k -> v -> Maybe v) -> Map1 s region k v -> F1 s Bool
updateMaxWithKey =
  \f => modifyMap (Data.Map.updateMaxWithKey f)

--------------------------------------------------------------------------------
--          Views
--------------------------------------------------------------------------------

||| Atomically remove and return the value of the minimum entry.
||| Outer Nothing means an invalid handle or failed removal.
||| Inner Nothing means the map is empty.
||| On failure, the map remains unchanged.
export
minView :  Map1 s region k v
        -> F1 s (Maybe (Maybe v))
minView =
  updateMap (\m =>
    case Data.Map.null m of
      True =>
        Just (m, Nothing)
      False => do
        (value, m') <- Data.Map.minView m
        Just (m', Just value))

||| Atomically remove and return the value of the maximum entry.
||| Outer Nothing means an invalid handle or failed removal.
||| Inner Nothing means the map is empty.
||| On failure, the map remains unchanged.
export
maxView :  Map1 s region k v
        -> F1 s (Maybe (Maybe v))
maxView =
  updateMap (\m =>
    case Data.Map.null m of
      True =>
        Just (m, Nothing)
      False => do
        (value, m') <- Data.Map.maxView m
        Just (m', Just value))

||| Atomically remove and return the minimum key/value pair.
||| Outer Nothing means an invalid handle or failed removal.
||| Inner Nothing means the map is empty.
||| On failure, the map remains unchanged.
export
minViewWithKey :  Map1 s region k v
               -> F1 s (Maybe (Maybe (k, v)))
minViewWithKey =
  updateMap (\m =>
    case Data.Map.null m of
      True =>
        Just (m, Nothing)
      False => do
        (value, m') <- Data.Map.minViewWithKey m
        Just (m', Just value))

||| Atomically remove and return the maximum key/value pair.
||| Outer Nothing means an invalid handle or failed removal.
||| Inner Nothing means the map is empty.
||| On failure, the map remains unchanged.
export
maxViewWithKey :  Map1 s region k v
               -> F1 s (Maybe (Maybe (k, v)))
maxViewWithKey =
  updateMap (\m =>
    case Data.Map.null m of
      True =>
        Just (m, Nothing)
      False => do
        (value, m') <- Data.Map.maxViewWithKey m
        Just (m', Just value))

||| Atomically remove and return the minimum key/value pair.
||| Outer Nothing means an invalid handle or failed removal.
||| Inner Nothing means the map is empty.
export
deleteFindMin :  Map1 s region k v
              -> F1 s (Maybe (Maybe (k, v)))
deleteFindMin =
  minViewWithKey

||| Atomically remove and return the maximum key/value pair.
||| Outer Nothing means an invalid handle or failed removal.
||| Inner Nothing means the map is empty.
export
deleteFindMax :  Map1 s region k v
              -> F1 s (Maybe (Maybe (k, v)))
deleteFindMax =
  maxViewWithKey

--------------------------------------------------------------------------------
--          Combine
--------------------------------------------------------------------------------

||| Atomically compute union within one store.
||| False means an invalid handle or failed union.
export
union :  Eq (Map k v) => Eq v => Ord k => Map1 s region k v -> Map1 s region k v -> F1 s Bool
union =
  modifyMaps Data.Map.union

||| Atomically compute union within one store.
||| False means an invalid handle or failed union.
export
unionWith :  Ord k => (v -> v -> v) -> Map1 s region k v -> Map1 s region k v -> F1 s Bool
unionWith =
  \f => modifyMaps (Data.Map.unionWith f)

||| Atomically compute union within one store.
||| False means an invalid handle or failed union.
export
unionWithKey :  Ord k
             => (k -> v -> v -> v)
             -> Map1 s region k v -> Map1 s region k v -> F1 s Bool
unionWithKey =
  \f => modifyMaps (Data.Map.unionWithKey f)

||| Atomically compute difference within one store.
||| False means an invalid handle or failed difference.
export
difference :  Ord k => Map1 s region k v -> Map1 s region k v -> F1 s Bool
difference =
  modifyMaps Data.Map.difference

||| Atomically compute intersection within one store.
||| False means an invalid handle or failed intersection.
export
intersection :  Eq (Map k v) => Ord k => Map1 s region k v -> Map1 s region k v -> F1 s Bool
intersection =
  modifyMaps Data.Map.intersection

||| Atomically swap two distinct maps in one shared store.
||| Returns False for invalid handles, True for a valid no-op self-swap.
export
swap : Map1 s region k v -> Map1 s region k v -> F1 s Bool
swap = Data.Map1.Internal.swapMaps

--------------------------------------------------------------------------------
--          Submap
--------------------------------------------------------------------------------

||| Compare maps via isSubmapOf in one atomic snapshot.
||| Returns Nothing for invalid handles or a failed query.
export
isSubmapOf :  Eq v
           => Ord k
           => Map1 s region k v
           -> Map1 s region k v
           -> F1 s (Maybe Bool)
isSubmapOf =
  queryMapsChecked Data.Map.isSubmapOf

||| Compare maps via isProperSubmapOf in one atomic snapshot.
||| Returns Nothing for invalid handles or a failed query.
export
isProperSubmapOf :  Eq v
                 => Ord k
                 => Map1 s region k v
                 -> Map1 s region k v
                 -> F1 s (Maybe Bool)
isProperSubmapOf =
  queryMapsChecked Data.Map.isProperSubmapOf

||| Compare maps via isSubmapOfBy in one atomic snapshot.
||| Returns Nothing for invalid handles or a failed query.
export
isSubmapOfBy :  Ord k
             => (v -> v -> Bool)
             -> Map1 s region k v
             -> Map1 s region k v
             -> F1 s (Maybe Bool)
isSubmapOfBy =
  \f => queryMapsChecked (Data.Map.isSubmapOfBy f)

||| Compare maps via isProperSubmapOfBy in one atomic snapshot.
||| Returns Nothing for invalid handles or a failed query.
export
isProperSubmapOfBy :  Ord k
                   => (v -> v -> Bool)
                   -> Map1 s region k v
                   -> Map1 s region k v
                   -> F1 s (Maybe Bool)
isProperSubmapOfBy =
  \f => queryMapsChecked (Data.Map.isProperSubmapOfBy f)

--------------------------------------------------------------------------------
--          Filter
--------------------------------------------------------------------------------

||| Atomically filter bindings.
||| False means an invalid handle or failed filtering.
export
filter :  Eq (Map k v) => (v -> Bool) -> Map1 s region k v -> F1 s Bool
filter =
  \p => modifyMap (Data.Map.filter p)

||| Atomically filter bindings.
||| False means an invalid handle or failed filtering.
export
filterWithKey :  Eq (Map k v) => (k -> v -> Bool) -> Map1 s region k v -> F1 s Bool
filterWithKey =
  \p => modifyMap (Data.Map.filterWithKey p)

--------------------------------------------------------------------------------
--          Folds
--------------------------------------------------------------------------------

||| Fold map entries using foldl, Nothing means invalid handle.
export
foldl :  (a -> v -> a) -> a -> Map1 s region k v -> F1 s (Maybe a)
foldl =
  \f => \z => queryMap (Data.Map.foldl f z)

||| Fold map entries using foldr, Nothing means invalid handle.
export
foldr :  (v -> a -> a) -> a -> Map1 s region k v -> F1 s (Maybe a)
foldr =
  \f => \z => queryMap (Data.Map.foldr f z)

||| Fold map entries using foldlWithKey, Nothing means invalid handle.
export
foldlWithKey :  (a -> k -> v -> a)
              -> a
              -> Map1 s region k v
              -> F1 s (Maybe a)
foldlWithKey =
  \f => \z => queryMap (Data.Map.foldlWithKey f z)

||| Fold map entries using foldrWithKey, Nothing means invalid handle.
export
foldrWithKey :  (k -> v -> a -> a)
              -> a
              -> Map1 s region k v
              -> F1 s (Maybe a)
foldrWithKey =
  \f => \z => queryMap (Data.Map.foldrWithKey f z)

--------------------------------------------------------------------------------
--          Lists
--------------------------------------------------------------------------------

||| Return toAscList entries, Nothing means invalid handle.
export
toAscList :  Map1 s region k v -> F1 s (Maybe (List (k, v)))
toAscList =
  queryMap Data.Map.toAscList

||| Return toDescList entries, Nothing means invalid handle.
export
toDescList :  Map1 s region k v -> F1 s (Maybe (List (k, v)))
toDescList =
  queryMap Data.Map.toDescList

||| Return toList entries, Nothing means invalid handle.
export
toList :  Map1 s region k v -> F1 s (Maybe (List (k, v)))
toList =
  queryMap Data.Map.toList

--------------------------------------------------------------------------------
--          Keys/Values
--------------------------------------------------------------------------------

||| Return keys in ascending key order, Nothing means invalid handle.
export
keys :  Map1 s region k v -> F1 s (Maybe (List k))
keys =
  queryMap Data.Map.keys

||| Return values in ascending key order, Nothing means invalid handle.
export
values :  Map1 s region k v -> F1 s (Maybe (List v))
values =
  queryMap Data.Map.values

--------------------------------------------------------------------------------
--          Map
--------------------------------------------------------------------------------

||| Transform values into a new map in the destination store.
||| Returns Nothing for an invalid source handle.
||| Source snapshot and destination allocation are separate operations.
export
map : MapStore1 s dstRegion k b
    -> (a -> b)
    -> Map1 s srcRegion k a
    -> F1 s (Maybe (Map1 s dstRegion k b))
map store f source t =
  let original # t := queryMap id source t
    in case original of
         Nothing => Nothing # t
         Just m =>
           let mapped = Data.Map.map f m
               result # t := fromMap store mapped t
             in Just result # t

||| Transform values into a new map in the destination store.
||| Returns Nothing for an invalid source handle.
||| Source snapshot and destination allocation are separate operations.
export
mapWithKey : MapStore1 s dstRegion k b
    -> (k -> a -> b)
    -> Map1 s srcRegion k a
    -> F1 s (Maybe (Map1 s dstRegion k b))
mapWithKey store f source t =
  let original # t := queryMap id source t
    in case original of
         Nothing => Nothing # t
         Just m =>
           let mapped = Data.Map.mapWithKey f m
               result # t := fromMap store mapped t
             in Just result # t

||| Transform values into a new map in the destination store,
||| removing bindings for which the supplied function returns Nothing.
||| Returns Nothing for an invalid source handle or failed
||| map construction.
||| Source snapshot and destination allocation are separate operations.
||| On failure, no destination identifier is allocated.
export
mapMaybe :  MapStore1 s dstRegion k b
         -> (a -> Maybe b)
         -> Map1 s srcRegion k a
         -> F1 s (Maybe (Map1 s dstRegion k b))
mapMaybe store f source t =
  let original # t := queryMap id source t
    in case original of
         Nothing =>
           Nothing # t
         Just m =>
           case Data.Map.mapMaybe f m of
             Nothing =>
               Nothing # t
             Just mapped =>
               let result # t := fromMap store mapped t
                 in Just result # t

||| Transform values into a new map in the destination store,
||| removing bindings for which the supplied function returns Nothing.
||| The supplied function also receives the key.
||| Returns Nothing for an invalid source handle or failed
||| map construction.
||| Source snapshot and destination allocation are separate operations.
||| On failure, no destination identifier is allocated.
export
mapMaybeWithKey :  MapStore1 s dstRegion k b
                -> (k -> a -> Maybe b)
                -> Map1 s srcRegion k a
                -> F1 s (Maybe (Map1 s dstRegion k b))
mapMaybeWithKey store f source t =
  let original # t := queryMap id source t
    in case original of
         Nothing =>
           Nothing # t
         Just m =>
           case Data.Map.mapMaybeWithKey f m of
             Nothing =>
               Nothing # t
             Just mapped =>
               let result # t := fromMap store mapped t
                 in Just result # t
