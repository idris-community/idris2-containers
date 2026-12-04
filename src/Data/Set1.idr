||| Linear Finite Sets
module Data.Set1

import public Data.Set1.Internal

import Data.Set
import Data.Set.Internal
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
     (forall region . SetStore1 s region a -> F1 s b)
  -> F1 s b
withStore = Data.Set1.Internal.withStore

||| Execute an IO computation with a fresh, abstract store region.
||| Store handles cannot escape the polymorphic callback directly.
export
withStoreIO :
     (forall region . SetStore1 World region a -> IO b)
  -> IO b
withStoreIO = Data.Set1.Internal.withStoreIO

||| Allocate a new set from an immutable value, using one CAS.
||| Returns a handle with a unique store-local identifier. O(log n)
export
fromSet :  SetStore1 s region a
          -> Set a
          -> F1 s (Set1 s region a)
fromSet = Data.Set1.Internal.allocateSet

||| Allocate an empty set in an existing store. O(log n)
export
empty :  SetStore1 s region a
      -> F1 s (Set1 s region a)
empty store t = fromSet store Data.Set.empty t

||| Allocate a singleton set in an existing store. O(log n)
export
singleton :  a -> SetStore1 s region a -> F1 s (Set1 s region a)
singleton x store t =
  fromSet store (Data.Set.Internal.singleton x) t

||| Allocate a set from a list, removing duplicates.
||| Returns Nothing if set construction fails.
||| On failure, no identifier is allocated and the store
||| remains unchanged. O(m log m + log n)
export
fromList :  Ord a
         => List a
         -> SetStore1 s region a
         -> F1 s (Maybe (Set1 s region a))
fromList xs store t =
  case Data.Set.fromList xs of
    Nothing =>
      Nothing # t
    Just set =>
      let result # t := fromSet store set t
        in Just result # t

--------------------------------------------------------------------------------
--          Conversion
--------------------------------------------------------------------------------

||| Return an immutable snapshot, Nothing indicates an invalid handle.
export
freeze :  Set1 s region a -> F1 s (Maybe (Set a))
freeze = querySet id

--------------------------------------------------------------------------------
--          Insertion
--------------------------------------------------------------------------------

||| Atomically insert an element,
||| False means invalid handle or failed insertion.
export
insert :  Ord a => a -> Set1 s region a -> F1 s Bool
insert =
  \x => modifySet (Data.Set.insert x)

--------------------------------------------------------------------------------
--          Deletion
--------------------------------------------------------------------------------

||| Atomically delete an element,
||| False means invalid handle or failed deletion.
export
delete :  Ord a => a -> Set1 s region a -> F1 s Bool
delete =
  \x => modifySet (Data.Set.delete x)

||| Atomically remove the minimum, empty sets remain unchanged.
||| False means an invalid handle or failed removal.
export
deleteMin :  Set1 s region a -> F1 s Bool
deleteMin =
  modifySet Data.Set.deleteMin

||| Atomically remove the maximum, empty sets remain unchanged.
||| False means an invalid handle or failed removal.
export
deleteMax :  Set1 s region a -> F1 s Bool
deleteMax =
  modifySet Data.Set.deleteMax

--------------------------------------------------------------------------------
--          Query
--------------------------------------------------------------------------------

||| Test membership, Nothing means invalid handle.
export
member :  Ord a => a -> Set1 s region a -> F1 s (Maybe Bool)
member =
  \x => querySet (Data.Set.member x)

||| Test non-membership, Nothing means invalid handle.
export
notMember :  Ord a => a -> Set1 s region a -> F1 s (Maybe Bool)
notMember =
  \x => querySet (Data.Set.notMember x)

||| Test emptiness, Nothing means invalid handle.
export
null :  Set1 s region a -> F1 s (Maybe Bool)
null =
  querySet Data.Set.null

||| Get the number of elements, Nothing means invalid handle.
export
size :  Set1 s region a -> F1 s (Maybe Nat)
size =
  querySet Data.Set.Internal.size

||| Find the lower strict neighbor, Nothing indicates an invalid handle.
export
lookupLT :  Ord a => a -> Set1 s region a -> F1 s (Maybe (Maybe a))
lookupLT =
  \x => querySet (Data.Set.lookupLT x)

||| Find the upper strict neighbor, Nothing indicates an invalid handle.
export
lookupGT :  Ord a => a -> Set1 s region a -> F1 s (Maybe (Maybe a))
lookupGT =
  \x => querySet (Data.Set.lookupGT x)

||| Find the lower inclusive neighbor, Nothing indicates invalid handle.
export
lookupLE :  Ord a => a -> Set1 s region a -> F1 s (Maybe (Maybe a))
lookupLE =
  \x => querySet (Data.Set.lookupLE x)

||| Find the upper inclusive neighbor, Nothing indicates invalid handle.
export
lookupGE :  Ord a => a -> Set1 s region a -> F1 s (Maybe (Maybe a))
lookupGE =
  \x => querySet (Data.Set.lookupGE x)

--------------------------------------------------------------------------------
--          Indexed
--------------------------------------------------------------------------------

||| Find the index of an element, nested Maybe distinguishes invalid handles.
export
lookupIndex :  Ord a => a -> Set1 s region a -> F1 s (Maybe (Maybe Nat))
lookupIndex =
  \x => querySet (Data.Set.lookupIndex x)

||| Total alternative to immutable findIndex, missing elements return Nothing.
export
findIndex :  Ord a => a -> Set1 s region a -> F1 s (Maybe (Maybe Nat))
findIndex =
  \x => querySet (Data.Set.lookupIndex x)

||| Safely index a list without partial functions.
private
atList : Nat -> List a -> Maybe a
atList Z (x :: xs) = Just x
atList (S k) (_ :: xs) = atList k xs
atList _ [] = Nothing

||| Retrieve the indexed element safely.
||| Outer Nothing means an invalid handle.
||| Inner Nothing means the index is out of range.
||| O(log n) tree lookup
export
elemAt :  Nat
       -> Set1 s region a
       -> F1 s (Maybe (Maybe a))
elemAt =
  \i => querySet (Data.Set.elemAt i)

||| Delete the indexed element if it exists, in a single CAS.
||| Returns Nothing for invalid handles or failed deletion.
||| Returns Just False if the index is out of range.
||| Returns Just True if the element was deleted.
export
deleteAt :  Nat
         -> Set1 s region a
         -> F1 s (Maybe Bool)
deleteAt i =
  updateSet (\set =>
    case Data.Set.elemAt i set of
      Nothing =>
        Just (set, False)
      Just _ => do
        set' <- Data.Set.deleteAt i set
        Just (set', True))

--------------------------------------------------------------------------------
--          Min/Max
--------------------------------------------------------------------------------

||| Return the smallest element, nested Maybe distinguishes empty sets.
export
lookupMin :  Set1 s region a -> F1 s (Maybe (Maybe a))
lookupMin =
  querySet Data.Set.lookupMin

||| Return the largest element, nested Maybe distinguishes empty sets.
export
lookupMax :  Set1 s region a -> F1 s (Maybe (Maybe a))
lookupMax =
  querySet Data.Set.lookupMax

||| Total findMin alternative, returns Nothing for an empty set.
export
findMin :  Set1 s region a -> F1 s (Maybe (Maybe a))
findMin =
  querySet Data.Set.lookupMin

||| Total findMax alternative, returns Nothing for an empty set.
export
findMax :  Set1 s region a -> F1 s (Maybe (Maybe a))
findMax =
  querySet Data.Set.lookupMax

--------------------------------------------------------------------------------
--          Views
--------------------------------------------------------------------------------

||| Atomically remove and return the smallest element.
||| Outer Nothing means an invalid handle or failed removal.
||| Inner Nothing means the set is empty.
||| On failure, the store remains unchanged.
export
minView :  Set1 s region a
        -> F1 s (Maybe (Maybe a))
minView =
  updateSet (\set =>
    case Data.Set.null set of
      True =>
        Just (set, Nothing)
      False => do
        (x, set') <- Data.Set.minView set
        Just (set', Just x))

||| Atomically remove and return the largest element.
||| Outer Nothing means an invalid handle or failed removal.
||| Inner Nothing means the set is empty.
||| On failure, the store remains unchanged.
export
maxView :  Set1 s region a
        -> F1 s (Maybe (Maybe a))
maxView =
  updateSet (\set =>
    case Data.Set.null set of
      True =>
        Just (set, Nothing)
      False => do
        (x, set') <- Data.Set.maxView set
        Just (set', Just x))

||| Atomically remove and return the smallest element.
||| Outer Nothing means an invalid handle or failed removal.
||| Inner Nothing means the set is empty.
export
deleteFindMin :  Set1 s region a
              -> F1 s (Maybe (Maybe a))
deleteFindMin =
  minView

||| Atomically remove and return the largest element.
||| Outer Nothing means an invalid handle or failed removal.
||| Inner Nothing means the set is empty.
export
deleteFindMax :  Set1 s region a
              -> F1 s (Maybe (Maybe a))
deleteFindMax =
  maxView

--------------------------------------------------------------------------------
--          Combine
--------------------------------------------------------------------------------

||| Atomically compute union within one store.
||| False means an invalid handle or failed removal.
export
union :  Eq (Set a) => Eq a => Ord a => Set1 s region a -> Set1 s region a -> F1 s Bool
union =
  modifySets Data.Set.union

||| Atomically compute difference within one store.
||| False means an invalid handle or failed difference.
export
difference :  Ord a => Set1 s region a -> Set1 s region a -> F1 s Bool
difference =
  modifySets Data.Set.difference

||| Atomically intersect two sets in one store.
||| False means an invalid handle or failed intersection.
export
intersection :  Eq (Set a) => Ord a => Set1 s region a -> Set1 s region a -> F1 s Bool
intersection =
  modifySets Data.Set.intersection

--------------------------------------------------------------------------------
--          Set Relations
--------------------------------------------------------------------------------

||| Compare two sets in one consistent snapshot.
||| Returns Nothing for invalid handles or a failed query.
export
isSubsetOf :  Ord a
           => Set1 s region a
           -> Set1 s region a
           -> F1 s (Maybe Bool)
isSubsetOf =
  querySetsChecked Data.Set.isSubsetOf

||| Determine whether two sets are disjoint in one snapshot.
||| Returns Nothing for invalid handles or a failed query.
export
disjoint :  Ord a
         => Set1 s region a
         -> Set1 s region a
         -> F1 s (Maybe Bool)
disjoint =
  querySetsChecked Data.Set.disjoint

||| Test strict subsethood using a consistent two-set snapshot.
||| Returns Nothing for invalid handles or a failed query.
export
isProperSubsetOf :  Ord a
                 => Set1 s region a
                 -> Set1 s region a
                 -> F1 s (Maybe Bool)
isProperSubsetOf =
  querySetsChecked Data.Set.isProperSubsetOf

--------------------------------------------------------------------------------
--          Filter
--------------------------------------------------------------------------------

||| Atomically apply filter.
||| False means an invalid handle or failed filtering.
export
filter :  Eq (Set a) => (a -> Bool) -> Set1 s region a -> F1 s Bool
filter =
  \p => modifySet (Data.Set.filter p)

||| Atomically apply take.
||| False means an invalid handle or failed modification.
export
take :  Nat -> Set1 s region a -> F1 s Bool
take =
  \n => modifySet (Data.Set.take n)

||| Atomically apply drop.
||| False means an invalid handle or failed modification.
export
drop :  Nat -> Set1 s region a -> F1 s Bool
drop =
  \n => modifySet (Data.Set.drop n)

||| Atomically apply takeWhileAntitone.
||| False means an invalid handle or failed modification.
export
takeWhileAntitone :  (a -> Bool) -> Set1 s region a -> F1 s Bool
takeWhileAntitone =
  \p => modifySet (Data.Set.takeWhileAntitone p)

||| Atomically apply dropWhileAntitone.
||| False means an invalid handle or failed modification.
export
dropWhileAntitone :  (a -> Bool) -> Set1 s region a -> F1 s Bool
dropWhileAntitone =
  \p => modifySet (Data.Set.dropWhileAntitone p)

--------------------------------------------------------------------------------
--          Folds
--------------------------------------------------------------------------------

||| Fold elements via foldl, Nothing means invalid handle.
export
foldl :  (b -> a -> b) -> b -> Set1 s region a -> F1 s (Maybe b)
foldl =
  \f => \z => querySet (Data.Set.foldl f z)

||| Fold elements via foldr, Nothing means invalid handle.
export
foldr :  (a -> b -> b) -> b -> Set1 s region a -> F1 s (Maybe b)
foldr =
  \f => \z => querySet (Data.Set.foldr f z)

--------------------------------------------------------------------------------
--          Lists
--------------------------------------------------------------------------------

||| Convert to toAscList, Nothing means invalid handle.
export
toAscList :  Set1 s region a -> F1 s (Maybe (List a))
toAscList =
  querySet Data.Set.toAscList

||| Convert to toDescList, Nothing means invalid handle.
export
toDescList :  Set1 s region a -> F1 s (Maybe (List a))
toDescList =
  querySet Data.Set.toDescList

||| Convert to toList, Nothing means invalid handle.
export
toList :  Set1 s region a -> F1 s (Maybe (List a))
toList =
  querySet Data.Set.toList

--------------------------------------------------------------------------------
--          Map
--------------------------------------------------------------------------------

||| Rebuild mapped elements in a destination store.
||| Returns Nothing for an invalid source handle or failed
||| set construction.
||| The source is not mutated.
||| Reading the source and allocating the result are separate
||| steps. On failure, no destination identifier is allocated.
export
map :  Ord b
    => SetStore1 s region' b
    -> (a -> b)
    -> Set1 s region a
    -> F1 s (Maybe (Set1 s region' b))
map store f source t =
  let original # t := querySet id source t
    in case original of
         Nothing =>
           Nothing # t
         Just xs =>
           fromList
             (Prelude.map f (Data.Set.toList xs))
             store
             t

--------------------------------------------------------------------------------
--          Transfer
--------------------------------------------------------------------------------

||| Atomically transfer an element between distinct sets in one store.
||| Nothing means invalid handles, identical source/destination IDs,
||| or a failed insertion or deletion.
||| Just False means the element was absent.
||| Just True means the element was transferred.
||| On failure, both sets remain unchanged.
export
transfer :  Ord a
         => a
         -> Set1 s region a
         -> Set1 s region a
         -> F1 s (Maybe Bool)
transfer x =
  updateSets (\source, destination =>
    case Data.Set.member x source of
      False =>
        Just (source, destination, False)
      True => do
        source'      <- Data.Set.delete x source
        destination' <- Data.Set.insert x destination
        Just (source', destination', True))
