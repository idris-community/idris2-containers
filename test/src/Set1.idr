module Set1

import Hedgehog
import Data.List
import Data.Set1
import Data.Set
import Data.Linear.Ref1
import Data.Linear.Token

%hide Prelude.toList
%hide Prelude.Stream.(::)
%hide Prelude.Ops.infixl.(|>)
%hide Prelude.Ops.infixr.(<|)

afterSuccess :  F1 s Bool
             -> F1 s (Maybe a)
             -> F1 s (Maybe a)
afterSuccess action next t =
  let ok # t := action t
    in case ok of
         False =>
           Nothing # t
         True =>
           next t

afterJust :  F1 s (Maybe a)
          -> (a -> F1 s (Maybe b))
          -> F1 s (Maybe b)
afterJust action next t =
  let result # t := action t
    in case result of
         Nothing =>
           Nothing # t
         Just x =>
           next x t

afterCheckedSuccess :  F1 s (Maybe Bool)
                    -> F1 s (Maybe a)
                    -> F1 s (Maybe a)
afterCheckedSuccess action next t =
  let result # t := action t
    in case result of
         Just True =>
           next t
         _ =>
           Nothing # t

withSet :  Ord a
        => List a
        -> SetStore1 s region a
        -> (Set1 s region a -> F1 s (Maybe b))
        -> F1 s (Maybe b)
withSet xs store f t =
  let result # t := Data.Set1.fromList xs store t
    in case result of
         Nothing =>
           Nothing # t
         Just x =>
           f x t

withSets :  Ord a
         => List a
         -> List a
         -> SetStore1 s region a
         -> (Set1 s region a ->
             Set1 s region a ->
             F1 s (Maybe b))
         -> F1 s (Maybe b)
withSets xs ys store f =
  withSet xs store (\x =>
    withSet ys store (\y =>
      f x y))

initial : List Integer
initial =
  [5, 3]

initialAsc : List Integer
initialAsc =
  [3, 5]

runSet :  List Integer
       -> (forall s . forall region .
             Set1 s region Integer ->
             F1 s (Maybe a))
       -> Maybe a
runSet xs f =
  run1 $ \t =>
    Data.Set1.withStore
      (\store => withSet xs store f) t

runSets :  List Integer
        -> List Integer
        -> (forall s . forall region .
              Set1 s region Integer ->
              Set1 s region Integer ->
              F1 s (Maybe a))
        -> Maybe a
runSets xs ys f =
  run1 $ \t =>
    Data.Set1.withStore
      (\store => withSets xs ys store f) t

modifyAndList :  (Set1 s region a -> F1 s Bool)
              -> Set1 s region a
              -> F1 s (Maybe (List a))
modifyAndList f x =
  afterSuccess (f x) (Data.Set1.toList x)

modifySetsAndList :
     (Set1 s region a -> Set1 s region a -> F1 s Bool)
  -> Set1 s region a
  -> Set1 s region a
  -> F1 s (Maybe (List a))
modifySetsAndList f x y =
  afterSuccess (f x y) (Data.Set1.toList x)

resultAndList :  (Set1 s region a -> F1 s (Maybe b))
              -> Set1 s region a
              -> F1 s (Maybe (b, List a))
resultAndList f x =
  afterJust (f x) (\result =>
    afterJust (Data.Set1.toList x) (\xs => \t =>
      Just (result, xs) # t))

readSets :  Set1 s region a
         -> Set1 s region a
         -> F1 s (Maybe (List a, List a))
readSets x y =
  afterJust (Data.Set1.toList x) (\xs =>
    afterJust (Data.Set1.toList y) (\ys => \t =>
      Just (xs, ys) # t))

||| Check from to list against the immutable model.
prop_from_to_list : Property
prop_from_to_list = property $ do
  xs <- forAll (list (linear 0 20) anyBits8)
  expected <- evalMaybe $ Data.Set.fromList xs
  (run1 $ \t =>
    Data.Set1.withStore
      (\store =>
        withSet xs store Data.Set1.toList) t)
    === Just (Data.Set.toList expected)

prop_eq_refl : Property
prop_eq_refl = property1 $
  runSet initial
    (\x =>
      afterJust (Data.Set1.freeze x) (\snapshot => \t =>
        Just (snapshot == snapshot) # t))
    === Just True

prop_from_list : Property
prop_from_list = property1 $
  runSet [5, 3, 5] Data.Set1.toList
    === Just [3, 5]

prop_to_list : Property
prop_to_list = property1 $
  runSet initial Data.Set1.toList
    === Just initialAsc

prop_to_asc_list : Property
prop_to_asc_list = property1 $
  runSet initial Data.Set1.toAscList
    === Just initialAsc

prop_to_desc_list : Property
prop_to_desc_list = property1 $
  runSet initial Data.Set1.toDescList
    === Just initial

prop_null : Property
prop_null = property1 $
  runSet initial Data.Set1.null === Just False

prop_member : Property
prop_member = property1 $
  runSet initial (Data.Set1.member 5) === Just True

prop_notMember : Property
prop_notMember = property1 $
  runSet initial (Data.Set1.notMember 5) === Just False

||| Check singleton.
prop_singleton : Property
prop_singleton = property1 $
  (run1 $ \t =>
      Data.Set1.withStore (\store => \t =>
          let x     # t := Data.Set1.fromList [5, 3] store t
              y # t := Data.Set1.singleton 5 store t
          in Data.Set1.toList y t) t) === Just ([5])

||| Check empty.
prop_empty : Property
prop_empty = property1 $
  (run1 $ \t =>
      Data.Set1.withStore (\store => \t =>
          let x     # t := Data.Set1.fromList (the (List Nat) [5, 3]) store t
              y # t := Data.Set1.empty store t
          in Data.Set1.toList y t) t) === Just (the (List Nat) [])

prop_insert : Property
prop_insert = property1 $
  runSet initial (modifyAndList (Data.Set1.insert 6))
    === Just [3, 5, 6]

prop_delete : Property
prop_delete = property1 $
  runSet initial (modifyAndList (Data.Set1.delete 5))
    === Just [3]

prop_union : Property
prop_union = property1 $
  runSets initial [5, 7]
    (modifySetsAndList Data.Set1.union)
    === Just [3, 5, 7]

prop_difference : Property
prop_difference = property1 $
  runSets initial [5, 7]
    (modifySetsAndList Data.Set1.difference)
    === Just [3]

prop_intersection : Property
prop_intersection = property1 $
  runSets initial [5, 7]
    (modifySetsAndList Data.Set1.intersection)
    === Just [5]

runMapping :
     (forall s . forall region .
        SetStore1 s region Integer ->
        Set1 s region Integer ->
        F1 s (Maybe (Set1 s region Integer)))
  -> Maybe (List Integer, List Integer)
runMapping f =
  run1 $ \t =>
    Data.Set1.withStore
      (\store =>
        withSet initial store (\x =>
          afterJust (f store x) (\y =>
            readSets x y))) t

prop_map : Property
prop_map = property1 $
  runMapping
    (\store, x => Data.Set1.map store (\v => v * 4) x)
    === Just (initialAsc, [12, 20])

prop_map_id : Property
prop_map_id = property1 $
  runMapping
    (\store, x => Data.Set1.map store id x)
    === Just (initialAsc, initialAsc)

prop_isSubsetOf : Property
prop_isSubsetOf = property1 $
  runSets initial [3]
    (\x, y => Data.Set1.isSubsetOf y x)
    === Just True

prop_isProperSubsetOf : Property
prop_isProperSubsetOf = property1 $
  runSets initial [3]
    (\x, y => Data.Set1.isProperSubsetOf y x)
    === Just True

prop_proper_subset_equal : Property
prop_proper_subset_equal = property1 $
  runSet initial
    (\x => Data.Set1.isProperSubsetOf x x)
    === Just False

prop_disjoint : Property
prop_disjoint = property1 $
  runSets initial [7] Data.Set1.disjoint
    === Just True

prop_lookupIndex : Property
prop_lookupIndex = property1 $
  runSet initial (Data.Set1.lookupIndex 2)
    === Just Nothing

prop_findIndex : Property
prop_findIndex = property1 $
  runSet initial (Data.Set1.findIndex 3)
    === Just (Just 0)

prop_elemAt : Property
prop_elemAt = property1 $
  runSet initial (Data.Set1.elemAt 0)
    === Just (Just 3)

prop_deleteAt : Property
prop_deleteAt = property1 $
  runSet initial
    (\x =>
      afterCheckedSuccess
        (Data.Set1.deleteAt 0 x)
        (Data.Set1.toList x))
    === Just [5]

prop_findMin : Property
prop_findMin = property1 $
  runSet initial Data.Set1.findMin
    === Just (Just 3)

prop_findMax : Property
prop_findMax = property1 $
  runSet initial Data.Set1.findMax
    === Just (Just 5)

prop_lookupMin : Property
prop_lookupMin = property1 $
  runSet initial Data.Set1.lookupMin
    === Just (Just 3)

prop_lookupMax : Property
prop_lookupMax = property1 $
  runSet initial Data.Set1.lookupMax
    === Just (Just 5)

prop_deleteMin : Property
prop_deleteMin = property1 $
  runSet initial (modifyAndList Data.Set1.deleteMin)
    === Just [5]

prop_deleteMax : Property
prop_deleteMax = property1 $
  runSet initial (modifyAndList Data.Set1.deleteMax)
    === Just [3]

prop_deleteFindMin : Property
prop_deleteFindMin = property1 $
  runSet initial (resultAndList Data.Set1.deleteFindMin)
    === Just (Just 3, [5])

prop_deleteFindMax : Property
prop_deleteFindMax = property1 $
  runSet initial (resultAndList Data.Set1.deleteFindMax)
    === Just (Just 5, [3])

prop_minView : Property
prop_minView = property1 $
  runSet initial (resultAndList Data.Set1.minView)
    === Just (Just 3, [5])

prop_maxView : Property
prop_maxView = property1 $
  runSet initial (resultAndList Data.Set1.maxView)
    === Just (Just 5, [3])

prop_lookupLT : Property
prop_lookupLT = property1 $
  runSet initial (Data.Set1.lookupLT 3)
    === Just Nothing

prop_lookupGT : Property
prop_lookupGT = property1 $
  runSet initial (Data.Set1.lookupGT 4)
    === Just (Just 5)

prop_lookupLE : Property
prop_lookupLE = property1 $
  runSet initial (Data.Set1.lookupLE 2)
    === Just Nothing

prop_lookupGE : Property
prop_lookupGE = property1 $
  runSet initial (Data.Set1.lookupGE 3)
    === Just (Just 3)

prop_filter : Property
prop_filter = property1 $
  runSet initial
    (modifyAndList (Data.Set1.filter (> 3)))
    === Just [5]

prop_take : Property
prop_take = property1 $
  runSet initial
    (modifyAndList (Data.Set1.take 1))
    === Just [3]

prop_drop : Property
prop_drop = property1 $
  runSet initial
    (modifyAndList (Data.Set1.drop 1))
    === Just [5]

prop_takeWhileAntitone : Property
prop_takeWhileAntitone = property1 $
  runSet initial
    (modifyAndList (Data.Set1.takeWhileAntitone (< 5)))
    === Just [3]

prop_dropWhileAntitone : Property
prop_dropWhileAntitone = property1 $
  runSet initial
    (modifyAndList (Data.Set1.dropWhileAntitone (< 5)))
    === Just [5]

prop_foldl : Property
prop_foldl = property1 $
  runSet initial (Data.Set1.foldl (+) 0)
    === Just 8

prop_foldr : Property
prop_foldr = property1 $
  runSet initial (Data.Set1.foldr (+) 0)
    === Just 8

prop_size : Property
prop_size = property1 $
  runSet initial Data.Set1.size
    === Just 2

transferAndRead :
     Ord a
  => a
  -> Set1 s region a
  -> Set1 s region a
  -> F1 s (Maybe (Bool, List a, List a))
transferAndRead v x y =
  afterJust (Data.Set1.transfer v x y) (\moved =>
    afterJust (readSets x y) (\(xs, ys) => \t =>
      Just (moved, xs, ys) # t))

prop_transfer : Property
prop_transfer = property1 $
  runSets initial [7] (transferAndRead 3)
    === Just (True, [5], [3, 7])

prop_transfer_missing : Property
prop_transfer_missing = property1 $
  runSets initial [7] (transferAndRead 9)
    === Just (False, initialAsc, [7])

prop_store_isolation : Property
prop_store_isolation = property1 $
  runSets initial [7]
    (\x, y =>
      afterSuccess
        (Data.Set1.insert 9 x)
        (readSets x y))
    === Just ([3, 5, 9], [7])

prop_freeze_snapshot : Property
prop_freeze_snapshot = property1 $
  runSet initial
    (\x =>
      afterJust (Data.Set1.freeze x) (\old =>
        afterSuccess
          (Data.Set1.insert 9 x)
          (afterJust (Data.Set1.freeze x) (\new => \t =>
            Just (Data.Set.toList old,
                  Data.Set.toList new) # t))))
    === Just (initialAsc, [3, 5, 9])

prop_allocation_isolation : Property
prop_allocation_isolation = property1 $
  (run1 $ \t =>
    Data.Set1.withStore
      (\store =>
        withSet (the (List Integer) [1]) store (\first =>
          withSet [2] store (\second =>
            withSet [3] store (\third => \t =>
              let ok # t := Data.Set1.insert 4 second t
                  xy # t := readSets first second t
                  zs # t := Data.Set1.toList third t
                in case (ok, xy, zs) of
                     (True, Just (xs, ys), Just zs') =>
                       Just (xs, ys, zs') # t
                     _ =>
                       Nothing # t)))) t)
    === Just ([1], [2, 4], [3])

prop_region_isolation : Property
prop_region_isolation = property1 $
  (run1 $ \t =>
    let x # t :=
          Data.Set1.withStore
            (\store =>
              withSet
                (the (List Integer) [1, 3])
                store
                Data.Set1.toList) t
        y # t :=
          Data.Set1.withStore
            (\store =>
              withSet
                (the (List Integer) [2, 4])
                store
                Data.Set1.toList) t
      in (x, y) # t)
    === (Just [1, 3], Just [2, 4])

prop_fromList_empty : Property
prop_fromList_empty = property1 $
  runSet [] Data.Set1.null === Just True

prop_findIndex_absent : Property
prop_findIndex_absent = property1 $
  runSet initial (Data.Set1.findIndex 7)
    === Just Nothing

prop_elemAt_outOfRange : Property
prop_elemAt_outOfRange = property1 $
  runSet initial (Data.Set1.elemAt 2)
    === Just Nothing

prop_deleteAt_outOfRange : Property
prop_deleteAt_outOfRange = property1 $
  runSet initial
    (resultAndList (Data.Set1.deleteAt 2))
    === Just (False, initialAsc)

prop_delete_absent : Property
prop_delete_absent = property1 $
  runSet initial
    (modifyAndList (Data.Set1.delete 7))
    === Just initialAsc

prop_insert_existing : Property
prop_insert_existing = property1 $
  runSet initial
    (modifyAndList (Data.Set1.insert 5))
    === Just initialAsc

prop_findMin_empty : Property
prop_findMin_empty = property1 $
  runSet [] Data.Set1.findMin
    === Just Nothing

prop_findMax_empty : Property
prop_findMax_empty = property1 $
  runSet [] Data.Set1.findMax
    === Just Nothing

prop_minView_empty : Property
prop_minView_empty = property1 $
  runSet [] (resultAndList Data.Set1.minView)
    === Just (Nothing, [])

prop_maxView_empty : Property
prop_maxView_empty = property1 $
  runSet [] (resultAndList Data.Set1.maxView)
    === Just (Nothing, [])

prop_map_duplicates : Property
prop_map_duplicates = property1 $
  runMapping
    (\store, x =>
      Data.Set1.map store (const 0) x)
    === Just (initialAsc, [0])

prop_map_reverse_order : Property
prop_map_reverse_order = property1 $
  runMapping
    (\store, x =>
      Data.Set1.map store negate x)
    === Just (initialAsc, [-5, -3])

prop_filter_empty : Property
prop_filter_empty = property1 $
  runSet initial
    (modifyAndList (Data.Set1.filter (const False)))
    === Just []

prop_transfer_to_empty : Property
prop_transfer_to_empty = property1 $
  runSets initial [] (transferAndRead 3)
    === Just (True, [5], [3])

prop_transfer_from_empty : Property
prop_transfer_from_empty = property1 $
  runSets [] initial (transferAndRead 3)
    === Just (False, [], initialAsc)

prop_transfer_existing : Property
prop_transfer_existing = property1 $
  runSets initial [3, 7] (transferAndRead 3)
    === Just (True, [5], [3, 7])

prop_insert_parity : Property
prop_insert_parity = property $ do
  xs <- forAll (list (linear 0 100) anyBits8)
  v  <- forAll anyBits8
  original <- evalMaybe $ Data.Set.fromList xs
  expected <- evalMaybe $ Data.Set.insert v original
  (run1 $ \t =>
    Data.Set1.withStore
      (\store =>
        withSet xs store
          (modifyAndList (Data.Set1.insert v))) t)
    === Just (Data.Set.toList expected)

prop_delete_parity : Property
prop_delete_parity = property $ do
  xs <- forAll (list (linear 0 100) anyBits8)
  v  <- forAll anyBits8
  original <- evalMaybe $ Data.Set.fromList xs
  expected <- evalMaybe $ Data.Set.delete v original
  (run1 $ \t =>
    Data.Set1.withStore
      (\store =>
        withSet xs store
          (modifyAndList (Data.Set1.delete v))) t)
    === Just (Data.Set.toList expected)

prop_union_parity : Property
prop_union_parity = property $ do
  xs <- forAll (list (linear 0 100) anyBits8)
  ys <- forAll (list (linear 0 100) anyBits8)
  s1 <- evalMaybe $ Data.Set.fromList xs
  s2 <- evalMaybe $ Data.Set.fromList ys
  expected <- evalMaybe $ Data.Set.union s1 s2
  (run1 $ \t =>
    Data.Set1.withStore
      (\store =>
        withSets xs ys store
          (modifySetsAndList Data.Set1.union)) t)
    === Just (Data.Set.toList expected)

prop_difference_parity : Property
prop_difference_parity = property $ do
  xs <- forAll (list (linear 0 100) anyBits8)
  ys <- forAll (list (linear 0 100) anyBits8)
  s1 <- evalMaybe $ Data.Set.fromList xs
  s2 <- evalMaybe $ Data.Set.fromList ys
  expected <- evalMaybe $ Data.Set.difference s1 s2
  (run1 $ \t =>
    Data.Set1.withStore
      (\store =>
        withSets xs ys store
          (modifySetsAndList Data.Set1.difference)) t)
    === Just (Data.Set.toList expected)

prop_intersection_parity : Property
prop_intersection_parity = property $ do
  xs <- forAll (list (linear 0 100) anyBits8)
  ys <- forAll (list (linear 0 100) anyBits8)
  s1 <- evalMaybe $ Data.Set.fromList xs
  s2 <- evalMaybe $ Data.Set.fromList ys
  expected <- evalMaybe $ Data.Set.intersection s1 s2
  (run1 $ \t =>
    Data.Set1.withStore
      (\store =>
        withSets xs ys store
          (modifySetsAndList Data.Set1.intersection)) t)
    === Just (Data.Set.toList expected)

export
props : Group
props = MkGroup "Set1"
  [ ("prop_from_to_list", prop_from_to_list)
  , ("prop_eq_refl", prop_eq_refl)
  , ("prop_from_list", prop_from_list)
  , ("prop_to_list", prop_to_list)
  , ("prop_to_asc_list", prop_to_asc_list)
  , ("prop_to_desc_list", prop_to_desc_list)
  , ("prop_null", prop_null)
  , ("prop_member", prop_member)
  , ("prop_notMember", prop_notMember)
  , ("prop_singleton", prop_singleton)
  , ("prop_empty", prop_empty)
  , ("prop_insert", prop_insert)
  , ("prop_delete", prop_delete)
  , ("prop_union", prop_union)
  , ("prop_difference", prop_difference)
  , ("prop_intersection", prop_intersection)
  , ("prop_map", prop_map)
  , ("prop_map_id", prop_map_id)
  , ("prop_isSubsetOf", prop_isSubsetOf)
  , ("prop_isProperSubsetOf", prop_isProperSubsetOf)
  , ("prop_proper_subset_equal", prop_proper_subset_equal)
  , ("prop_disjoint", prop_disjoint)
  , ("prop_lookupIndex", prop_lookupIndex)
  , ("prop_findIndex", prop_findIndex)
  , ("prop_elemAt", prop_elemAt)
  , ("prop_deleteAt", prop_deleteAt)
  , ("prop_findMin", prop_findMin)
  , ("prop_findMax", prop_findMax)
  , ("prop_lookupMin", prop_lookupMin)
  , ("prop_lookupMax", prop_lookupMax)
  , ("prop_deleteMin", prop_deleteMin)
  , ("prop_deleteMax", prop_deleteMax)
  , ("prop_deleteFindMin", prop_deleteFindMin)
  , ("prop_deleteFindMax", prop_deleteFindMax)
  , ("prop_minView", prop_minView)
  , ("prop_maxView", prop_maxView)
  , ("prop_lookupLT", prop_lookupLT)
  , ("prop_lookupGT", prop_lookupGT)
  , ("prop_lookupLE", prop_lookupLE)
  , ("prop_lookupGE", prop_lookupGE)
  , ("prop_filter", prop_filter)
  , ("prop_take", prop_take)
  , ("prop_drop", prop_drop)
  , ("prop_takeWhileAntitone", prop_takeWhileAntitone)
  , ("prop_dropWhileAntitone", prop_dropWhileAntitone)
  , ("prop_foldl", prop_foldl)
  , ("prop_foldr", prop_foldr)
  , ("prop_size", prop_size)
  , ("prop_transfer", prop_transfer)
  , ("prop_transfer_missing", prop_transfer_missing)
  , ("prop_store_isolation", prop_store_isolation)
  , ("prop_freeze_snapshot", prop_freeze_snapshot)
  , ("prop_allocation_isolation", prop_allocation_isolation)
  , ("prop_region_isolation", prop_region_isolation)
  , ("prop_fromList_empty", prop_fromList_empty)
  , ("prop_findIndex_absent", prop_findIndex_absent)
  , ("prop_elemAt_outOfRange", prop_elemAt_outOfRange)
  , ("prop_deleteAt_outOfRange", prop_deleteAt_outOfRange)
  , ("prop_delete_absent", prop_delete_absent)
  , ("prop_insert_existing", prop_insert_existing)
  , ("prop_findMin_empty", prop_findMin_empty)
  , ("prop_findMax_empty", prop_findMax_empty)
  , ("prop_minView_empty", prop_minView_empty)
  , ("prop_maxView_empty", prop_maxView_empty)
  , ("prop_map_duplicates", prop_map_duplicates)
  , ("prop_map_reverse_order", prop_map_reverse_order)
  , ("prop_filter_empty", prop_filter_empty)
  , ("prop_transfer_to_empty", prop_transfer_to_empty)
  , ("prop_transfer_from_empty", prop_transfer_from_empty)
  , ("prop_transfer_existing", prop_transfer_existing)
  , ("prop_insert_parity", prop_insert_parity)
  , ("prop_delete_parity", prop_delete_parity)
  , ("prop_union_parity", prop_union_parity)
  , ("prop_difference_parity", prop_difference_parity)
  , ("prop_intersection_parity", prop_intersection_parity)
  ]
