module Map1

import Hedgehog
import Data.List
import Data.Map1
import Data.Map
import Data.Linear.Ref1
import Data.Linear.Token

%hide Prelude.toList
%hide Prelude.Stream.(::)
%hide Prelude.Ops.infixl.(|>)
%hide Prelude.Ops.infixr.(<|)

withMap :  Ord k
        => Eq v
        => Eq (Map k v)
        => List (k, v)
        -> MapStore1 s region k v
        -> (Map1 s region k v -> F1 s (Maybe b))
        -> F1 s (Maybe b)
withMap xs store f t =
  let result # t := Data.Map1.fromList xs store t
    in case result of
         Nothing =>
           Nothing # t
         Just m =>
           f m t

withMaps :  Ord k
         => Eq v
         => Eq (Map k v)
         => List (k, v)
         -> List (k, v)
         -> MapStore1 s region k v
         -> (Map1 s region k v ->
             Map1 s region k v ->
             F1 s (Maybe b))
         -> F1 s (Maybe b)
withMaps xs ys store f =
  withMap xs store (\x =>
    withMap ys store (\y =>
      f x y))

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

initial : List (Integer, Integer)
initial =
  [(5, 0), (3, 1)]

initialAsc : List (Integer, Integer)
initialAsc =
  [(3, 1), (5, 0)]

runMap :  List (Integer, Integer)
       -> (forall s . forall region .
             Map1 s region Integer Integer ->
             F1 s (Maybe a))
       -> Maybe a
runMap xs f =
  run1 $ \t =>
    Data.Map1.withStore
      (\store => withMap xs store f) t

runMaps :  List (Integer, Integer)
        -> List (Integer, Integer)
        -> (forall s . forall region .
              Map1 s region Integer Integer ->
              Map1 s region Integer Integer ->
              F1 s (Maybe a))
        -> Maybe a
runMaps xs ys f =
  run1 $ \t =>
    Data.Map1.withStore
      (\store => withMaps xs ys store f) t

modifyAndList :  (Map1 s region k v -> F1 s Bool)
              -> Map1 s region k v
              -> F1 s (Maybe (List (k, v)))
modifyAndList f m =
  afterSuccess (f m) (Data.Map1.toList m)

modifyMapsAndList :
     (Map1 s region k v -> Map1 s region k v -> F1 s Bool)
  -> Map1 s region k v
  -> Map1 s region k v
  -> F1 s (Maybe (List (k, v)))
modifyMapsAndList f x y =
  afterSuccess (f x y) (Data.Map1.toList x)

resultAndList :  (Map1 s region k v -> F1 s (Maybe a))
              -> Map1 s region k v
              -> F1 s (Maybe (a, List (k, v)))
resultAndList f m =
  afterJust (f m) (\result =>
    afterJust (Data.Map1.toList m) (\xs => \t =>
      Just (result, xs) # t))

||| Check from to list against the immutable model.
prop_from_to_list : Property
prop_from_to_list = property $ do
  ks <- forAll (list (linear 0 20) anyBits8)
  vs <- forAll (list (linear 0 20) anyBits8)
  let xs = zip ks vs
  expected <- evalMaybe $ Data.Map.fromList xs
  (run1 $ \t =>
    Data.Map1.withStore
      (\store =>
        withMap xs store Data.Map1.toList) t)
    === Just (Data.Map.toList expected)

prop_eq_refl : Property
prop_eq_refl = property1 $
  runMap initial
    (\x =>
      afterJust (Data.Map1.freeze x) (\snapshot => \t =>
        Just (snapshot == snapshot) # t))
    === Just True

prop_from_list : Property
prop_from_list = property1 $
  runMap [(5, 0), (3, 1), (5, 2)] Data.Map1.toList
    === Just [(3, 1), (5, 2)]

prop_to_list : Property
prop_to_list = property1 $
  runMap initial Data.Map1.toList
    === Just initialAsc

prop_to_asc_list : Property
prop_to_asc_list = property1 $
  runMap initial Data.Map1.toAscList
    === Just initialAsc

prop_to_desc_list : Property
prop_to_desc_list = property1 $
  runMap initial Data.Map1.toDescList
    === Just initial

prop_null : Property
prop_null = property1 $
  runMap initial Data.Map1.null === Just False

prop_member : Property
prop_member = property1 $
  runMap initial (Data.Map1.member 5) === Just True

prop_notMember : Property
prop_notMember = property1 $
  runMap initial (Data.Map1.notMember 5) === Just False

||| Check singleton.
prop_singleton : Property
prop_singleton = property1 $
  (run1 $ \t =>
      Data.Map1.withStore (\store => \t =>
          let x     # t := Data.Map1.fromList [(5, 0), (3, 1)] store t
              y # t := Data.Map1.singleton 5 1 store t
          in Data.Map1.toList y t) t) === Just ([(5, 1)])

||| Check empty.
prop_empty : Property
prop_empty = property1 $
  (run1 $ \t =>
      Data.Map1.withStore (\store => \t =>
          let x     # t := Data.Map1.fromList (the (List (Nat, Nat)) [(5, 0), (3, 1)]) store t
              y # t := Data.Map1.empty store t
          in Data.Map1.toList y t) t) === Just (the (List (Nat, Nat)) [])

prop_insert : Property
prop_insert = property1 $
  runMap initial (modifyAndList (Data.Map1.insert 5 1))
    === Just [(3, 1), (5, 1)]

prop_delete : Property
prop_delete = property1 $
  runMap initial (modifyAndList (Data.Map1.delete 5))
    === Just [(3, 1)]

prop_adjust : Property
prop_adjust = property1 $
  runMap initial
    (modifyAndList (Data.Map1.adjust (\v => v + 3) 5))
    === Just [(3, 1), (5, 3)]

prop_update : Property
prop_update = property1 $
  runMap initial
    (modifyAndList (Data.Map1.update (\v => Just (v + 4)) 5))
    === Just [(3, 1), (5, 4)]

prop_alterF : Property
prop_alterF = property1 $
  runMap initial
    (modifyAndList (Data.Map1.alter (\_ => Nothing) 5))
    === Just [(3, 1)]

prop_alterG : Property
prop_alterG = property1 $
  runMap initial
    (modifyAndList (Data.Map1.alter (\_ => Just 4) 5))
    === Just [(3, 1), (5, 4)]

prop_insertWith : Property
prop_insertWith = property1 $
  runMap initial
    (modifyAndList (Data.Map1.insertWith (+) 5 2))
    === Just [(3, 1), (5, 2)]

prop_insertWithKey : Property
prop_insertWithKey = property1 $
  runMap initial
    (modifyAndList
      (Data.Map1.insertWithKey
        (\k, n, old => k + n + old) 5 2))
    === Just [(3, 1), (5, 7)]

prop_insertLookupWithKey : Property
prop_insertLookupWithKey = property1 $
  runMap initial
    (resultAndList
      (Data.Map1.insertLookupWithKey
        (\_, n, old => n + old) 5 2))
    === Just (Just 0, [(3, 1), (5, 2)])

prop_updateWithKey : Property
prop_updateWithKey = property1 $
  runMap initial
    (modifyAndList
      (Data.Map1.updateWithKey (\k, v => Just (k + v)) 5))
    === Just [(3, 1), (5, 5)]

prop_updateLookupWithKey : Property
prop_updateLookupWithKey = property1 $
  runMap initial
    (resultAndList
      (Data.Map1.updateLookupWithKey
        (\_, v => Just (v + 3)) 3))
    === Just (Just 4, [(3, 4), (5, 0)])

prop_union : Property
prop_union = property1 $
  runMaps initial [(5, 2), (7, 1)]
    (modifyMapsAndList Data.Map1.union)
    === Just [(3, 1), (5, 0), (7, 1)]

prop_difference : Property
prop_difference = property1 $
  runMaps initial [(5, 2), (7, 1)]
    (modifyMapsAndList Data.Map1.difference)
    === Just [(3, 1)]

prop_intersection : Property
prop_intersection = property1 $
  runMaps initial [(5, 2), (7, 1)]
    (modifyMapsAndList Data.Map1.intersection)
    === Just [(5, 0)]

prop_unionWith : Property
prop_unionWith = property1 $
  runMaps initial [(5, 2)]
    (modifyMapsAndList (Data.Map1.unionWith (+)))
    === Just [(3, 1), (5, 2)]

prop_unionWithKey : Property
prop_unionWithKey = property1 $
  runMaps initial [(5, 2)]
    (modifyMapsAndList
      (Data.Map1.unionWithKey (\k, a, b => k + a + b)))
    === Just [(3, 1), (5, 7)]

prop_isSubmapOf : Property
prop_isSubmapOf = property1 $
  runMaps initial [(3, 1)]
    (\x, y => Data.Map1.isSubmapOf y x)
    === Just True

prop_isProperSubmapOf : Property
prop_isProperSubmapOf = property1 $
  runMaps initial [(3, 1)]
    (\x, y => Data.Map1.isProperSubmapOf y x)
    === Just True

prop_lookupIndex : Property
prop_lookupIndex = property1 $
  runMap initial (Data.Map1.lookupIndex 2)
    === Just Nothing

prop_lookupLT : Property
prop_lookupLT = property1 $
  runMap initial (Data.Map1.lookupLT 3)
    === Just Nothing

prop_lookupGT : Property
prop_lookupGT = property1 $
  runMap initial (Data.Map1.lookupGT 4)
    === Just (Just (5, 0))

prop_lookupLE : Property
prop_lookupLE = property1 $
  runMap initial (Data.Map1.lookupLE 2)
    === Just Nothing

prop_lookupGE : Property
prop_lookupGE = property1 $
  runMap initial (Data.Map1.lookupGE 3)
    === Just (Just (3, 1))

prop_findIndex : Property
prop_findIndex = property1 $
  runMap initial (Data.Map1.findIndex 3)
    === Just (Just 0)

prop_elemAt : Property
prop_elemAt = property1 $
  runMap initial (Data.Map1.elemAt 0)
    === Just (Just (3, 1))

prop_updateAt : Property
prop_updateAt = property1 $
  runMap initial
    (\x =>
      afterJust
        (Data.Map1.updateAt (\_, _ => Just 4) 0 x)
        (\ok => \t =>
          case ok of
            False =>
              Nothing # t
            True =>
              Data.Map1.toList x t))
    === Just [(3, 4), (5, 0)]

prop_findMin : Property
prop_findMin = property1 $
  runMap initial Data.Map1.findMin
    === Just (Just (3, 1))

prop_findMax : Property
prop_findMax = property1 $
  runMap initial Data.Map1.findMax
    === Just (Just (5, 0))

prop_lookupMin : Property
prop_lookupMin = property1 $
  runMap initial Data.Map1.lookupMin
    === Just (Just (3, 1))

prop_lookupMax : Property
prop_lookupMax = property1 $
  runMap initial Data.Map1.lookupMax
    === Just (Just (5, 0))

prop_deleteMin : Property
prop_deleteMin = property1 $
  runMap initial (modifyAndList Data.Map1.deleteMin)
    === Just [(5, 0)]

prop_deleteMax : Property
prop_deleteMax = property1 $
  runMap initial (modifyAndList Data.Map1.deleteMax)
    === Just [(3, 1)]

prop_deleteFindMin : Property
prop_deleteFindMin = property1 $
  runMap initial (resultAndList Data.Map1.deleteFindMin)
    === Just (Just (3, 1), [(5, 0)])

prop_deleteFindMax : Property
prop_deleteFindMax = property1 $
  runMap initial (resultAndList Data.Map1.deleteFindMax)
    === Just (Just (5, 0), [(3, 1)])

prop_minView : Property
prop_minView = property1 $
  runMap initial (resultAndList Data.Map1.minView)
    === Just (Just 1, [(5, 0)])

prop_maxView : Property
prop_maxView = property1 $
  runMap initial (resultAndList Data.Map1.maxView)
    === Just (Just 0, [(3, 1)])

prop_minViewWithKey : Property
prop_minViewWithKey = property1 $
  runMap initial (resultAndList Data.Map1.minViewWithKey)
    === Just (Just (3, 1), [(5, 0)])

prop_maxViewWithKey : Property
prop_maxViewWithKey = property1 $
  runMap initial (resultAndList Data.Map1.maxViewWithKey)
    === Just (Just (5, 0), [(3, 1)])

prop_updateMin : Property
prop_updateMin = property1 $
  runMap initial
    (modifyAndList (Data.Map1.updateMin (\_ => Just 4)))
    === Just [(3, 4), (5, 0)]

prop_updateMax : Property
prop_updateMax = property1 $
  runMap initial
    (modifyAndList (Data.Map1.updateMax (\_ => Just 4)))
    === Just [(3, 1), (5, 4)]

prop_updateMinWithKey : Property
prop_updateMinWithKey = property1 $
  runMap initial
    (modifyAndList
      (Data.Map1.updateMinWithKey (\_, _ => Just 4)))
    === Just [(3, 4), (5, 0)]

prop_updateMaxWithKey : Property
prop_updateMaxWithKey = property1 $
  runMap initial
    (modifyAndList
      (Data.Map1.updateMaxWithKey (\_, _ => Just 4)))
    === Just [(3, 1), (5, 4)]

runMapping :
     (forall s . forall region .
        MapStore1 s region Integer Integer ->
        Map1 s region Integer Integer ->
        F1 s (Maybe (Map1 s region Integer Integer)))
  -> Maybe (List (Integer, Integer), List (Integer, Integer))
runMapping f =
  run1 $ \t =>
    Data.Map1.withStore
      (\store =>
        withMap initial store (\x =>
          afterJust (f store x) (\y =>
            afterJust (Data.Map1.toList x) (\xs =>
              afterJust (Data.Map1.toList y) (\ys => \t =>
                Just (xs, ys) # t))))) t

prop_map : Property
prop_map = property1 $
  runMapping
    (\store, x => Data.Map1.map store (\v => v + 4) x)
    === Just (initialAsc, [(3, 5), (5, 4)])

prop_map_id : Property
prop_map_id = property1 $
  runMapping
    (\store, x => Data.Map1.map store id x)
    === Just (initialAsc, initialAsc)

prop_mapWithKey : Property
prop_mapWithKey = property1 $
  runMapping
    (\store, x =>
      Data.Map1.mapWithKey store (\k, v => k + v) x)
    === Just (initialAsc, [(3, 4), (5, 5)])

prop_mapMaybe : Property
prop_mapMaybe = property1 $
  runMapping
    (\store, x =>
      Data.Map1.mapMaybe store
        (\v => if v == 0 then Nothing else Just v) x)
    === Just (initialAsc, [(3, 1)])

prop_mapMaybeWithKey : Property
prop_mapMaybeWithKey = property1 $
  runMapping
    (\store, x =>
      Data.Map1.mapMaybeWithKey store
        (\k, v => if k == 3 then Just v else Nothing) x)
    === Just (initialAsc, [(3, 1)])

prop_filter : Property
prop_filter = property1 $
  runMap initial
    (modifyAndList (Data.Map1.filter (== 1)))
    === Just [(3, 1)]

prop_filterWithKey : Property
prop_filterWithKey = property1 $
  runMap initial
    (modifyAndList (Data.Map1.filterWithKey (\k, _ => k == 5)))
    === Just [(5, 0)]

prop_keys : Property
prop_keys = property1 $
  runMap initial Data.Map1.keys
    === Just [3, 5]

prop_values : Property
prop_values = property1 $
  runMap initial Data.Map1.values
    === Just [1, 0]

prop_foldl : Property
prop_foldl = property1 $
  runMap initial (Data.Map1.foldl (+) 0)
    === Just 1

prop_foldr : Property
prop_foldr = property1 $
  runMap initial (Data.Map1.foldr (+) 0)
    === Just 1

prop_foldlWithKey : Property
prop_foldlWithKey = property1 $
  runMap initial
    (Data.Map1.foldlWithKey (\acc, k, v => acc + k + v) 0)
    === Just 9

prop_foldrWithKey : Property
prop_foldrWithKey = property1 $
  runMap initial
    (Data.Map1.foldrWithKey (\k, v, acc => acc + k + v) 0)
    === Just 9

readMaps :  Map1 s region k v
         -> Map1 s region k v
         -> F1 s (Maybe (List (k, v), List (k, v)))
readMaps x y =
  afterJust (Data.Map1.toList x) (\xs =>
    afterJust (Data.Map1.toList y) (\ys => \t =>
      Just (xs, ys) # t))

prop_swap : Property
prop_swap = property1 $
  runMaps initial [(8, 2)]
    (\x, y =>
      afterSuccess
        (Data.Map1.swap x y)
        (readMaps x y))
    === Just ([(8, 2)], initialAsc)

prop_swap_self : Property
prop_swap_self = property1 $
  runMap initial
    (\x =>
      afterSuccess
        (Data.Map1.swap x x)
        (Data.Map1.toList x))
    === Just initialAsc

prop_store_isolation : Property
prop_store_isolation = property1 $
  runMaps initial [(8, 2)]
    (\x, y =>
      afterSuccess
        (Data.Map1.insert 9 4 x)
        (readMaps x y))
    === Just ([(3, 1), (5, 0), (9, 4)], [(8, 2)])

prop_freeze_snapshot : Property
prop_freeze_snapshot = property1 $
  runMap initial
    (\x =>
      afterJust (Data.Map1.freeze x) (\old =>
        afterSuccess
          (Data.Map1.insert 5 4 x)
          (afterJust (Data.Map1.freeze x) (\new => \t =>
            Just (Data.Map.toList old,
                  Data.Map.toList new) # t))))
    === Just (initialAsc, [(3, 1), (5, 4)])

prop_allocation_isolation : Property
prop_allocation_isolation = property1 $
  (run1 $ \t =>
    Data.Map1.withStore
      (\store =>
        withMap (the (List (Integer, Integer)) [(1, 2)])
          store (\first =>
            withMap [(1, 3)] store (\second =>
              withMap [(1, 4)] store (\third => \t =>
                let ok # t := Data.Map1.insert 2 5 second t
                    xy # t := readMaps first second t
                    zs # t := Data.Map1.toList third t
                  in case (ok, xy, zs) of
                       (True, Just (xs, ys), Just zs') =>
                         Just (xs, ys, zs') # t
                       _ =>
                         Nothing # t)))) t)
    === Just ([(1, 2)], [(1, 3), (2, 5)], [(1, 4)])

prop_region_isolation : Property
prop_region_isolation = property1 $
  (run1 $ \t =>
    let x # t :=
          Data.Map1.withStore
            (\store =>
              withMap
                (the (List (Integer, Integer))
                  [(1, 10), (2, 30)])
                store
                Data.Map1.toList) t
        y # t :=
          Data.Map1.withStore
            (\store =>
              withMap
                (the (List (Integer, Integer)) [(1, 20)])
                store
                Data.Map1.toList) t
      in (x, y) # t)
    === (Just [(1, 10), (2, 30)], Just [(1, 20)])

prop_fromList_empty : Property
prop_fromList_empty = property1 $
  runMap [] Data.Map1.null
    === Just True

prop_find_absent : Property
prop_find_absent = property1 $
  runMap initial (Data.Map1.find 7)
    === Just Nothing

prop_findIndex_absent : Property
prop_findIndex_absent = property1 $
  runMap initial (Data.Map1.findIndex 7)
    === Just Nothing

prop_elemAt_outOfRange : Property
prop_elemAt_outOfRange = property1 $
  runMap initial (Data.Map1.elemAt 2)
    === Just Nothing

prop_updateAt_outOfRange : Property
prop_updateAt_outOfRange = property1 $
  runMap initial
    (resultAndList
      (Data.Map1.updateAt (\_, _ => Just 4) 2))
    === Just (False, initialAsc)

prop_delete_absent : Property
prop_delete_absent = property1 $
  runMap initial
    (modifyAndList (Data.Map1.delete 7))
    === Just initialAsc

prop_minView_empty : Property
prop_minView_empty = property1 $
  runMap [] (resultAndList Data.Map1.minView)
    === Just (Nothing, [])

prop_maxView_empty : Property
prop_maxView_empty = property1 $
  runMap [] (resultAndList Data.Map1.maxView)
    === Just (Nothing, [])

prop_mapMaybe_empty : Property
prop_mapMaybe_empty = property1 $
  runMapping
    (\store, x =>
      Data.Map1.mapMaybe store (\_ => Nothing) x)
    === Just (initialAsc, [])

export
props : Group
props = MkGroup "Map1"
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
  , ("prop_adjust", prop_adjust)
  , ("prop_update", prop_update)
  , ("prop_alterF", prop_alterF)
  , ("prop_alterG", prop_alterG)
  , ("prop_insertWith", prop_insertWith)
  , ("prop_insertWithKey", prop_insertWithKey)
  , ("prop_insertLookupWithKey", prop_insertLookupWithKey)
  , ("prop_updateWithKey", prop_updateWithKey)
  , ("prop_updateLookupWithKey", prop_updateLookupWithKey)
  , ("prop_union", prop_union)
  , ("prop_difference", prop_difference)
  , ("prop_intersection", prop_intersection)
  , ("prop_unionWith", prop_unionWith)
  , ("prop_unionWithKey", prop_unionWithKey)
  , ("prop_isSubmapOf", prop_isSubmapOf)
  , ("prop_isProperSubmapOf", prop_isProperSubmapOf)
  , ("prop_lookupIndex", prop_lookupIndex)
  , ("prop_lookupLT", prop_lookupLT)
  , ("prop_lookupGT", prop_lookupGT)
  , ("prop_lookupLE", prop_lookupLE)
  , ("prop_lookupGE", prop_lookupGE)
  , ("prop_findIndex", prop_findIndex)
  , ("prop_elemAt", prop_elemAt)
  , ("prop_updateAt", prop_updateAt)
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
  , ("prop_minViewWithKey", prop_minViewWithKey)
  , ("prop_maxViewWithKey", prop_maxViewWithKey)
  , ("prop_updateMin", prop_updateMin)
  , ("prop_updateMax", prop_updateMax)
  , ("prop_updateMinWithKey", prop_updateMinWithKey)
  , ("prop_updateMaxWithKey", prop_updateMaxWithKey)
  , ("prop_map", prop_map)
  , ("prop_map_id", prop_map_id)
  , ("prop_mapWithKey", prop_mapWithKey)
  , ("prop_mapMaybe", prop_mapMaybe)
  , ("prop_mapMaybeWithKey", prop_mapMaybeWithKey)
  , ("prop_filter", prop_filter)
  , ("prop_filterWithKey", prop_filterWithKey)
  , ("prop_keys", prop_keys)
  , ("prop_values", prop_values)
  , ("prop_foldl", prop_foldl)
  , ("prop_foldr", prop_foldr)
  , ("prop_foldlWithKey", prop_foldlWithKey)
  , ("prop_foldrWithKey", prop_foldrWithKey)
  , ("prop_swap", prop_swap)
  , ("prop_swap_self", prop_swap_self)
  , ("prop_store_isolation", prop_store_isolation)
  , ("prop_freeze_snapshot", prop_freeze_snapshot)
  , ("prop_allocation_isolation", prop_allocation_isolation)
  , ("prop_region_isolation", prop_region_isolation)
  , ("prop_fromList_empty", prop_fromList_empty)
  , ("prop_find_absent", prop_find_absent)
  , ("prop_findIndex_absent", prop_findIndex_absent)
  , ("prop_elemAt_outOfRange", prop_elemAt_outOfRange)
  , ("prop_updateAt_outOfRange", prop_updateAt_outOfRange)
  , ("prop_delete_absent", prop_delete_absent)
  , ("prop_minView_empty", prop_minView_empty)
  , ("prop_maxView_empty", prop_maxView_empty)
  , ("prop_mapMaybe_empty", prop_mapMaybe_empty)
  ]
