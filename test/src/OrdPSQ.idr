module OrdPSQ

import Hedgehog
import Data.List
import Data.OrdPSQ

%hide Prelude.Interfaces.toList
%hide Prelude.Ops.infixl.(|>)
%hide Prelude.Ops.infixr.(<|)
%hide Prelude.Stream.(::)

mkQueue :  List (Nat, Nat, Nat)
        -> Maybe (OrdPSQ Nat Nat Nat)
mkQueue =
  Data.OrdPSQ.fromList

ordpsqOf :  Ord a
         => Gen a
         -> Gen (Maybe (OrdPSQ a a a))
ordpsqOf g = do
  k <- list (linear 0 20) g
  p <- list (linear 0 20) g
  v <- list (linear 0 20) g
  pure $ Data.OrdPSQ.fromList $ zip3 k p v

ordpsqOf' :  Ord a
          => Gen a
          -> Gen (Maybe (OrdPSQ a a a))
ordpsqOf' g = do
  k <- list (linear 1 20) g
  p <- list (linear 1 20) g
  v <- list (linear 1 20) g
  pure $ Data.OrdPSQ.fromList $ zip3 k p v

ordpsqBits : Gen (Maybe (OrdPSQ Bits8 Bits8 Bits8))
ordpsqBits =
  ordpsqOf anyBits8

ordpsqBits' : Gen (Maybe (OrdPSQ Bits8 Bits8 Bits8))
ordpsqBits' =
  ordpsqOf' anyBits8

prop_eq_refl : Property
prop_eq_refl = property $ do
  vs <- forAll ordpsqBits >>= evalMaybe
  vs === vs

prop_map_id : Property
prop_map_id = property $ do
  vs <- forAll ordpsqBits >>= evalMaybe
  vs === map id vs

prop_null : Property
prop_null = property $ do
  vs <- forAll ordpsqBits >>= evalMaybe
  Data.OrdPSQ.null vs === null (Data.OrdPSQ.toList vs)

prop_size : Property
prop_size = property $ do
  vs <- forAll ordpsqBits >>= evalMaybe
  size vs === length (Data.OrdPSQ.toList vs)

prop_member : Property
prop_member = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.OrdPSQ.member 5 q === True

prop_notMember : Property
prop_notMember = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.OrdPSQ.notMember 5 q === False

prop_singleton : Property
prop_singleton = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1)]
  Data.OrdPSQ.singleton 3 0 1 === q

prop_insert : Property
prop_insert = property1 $ do
  q        <- evalMaybe $ mkQueue [(3, 0, 1), (5, 0, 2)]
  actual   <- evalMaybe $ Data.OrdPSQ.insert 5 1 2 q
  expected <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  actual === expected

prop_delete : Property
prop_delete = property1 $ do
  q      <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  actual <- evalMaybe $ Data.OrdPSQ.delete 5 q
  actual === Data.OrdPSQ.singleton 3 0 1

prop_alterF : Property
prop_alterF = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  actual <- evalMaybe $
    Data.OrdPSQ.alter (\_ => (the Nat 6, Nothing)) 5 q
  expected <- evalMaybe $ mkQueue [(3, 0, 1)]
  actual === (6, expected)

prop_alterG : Property
prop_alterG = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  actual <- evalMaybe $
    Data.OrdPSQ.alter (\_ => (the Nat 6, Just (1, 4))) 5 q
  expected <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 4)]
  actual === (6, expected)

prop_alterMin : Property
prop_alterMin = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  actual <- evalMaybe $
    Data.OrdPSQ.alterMin (\_ => (the Nat 6, Just (3, 0, 4))) q
  expected <- evalMaybe $ mkQueue [(3, 0, 4), (5, 1, 2)]
  actual === (6, expected)

prop_findMin : Property
prop_findMin = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.OrdPSQ.findMin q === Just (3, 0, 1)

prop_deleteView : Property
prop_deleteView = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.OrdPSQ.deleteView 5 q ===
    Just (1, 2, Data.OrdPSQ.singleton 3 0 1)

prop_insertView : Property
prop_insertView = property1 $ do
  q        <- evalMaybe $ mkQueue [(3, 0, 1), (5, 0, 2)]
  expected <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.OrdPSQ.insertView 5 1 2 q ===
    Just (Just (0, 2), expected)

prop_minView : Property
prop_minView = property1 $ do
  q        <- evalMaybe $ mkQueue [(3, 0, 1), (5, 0, 2)]
  expected <- evalMaybe $ mkQueue [(5, 0, 2)]
  Data.OrdPSQ.minView q === Just (3, 0, 1, expected)

prop_deleteMin : Property
prop_deleteMin = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.OrdPSQ.deleteMin q ===
    Just (Data.OrdPSQ.singleton 5 1 2)

prop_fromList_empty : Property
prop_fromList_empty = property1 $
  mkQueue [] === Just Data.OrdPSQ.empty

prop_delete_empty : Property
prop_delete_empty = property1 $ do
  q <- evalMaybe $ mkQueue []
  Data.OrdPSQ.delete 5 q === Just q

prop_deleteMin_empty : Property
prop_deleteMin_empty = property1 $ do
  q <- evalMaybe $ mkQueue []
  Data.OrdPSQ.deleteMin q === Just q

prop_delete_absent : Property
prop_delete_absent = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.OrdPSQ.delete 7 q === Just q

prop_insertView_absent : Property
prop_insertView_absent = property1 $ do
  q        <- evalMaybe $ mkQueue [(3, 0, 1)]
  expected <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.OrdPSQ.insertView 5 1 2 q ===
    Just (Nothing, expected)

prop_minView_empty : Property
prop_minView_empty = property1 $ do
  q <- evalMaybe $ mkQueue []
  Data.OrdPSQ.minView q === Nothing

prop_findMin_empty : Property
prop_findMin_empty = property1 $ do
  q <- evalMaybe $ mkQueue []
  Data.OrdPSQ.findMin q === Nothing

prop_deleteView_absent : Property
prop_deleteView_absent = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.OrdPSQ.deleteView 7 q === Nothing

prop_insert_lookup : Property
prop_insert_lookup = property $ do
  q <- forAll ordpsqBits >>= evalMaybe
  k <- forAll anyBits8
  p <- forAll anyBits8
  v <- forAll anyBits8
  q' <- evalMaybe $ Data.OrdPSQ.insert k p v q
  Data.OrdPSQ.lookup k q' === Just (p, v)

prop_delete_member : Property
prop_delete_member = property $ do
  q <- forAll ordpsqBits >>= evalMaybe
  k <- forAll anyBits8
  q' <- evalMaybe $ Data.OrdPSQ.delete k q
  Data.OrdPSQ.member k q' === False

prop_insert_delete : Property
prop_insert_delete = property $ do
  q <- forAll ordpsqBits >>= evalMaybe
  k <- forAll anyBits8
  p <- forAll anyBits8
  v <- forAll anyBits8
  expected <- evalMaybe $ Data.OrdPSQ.delete k q
  inserted <- evalMaybe $ Data.OrdPSQ.insert k p v q
  actual   <- evalMaybe $ Data.OrdPSQ.delete k inserted
  actual === expected

export
props : Group
props = MkGroup "OrdPSQ"
  [ ("prop_eq_refl", prop_eq_refl)
  , ("prop_map_id", prop_map_id)
  , ("prop_null", prop_null)
  , ("prop_size", prop_size)
  , ("prop_member", prop_member)
  , ("prop_notMember", prop_notMember)
  , ("prop_singleton", prop_singleton)
  , ("prop_insert", prop_insert)
  , ("prop_delete", prop_delete)
  , ("prop_alterF", prop_alterF)
  , ("prop_alterG", prop_alterG)
  , ("prop_alterMin", prop_alterMin)
  , ("prop_findMin", prop_findMin)
  , ("prop_deleteView", prop_deleteView)
  , ("prop_insertView", prop_insertView)
  , ("prop_minView", prop_minView)
  , ("prop_deleteMin", prop_deleteMin)
  , ("prop_fromList_empty", prop_fromList_empty)
  , ("prop_delete_empty", prop_delete_empty)
  , ("prop_deleteMin_empty", prop_deleteMin_empty)
  , ("prop_delete_absent", prop_delete_absent)
  , ("prop_insertView_absent", prop_insertView_absent)
  , ("prop_minView_empty", prop_minView_empty)
  , ("prop_findMin_empty", prop_findMin_empty)
  , ("prop_deleteView_absent", prop_deleteView_absent)
  , ("prop_insert_lookup", prop_insert_lookup)
  , ("prop_delete_member", prop_delete_member)
  , ("prop_insert_delete", prop_insert_delete)
  ]
