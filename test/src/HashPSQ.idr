module HashPSQ

import Hedgehog
import Data.List
import Data.Hashable
import Data.HashPSQ

%hide Prelude.Interfaces.toList
%hide Prelude.Ops.infixl.(|>)
%hide Prelude.Ops.infixr.(<|)
%hide Prelude.Stream.(::)
%hide Data.NatPSQ.member
%hide Data.OrdPSQ.member
%hide Data.NatPSQ.notMember
%hide Data.OrdPSQ.notMember
%hide Data.NatPSQ.insert
%hide Data.OrdPSQ.insert
%hide Data.NatPSQ.delete
%hide Data.OrdPSQ.delete
%hide Data.NatPSQ.alter
%hide Data.OrdPSQ.alter
%hide Data.NatPSQ.alterMin
%hide Data.OrdPSQ.alterMin
%hide Data.NatPSQ.findMin
%hide Data.OrdPSQ.findMin
%hide Data.NatPSQ.minView
%hide Data.OrdPSQ.minView

mkQueue :  List (Nat, Nat, Nat)
        -> Maybe (HashPSQ Nat Nat Nat)
mkQueue =
  Data.HashPSQ.fromList

hashpsqOf :  Hashable a
          => Ord a
          => Gen a
          -> Gen (Maybe (HashPSQ a a a))
hashpsqOf g = do
  k <- list (linear 0 20) g
  p <- list (linear 0 20) g
  v <- list (linear 0 20) g
  pure $ Data.HashPSQ.fromList $ zip3 k p v

hashpsqOf' :  Hashable a
           => Ord a
           => Gen a
           -> Gen (Maybe (HashPSQ a a a))
hashpsqOf' g = do
  k <- list (linear 1 20) g
  p <- list (linear 1 20) g
  v <- list (linear 1 20) g
  pure $ Data.HashPSQ.fromList $ zip3 k p v

hashpsqBits : Gen (Maybe (HashPSQ Bits8 Bits8 Bits8))
hashpsqBits =
  hashpsqOf anyBits8

hashpsqBits' : Gen (Maybe (HashPSQ Bits8 Bits8 Bits8))
hashpsqBits' =
  hashpsqOf' anyBits8

prop_eq_refl : Property
prop_eq_refl = property $ do
  vs <- forAll hashpsqBits >>= evalMaybe
  vs === vs

prop_map_id : Property
prop_map_id = property $ do
  vs <- forAll hashpsqBits >>= evalMaybe
  vs === map id vs

prop_null : Property
prop_null = property $ do
  vs <- forAll hashpsqBits >>= evalMaybe
  null vs === null (Data.HashPSQ.toList vs)

prop_size : Property
prop_size = property $ do
  vs <- forAll hashpsqBits >>= evalMaybe
  size vs === length (toList vs)

prop_member : Property
prop_member = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.HashPSQ.member 5 q === True

prop_notMember : Property
prop_notMember = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.HashPSQ.notMember 5 q === False

prop_singleton : Property
prop_singleton = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1)]
  Data.HashPSQ.singleton 3 0 1 === q

prop_insert : Property
prop_insert = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 0, 2)]
  actual <- evalMaybe $ Data.HashPSQ.insert 5 1 2 q
  expected <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  actual === expected

prop_delete : Property
prop_delete = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  actual <- evalMaybe $ Data.HashPSQ.delete 5 q
  actual === Data.HashPSQ.singleton 3 0 1

prop_alterF : Property
prop_alterF = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  actual <- evalMaybe $
    Data.HashPSQ.alter (\_ => (the Nat 6, Nothing)) 5 q
  expected <- evalMaybe $ mkQueue [(3, 0, 1)]
  actual === (6, expected)

prop_alterG : Property
prop_alterG = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  actual <- evalMaybe $
    Data.HashPSQ.alter (\_ => (the Nat 6, Just (1, 4))) 5 q
  expected <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 4)]
  actual === (6, expected)

prop_alterMin : Property
prop_alterMin = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  actual <- evalMaybe $
    Data.HashPSQ.alterMin (\_ => (the Nat 6, Just (3, 0, 4))) q
  expected <- evalMaybe $ mkQueue [(3, 0, 4), (5, 1, 2)]
  actual === (6, expected)

prop_findMin : Property
prop_findMin = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.HashPSQ.findMin q === Just (3, 0, 1)

prop_deleteView : Property
prop_deleteView = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.HashPSQ.deleteView 5 q ===
    Just (1, 2, Data.HashPSQ.singleton 3 0 1)

prop_insertView : Property
prop_insertView = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 0, 2)]
  expected <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.HashPSQ.insertView 5 1 2 q ===
    Just (Just (0, 2), expected)

prop_minView : Property
prop_minView = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  expected <- evalMaybe $ mkQueue [(5, 1, 2)]
  Data.HashPSQ.minView q === Just (3, 0, 1, expected)

prop_deleteMin : Property
prop_deleteMin = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.HashPSQ.deleteMin q ===
    Just (Data.HashPSQ.singleton 5 1 2)

prop_fromList_empty : Property
prop_fromList_empty = property1 $
  mkQueue [] === Just Data.HashPSQ.empty

prop_delete_empty : Property
prop_delete_empty = property1 $ do
  q <- evalMaybe $ mkQueue []
  Data.HashPSQ.delete 5 q === Just q

prop_deleteMin_empty : Property
prop_deleteMin_empty = property1 $ do
  q <- evalMaybe $ mkQueue []
  Data.HashPSQ.deleteMin q === Just q

prop_delete_absent : Property
prop_delete_absent = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.HashPSQ.delete 7 q === Just q

prop_insertView_absent : Property
prop_insertView_absent = property1 $ do
  q <- evalMaybe $ mkQueue [(3, 0, 1)]
  expected <- evalMaybe $ mkQueue [(3, 0, 1), (5, 1, 2)]
  Data.HashPSQ.insertView 5 1 2 q ===
    Just (Nothing, expected)

prop_minView_empty : Property
prop_minView_empty = property1 $ do
  q <- evalMaybe $ mkQueue []
  Data.HashPSQ.minView q === Nothing

export
props : Group
props = MkGroup "HashPSQ"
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
  ]
