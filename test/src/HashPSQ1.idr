module HashPSQ1

import Hedgehog
import Data.List
import Data.HashPSQ
import Data.Hashable
import Data.HashPSQ1
import Data.Linear.Ref1
import Data.Linear.Token

%hide Prelude.toList
%hide Prelude.Stream.(::)
%hide Prelude.Ops.infixl.(|>)
%hide Prelude.Ops.infixr.(<|)

%default total

private
withQueue : List (Nat, Nat, Nat) -> HashPSQStore1 s region Nat Nat Nat
         -> (HashPSQ1 s region Nat Nat Nat -> F1 s (Maybe a))
         -> F1 s (Maybe a)
withQueue xs store f t =
  let result # t := Data.HashPSQ1.fromList xs store t
   in case result of
        Nothing => Nothing # t
        Just q => f q t

private
runQueue : List (Nat, Nat, Nat)
        -> (forall s . forall region .
              HashPSQ1 s region Nat Nat Nat -> F1 s (Maybe a))
        -> Maybe a
runQueue xs f = run1 $ \t =>
  Data.HashPSQ1.withStore (\store => withQueue xs store f) t

private
contents : HashPSQ1 s region Nat Nat Nat -> F1 s (Maybe (List (Nat, Nat, Nat)))
contents q t =
  let result # t := Data.HashPSQ1.toList q t
   in (sort <$> result) # t

private
initial : List (Nat, Nat, Nat)
initial = [(1, 2, 10), (2, 1, 20), (3, 3, 30)]

prop_fromList : Property
prop_fromList = property1 $
  runQueue [(1, 4, 5), (1, 2, 9)] contents === Just [(1, 2, 9)]

prop_empty : Property
prop_empty = property1 $ runQueue [] (\q => \t =>
    let n # t := Data.HashPSQ1.size q t
        e # t := Data.HashPSQ1.null q t
        m # t := Data.HashPSQ1.minView q t
     in Just (n, e, m) # t)
    === Just (Just 0, Just True, Just Nothing)

prop_lookup : Property
prop_lookup = property1 $ runQueue initial (\q => \t =>
    let present # t := Data.HashPSQ1.lookup 2 q t
        absent # t := Data.HashPSQ1.lookup 9 q t
     in Just (present, absent) # t)
    === Just (Just (Just (1, 20)), Just Nothing)

prop_insertView : Property
prop_insertView = property1 $ runQueue initial (\q => \t =>
    let old # t := Data.HashPSQ1.insertView 2 4 99 q t
        new # t := Data.HashPSQ1.insertView 4 0 40 q t
        xs # t := contents q t
     in Just (old, new, xs) # t)
    === Just (Just (Just (1, 20)), Just Nothing,
              Just [(1, 2, 10), (2, 4, 99), (3, 3, 30), (4, 0, 40)])

prop_deleteView : Property
prop_deleteView = property1 $ runQueue initial (\q => \t =>
    let old # t := Data.HashPSQ1.deleteView 2 q t
        missing # t := Data.HashPSQ1.deleteView 2 q t
        xs # t := contents q t
     in Just (old, missing, xs) # t)
    === Just (Just (Just (1, 20)), Just Nothing,
              Just [(1, 2, 10), (3, 3, 30)])

prop_minView : Property
prop_minView = property1 $ runQueue initial (\q => \t =>
    let item # t := Data.HashPSQ1.minView q t
        next # t := Data.HashPSQ1.findMin q t
        xs # t := contents q t
     in Just (item, next, xs) # t)
    === Just (Just (Just (2, 1, 20)), Just (Just (1, 2, 10)),
              Just [(1, 2, 10), (3, 3, 30)])

covering
prop_atMostView : Property
prop_atMostView = property1 $ runQueue initial (\q => \t =>
    let items # t := Data.HashPSQ1.atMostView 2 q t
        xs # t := contents q t
     in Just (sort <$> items, xs) # t)
    === Just (Just [(1, 2, 10), (2, 1, 20)], Just [(3, 3, 30)])

prop_alter : Property
prop_alter = property1 $ runQueue initial (\q => \t =>
    let old # t := Data.HashPSQ1.alter (\x => (x, Just (0, 99))) 2 q t
        deleted # t := Data.HashPSQ1.alter (\x => (x, Nothing)) 1 q t
        xs # t := contents q t
     in Just (old, deleted, xs) # t)
    === Just (Just (Just (1, 20)), Just (Just (2, 10)),
              Just [(2, 0, 99), (3, 3, 30)])

prop_alterMin : Property
prop_alterMin = property1 $ runQueue initial (\q => \t =>
    let old # t := Data.HashPSQ1.alterMin (\x => (x, Just (9, 0, 90))) q t
        xs # t := contents q t
     in Just (old, xs) # t)
    === Just (Just (Just (2, 1, 20)),
              Just [(1, 2, 10), (3, 3, 30), (9, 0, 90)])

prop_noops : Property
prop_noops = property1 $ runQueue [] (\q => \t =>
    let d # t := Data.HashPSQ1.delete 9 q t
        m # t := Data.HashPSQ1.deleteMin q t
        xs # t := contents q t
     in Just (d, m, xs) # t)
    === Just (True, True, Just [])

prop_snapshot : Property
prop_snapshot = property1 $ runQueue initial (\q => \t =>
    let old # t := Data.HashPSQ1.freeze q t
        ok # t := Data.HashPSQ1.insert 4 0 40 q t
        xs # t := contents q t
     in Just ((sort . Data.HashPSQ.toList) <$> old, ok, xs) # t)
    === Just (Just initial, True, Just (initial ++ [(4, 0, 40)]))

prop_transfer : Property
prop_transfer = property1 $ (run1 $ \t => Data.HashPSQ1.withStore (\store =>
    withQueue initial store (\src =>
      withQueue [(2, 9, 99)] store (\dest => \t =>
        let moved # t := Data.HashPSQ1.transfer 2 src dest t
            missing # t := Data.HashPSQ1.transfer 9 src dest t
            alias # t := Data.HashPSQ1.transfer 1 src src t
            xs # t := contents src t
            ys # t := contents dest t
         in Just (moved, missing, alias, xs, ys) # t))) t)
    === Just (Just True, Just False, Nothing,
              Just [(1, 2, 10), (3, 3, 30)], Just [(2, 1, 20)])

prop_failed_update : Property
prop_failed_update = property1 $ runQueue initial (\q => \t =>
    let failed # t := Data.HashPSQ1.Internal.updateQueue
                        (\_ => the (Maybe (HashPSQ Nat Nat Nat, ())) Nothing)
                        q t
        xs # t := contents q t
     in Just (failed, xs) # t)
    === Just (Nothing, Just initial)

prop_failed_pair_update : Property
prop_failed_pair_update = property1 $
  (run1 $ \t => Data.HashPSQ1.withStore (\store =>
    withQueue initial store (\src =>
      withQueue [(9, 0, 90)] store (\dest => \t =>
        let failed # t := Data.HashPSQ1.Internal.updateQueues
              (\_, _ => the (Maybe (HashPSQ Nat Nat Nat,
                                    HashPSQ Nat Nat Nat, ())) Nothing)
              src dest t
            xs # t := contents src t
            ys # t := contents dest t
         in Just (failed, xs, ys) # t))) t)
    === Just (Nothing, Just initial, Just [(9, 0, 90)])

prop_mapping : Property
prop_mapping = property1 $ (run1 $ \t => Data.HashPSQ1.withStore (\store =>
    withQueue initial store (\q => \t =>
      let result # t := Data.HashPSQ1.map store (+ 1) q t
       in case result of
            Nothing => Nothing # t
            Just mapped =>
              let xs # t := contents q t
                  ys # t := contents mapped t
               in Just (xs, ys) # t)) t)
    === Just (Just initial, Just [(1, 2, 11), (2, 1, 21), (3, 3, 31)])

prop_mapInPlace : Property
prop_mapInPlace = property1 $ runQueue initial (\q => \t =>
    let ok # t := Data.HashPSQ1.mapInPlace (+ 1) q t
        xs # t := contents q t
     in Just (ok, xs) # t)
    === Just (True, Just [(1, 2, 11), (2, 1, 21), (3, 3, 31)])

prop_swap : Property
prop_swap = property1 $ (run1 $ \t => Data.HashPSQ1.withStore (\store =>
    withQueue initial store (\x =>
      withQueue [(9, 0, 90)] store (\y => \t =>
        let ok # t := Data.HashPSQ1.swap x y t
            xs # t := contents x t
            ys # t := contents y t
         in Just (ok, xs, ys) # t))) t)
    === Just (Just (), Just [(9, 0, 90)], Just initial)

covering
prop_atMost_partition : Property
prop_atMost_partition = property $ do
  ps <- forAll (list (linear 0 60) anyBits8)
  threshold <- forAll anyBits8
  let xs : List (Nat, Nat, Nat)
      xs = Prelude.map (\(k, p) => (k, cast p, k))
             (zip [0..length ps] ps)
      limit : Nat
      limit = cast threshold
      removed = filter (\(_, p, _) => p <= limit) xs
      kept = filter (\(_, p, _) => p > limit) xs
  runQueue xs (\q => \t =>
    let items # t := Data.HashPSQ1.atMostView limit q t
        rest # t := contents q t
     in Just (sort <$> items, rest) # t)
    === Just (Just removed, Just kept)

prop_insert_delete : Property
prop_insert_delete = property $ do
  ps <- forAll (list (linear 0 60) anyBits8)
  k <- forAll anyBits8
  let xs : List (Nat, Nat, Nat)
      xs = Prelude.map (\(i, p) => (i, cast p, i))
             (zip [0..length ps] ps)
      key : Nat
      key = cast k
      expected = filter (\(i, _, _) => i /= key) xs
  runQueue xs (\q => \t =>
    let inserted # t := Data.HashPSQ1.insert key 0 999 q t
        deleted # t := Data.HashPSQ1.delete key q t
        rest # t := contents q t
     in Just (inserted, deleted, rest) # t)
    === Just (True, True, Just expected)

prop_queries : Property
prop_queries = property1 $
  runQueue initial (\q => \t =>
    let present # t := Data.HashPSQ1.member 2 q t
        missing # t := Data.HashPSQ1.notMember 9 q t
        n # t := Data.HashPSQ1.size q t
        ks # t := Data.HashPSQ1.keys q t
     in Just (present, missing, n, sort <$> ks) # t)
    === Just (Just True, Just True, Just 3, Just [1, 2, 3])

prop_clear : Property
prop_clear = property1 $
  runQueue initial (\q => \t =>
    let ok # t := Data.HashPSQ1.clear q t
        xs # t := contents q t
     in Just (ok, xs) # t)
    === Just (True, Just [])

prop_fold : Property
prop_fold = property1 $
  runQueue initial (Data.HashPSQ1.fold (\_, _, v, acc => v + acc) 0)
    === Just 60

prop_region_isolation : Property
prop_region_isolation = property1 $
  (run1 $ \t =>
    let x # t := Data.HashPSQ1.withStore
          (\store => withQueue initial store (\q => \t =>
            let ok # t := Data.HashPSQ1.insert 9 0 90 q t
                xs # t := contents q t
             in Just (ok, xs) # t)) t
        y # t := Data.HashPSQ1.withStore
          (\store => withQueue initial store contents) t
     in (x, y) # t)
    === (Just (True, Just (initial ++ [(9, 0, 90)])), Just initial)

private
data CollisionKey = MkCollisionKey Nat

Eq CollisionKey where
  MkCollisionKey a == MkCollisionKey b = a == b

Ord CollisionKey where
  compare (MkCollisionKey a) (MkCollisionKey b) = compare a b

Hashable CollisionKey where
  hashWithSalt _ _ = 0

prop_collision : Property
prop_collision = property1 $
  (run1 $ \t => Data.HashPSQ1.withStore (\store => \t =>
    let q # t := Data.HashPSQ1.singleton
                   (MkCollisionKey 1) (the Nat 5) (the Nat 10) store t
        inserted # t := Data.HashPSQ1.insert (MkCollisionKey 2) 2 20 q t
        n # t := Data.HashPSQ1.size q t
        first # t := Data.HashPSQ1.lookup (MkCollisionKey 1) q t
        second # t := Data.HashPSQ1.deleteView (MkCollisionKey 2) q t
        remaining # t := Data.HashPSQ1.size q t
        kept # t := Data.HashPSQ1.lookup (MkCollisionKey 1) q t
     in (inserted, n, first, second, remaining, kept) # t) t)
    === (True, Just 2, Just (Just (5, 10)), Just (Just (2, 20)),
         Just 1, Just (Just (5, 10)))

export covering
props : Group
props = MkGroup "HashPSQ1"
  [ ("prop_fromList", prop_fromList)
  , ("prop_empty", prop_empty)
  , ("prop_lookup", prop_lookup)
  , ("prop_insertView", prop_insertView)
  , ("prop_deleteView", prop_deleteView)
  , ("prop_minView", prop_minView)
  , ("prop_atMostView", prop_atMostView)
  , ("prop_alter", prop_alter)
  , ("prop_alterMin", prop_alterMin)
  , ("prop_noops", prop_noops)
  , ("prop_snapshot", prop_snapshot)
  , ("prop_transfer", prop_transfer)
  , ("prop_failed_update", prop_failed_update)
  , ("prop_failed_pair_update", prop_failed_pair_update)
  , ("prop_mapping", prop_mapping)
  , ("prop_mapInPlace", prop_mapInPlace)
  , ("prop_swap", prop_swap)
  , ("prop_atMost_partition", prop_atMost_partition)
  , ("prop_insert_delete", prop_insert_delete)
  , ("prop_queries", prop_queries)
  , ("prop_clear", prop_clear)
  , ("prop_fold", prop_fold)
  , ("prop_region_isolation", prop_region_isolation)
  , ("prop_collision", prop_collision)
  ]
