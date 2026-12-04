module Set

import Data.Fin
import Data.Set as S

export
createSet : Nat -> Maybe (Set Nat)
createSet n =
  S.fromList [0..n]

export
insertSet : Nat -> Maybe (Set Nat)
insertSet n = do
  s <- createSet n
  s <- S.insert 10 s
  s <- S.insert 11 s
  s <- S.insert 12 s
  s <- S.insert 13 s
  s <- S.insert 14 s
  s <- S.insert 15 s
  s <- S.insert 16 s
  s <- S.insert 17 s
  s <- S.insert 18 s
  S.insert 19 s

export
deleteSet : Nat -> Maybe (Set Nat)
deleteSet n = do
  s <- createSet n
  s <- S.delete 9 s
  s <- S.delete 8 s
  s <- S.delete 7 s
  s <- S.delete 6 s
  s <- S.delete 5 s
  s <- S.delete 4 s
  s <- S.delete 3 s
  s <- S.delete 2 s
  s <- S.delete 1 s
  S.delete 0 s

export
memberSet : Nat -> Maybe (List Bool)
memberSet n = do
  s <- createSet n
  pure $ map (\k => S.member k s) [0..9]

export
unionSet : Nat -> Maybe (Set Nat)
unionSet n = do
  s  <- createSet n
  s' <- S.fromList [(n `div` 2)..n]
  S.union s s'

export
differenceSet : Nat -> Maybe (Set Nat)
differenceSet n = do
  s  <- createSet n
  s' <- S.fromList [(n `div` 2)..n]
  S.difference s s'

export
intersectionSet : Nat -> Maybe (Set Nat)
intersectionSet n = do
  s  <- createSet n
  s' <- S.fromList [(n `div` 2)..n]
  S.intersection s s'
