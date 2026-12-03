module Map

import Data.Map as M

import Profile

export
createMap : Nat -> Maybe (Map Nat Nat)
createMap n =
  M.fromList $ map (\x => (x, plus x 1)) [0..n]

export
insertMap : Nat -> Maybe (Map Nat Nat)
insertMap n = do
  m <- createMap n
  m <- M.insert 0 2 m
  m <- M.insert 1 3 m
  m <- M.insert 2 4 m
  m <- M.insert 3 5 m
  m <- M.insert 4 6 m
  m <- M.insert 5 7 m
  m <- M.insert 6 8 m
  m <- M.insert 7 9 m
  m <- M.insert 8 10 m
  M.insert 9 11 m

export
deleteMap : Nat -> Maybe (Map Nat Nat)
deleteMap n = do
  m <- createMap n
  m <- M.delete 9 m
  m <- M.delete 8 m
  m <- M.delete 7 m
  m <- M.delete 6 m
  m <- M.delete 5 m
  m <- M.delete 4 m
  m <- M.delete 3 m
  m <- M.delete 2 m
  m <- M.delete 1 m
  M.delete 0 m

export
updateMap : Nat -> Maybe (Map Nat Nat)
updateMap n = do
  m <- createMap n
  m <- M.update f 0 m
  m <- M.update f 1 m
  m <- M.update f 2 m
  m <- M.update f 3 m
  m <- M.update f 4 m
  m <- M.update f 5 m
  m <- M.update f 6 m
  m <- M.update f 7 m
  m <- M.update f 8 m
  M.update f 9 m
  where
    f : Nat -> Maybe Nat
    f x =
      case x `mod` 2 == 0 of
        True  => Nothing
        False => Just (x * x)

export
lookupMap : Nat -> Maybe (List (Maybe Nat))
lookupMap n = do
  m <- createMap n
  pure $ map (\k => M.lookup k m) [0..9]

export
keysMap : Nat -> Maybe (List Nat)
keysMap n =
  M.keys <$> createMap n

export
valuesMap : Nat -> Maybe (List Nat)
valuesMap n =
  M.values <$> createMap n
