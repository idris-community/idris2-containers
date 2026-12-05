module LRUCache

import Hedgehog
import Data.Hashable
import Data.LRUCache

prop_eviction : Property
prop_eviction = property1 $ do
  let c = the (LRUCache Nat Nat) (Data.LRUCache.empty 1)
  c'  <- evalMaybe $ Data.LRUCache.insert 0 0 c
  c'' <- evalMaybe $ Data.LRUCache.insert 1 1 c'
  (evicted, c''') <- evalMaybe $ Data.LRUCache.lookup 0 c''
  evicted === Nothing
  (retained, _) <- evalMaybe $ Data.LRUCache.lookup 1 c'''
  retained === Just 1

export
props : Group
props = MkGroup "LRUCache"
  [ ("prop_eviction", prop_eviction)
  ]
