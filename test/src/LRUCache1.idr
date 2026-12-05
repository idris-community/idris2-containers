module LRUCache1

import Hedgehog
import Data.Hashable
import Data.LRUCache1
import Data.Linear.Ref1
import Data.Linear.Token
import Data.So

prop_eviction : Property
prop_eviction = property1 $
  (run1 $ \t =>
    let cache # t := Data.LRUCache1.empty (S Z) t
        result # t := Data.LRUCache1.insert Z Z cache t
      in case result of
           Nothing =>
             False # t
           Just cache' =>
             let result # t :=
                   Data.LRUCache1.insert (S Z) (S Z) cache' t
               in case result of
                    Nothing =>
                      False # t
                    Just cache'' =>
                      let result # t :=
                            Data.LRUCache1.lookup Z cache'' t
                        in case result of
                             Just (Nothing, cache''') =>
                               let result # t :=
                                     Data.LRUCache1.lookup
                                       (S Z) cache''' t
                                 in case result of
                                      Just (Just v, _) =>
                                        (v == S Z) # t
                                      _ =>
                                        False # t
                             _ =>
                               False # t) === True

export
props : Group
props = MkGroup "LRUCache1"
  [ ("prop_eviction", prop_eviction)
  ]
