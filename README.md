# Assorted concrete container types

Reusable Idris2 containers for persistent, dependently typed, and mutable
programming. The library provides queues, finger-tree sequences, ordered maps
and sets, priority search queues, bounded caches, and specialized vectors.

## Installation

Install the `containers` package through
[pack-db](https://github.com/stefan-hoeck/idris2-pack-db):

```sh
pack install containers
```

## Features

- Persistent FIFO queues and bounded queues with oldest-element replacement.
- Linear bounded queues with capacity-aware CAS updates.
- Finger-tree sequences with efficient access at both ends and indexed access.
- Sized sequences with compile-time length and index guarantees.
- Finite rose trees with path indexing, traversal, and text rendering.
- Ordered maps and sets with balanced search trees.
- Explicit failure propagation through `Maybe` instead of `idris_crash`.
- Set mapping that preserves ordering and uniqueness.
- Extensional equality and ordering for `Set` and `OrdPSQ`.
- Linear maps and sets with atomic shared-store operations and snapshots.
- Hash-based, natural-keyed, and ordered-key priority search queues.
- Linear PSQs with atomic shared-store updates, views, and snapshots.
- Immutable and linear LRU caches with explicit eviction results.
- Finite-capacity vectors and length-indexed snoc vectors.

## Design considerations

### Persistent vs. mutable interfaces

Persistent containers produce new values without invalidating older versions.
The `*1` interfaces use the linear state token supplied by `idris2-ref1`.
Mutable maps, sets, and PSQs share a store so that operations involving
two handles can commit their changes together using a single CAS update.

### Explicit failure handling

Operations that previously depended on partial internal functions now expose
failure in their result types. Construction, balancing, splitting, and indexed
modifications can return `Nothing` rather than aborting execution.

A successful no-op is distinct from a failure. For example, deleting a missing
key from a persistent map returns `Just` the unchanged map. Queries that already
return `Maybe` may use that same result to report absence or internal failure.
Where the API supplies nested `Maybe` values, the outer layer reports operation
success and the inner layer represents an optional binding or result.

Linear operations preserve the state token on both success and failure. Checked
CAS updates leave the previous state unchanged when their computation fails.
Ordinary map and set mutations report success through `Bool`, operations that
also need to distinguish a missing element can return `Maybe Bool`.

### Runtime and type-level bounds

`FVect` encodes capacity and length, whereas an unsized bounded queue has a
runtime limit. `Seq.Sized` encodes exact length and checks index bounds through
proofs or `Fin`. Its checked operations still return `Maybe` when internal
finger-tree operations can fail. Bounds evidence is not a proof of every
internal representation invariant.

### Costs and tradeoffs

Persistent versions can share structure but may increase allocation. Linear
interfaces permit mutation of shared reference state, operations on different
handles in the same store may contend on that reference. Cross-store operations
are not transactions. Algorithmic complexity is not a measured performance
result, profile representative inputs (including the cost of checked operations).

## Model

```mermaid
flowchart TD
    A["idris2-containers"] --> B["Queues"]
    A --> C["Sequences and vectors"]
    A --> D["Maps, sets, and PSQs"]
    A --> E["LRU caches"]
    A --> F["Rose trees"]
    B --> B1["Queue / BoundedQueue"]
    B --> B2["BoundedQueue1 + Ref1"]
    C --> C1["Seq.Unsized / Seq.Sized"]
    C --> C3["Seq1.Unsized"]
    C --> C2["FVect / SnocVect"]
    D --> D1["Map / Set"]
    D --> D3["Map1 / Set1 + shared Ref1 store"]
    D --> D2["HashPSQ / NatPSQ / OrdPSQ"]
    D --> D4["HashPSQ1 / NatPSQ1 / OrdPSQ1"]
    D4 --> D5["Shared Ref1 store"]
    E --> E1["LRUCache"]
    E --> E2["LRUCache1 + Ref1"]
    D2 --> E1
    D2 --> E2
    F --> F1["Tree / Forest"]
```

## Container families

| Family | Public module |
| --- | --- |
| FIFO queue | `Data.Queue` |
| Bounded queue | `Data.BoundedQueue.Unsized` |
| Linear queue | `Data.BoundedQueue1.Unsized` |
| Unsized sequence | `Data.Seq.Unsized` |
| Sized sequence | `Data.Seq.Sized` |
| Linear sequence | `Data.Seq1.Unsized` |
| Ordered map | `Data.Map` |
| Ordered set | `Data.Set` |
| Finite rose tree | `Data.Tree` |
| Linear map | `Data.Map1` |
| Linear set | `Data.Set1` |
| Hash-based PSQ | `Data.HashPSQ` |
| Natural-keyed PSQ | `Data.NatPSQ` |
| Ordered-key PSQ | `Data.OrdPSQ` |
| Linear hash-based PSQ | `Data.HashPSQ1` |
| Linear natural-keyed PSQ | `Data.NatPSQ1` |
| Linear ordered-key PSQ | `Data.OrdPSQ1` |
| LRU cache | `Data.LRUCache` |
| Linear LRU cache | `Data.LRUCache1` |
| Finite vector | `Data.FVect` |
| Capacity evidence | `Data.FVect.Capacity` |
| Snoc vector | `Data.SnocVect` |

The `*.Internal` modules contain implementation details and supporting
algorithms. Prefer the corresponding public modules for application code.

## Immutable FIFO queue

`Data.Queue` uses a front list and a rear snoc-list. Enqueue extends the rear,
dequeue removes from the front, replenishing it from the rear when necessary.

```mermaid
flowchart LR
    A["Enqueue"] --> B["Front / Back"]
    B --> C{"Front empty?"}
    C -->|No| D["Remove head"]
    C -->|Yes| E["Transfer rear"]
    E --> D
    D --> F["Item and remainder"]
```

Moving items between the lists gives amortized O(1) enqueue and dequeue.

### Example

```idris
import Data.Queue

queueExample : Maybe (Int, Queue Int)
queueExample =
  let q0 = Data.Queue.empty
      q1 = Data.Queue.enqueue q0 10
      q2 = Data.Queue.enqueue q1 20
   in Data.Queue.dequeue q2
```

Retain the queue returned by `peekOldest` to benefit from any rearrangement
performed during that operation.

### API overview

| Operation | Result | Complexity |
| --- | --- | --- |
| `empty` | `Queue a` | O(1) |
| `fromList` | `Queue a` | O(1) |
| `enqueue` | `Queue a` | O(1) |
| `prepend` | `Queue a` | O(1) |
| `dequeue` | `Maybe (a, Queue a)` | Amortized O(1) |
| `peekOldest` | `Maybe (a, Queue a)` | Amortized O(1) |
| `length` | `Nat` | O(n) |

## Bounded queues

The immutable bounded queue replaces the oldest element when full. Its linear
counterpart instead refuses admission and reports `False` for a full queue.

| Operation | Immutable | Linear (`*1`) |
| --- | --- | --- |
| `enqueue` at capacity | Replaces oldest | Returns `False` |
| `prepend` at capacity | Replaces oldest | Returns `False` |
| `dequeue` | Item and remainder in `Maybe` | `F1 s (Maybe a)` |

`Data.BoundedQueue1.Unsized` updates a `Ref1` through `casupdate1`.

```mermaid
flowchart TD
    A["Enqueue"] --> B{"At capacity?"}
    B -->|No| C["Append"]
    B -->|Yes, immutable| D["Discard oldest"]
    D --> C
    B -->|Yes, linear| E["Retain state, return False"]
```

Capacity is a runtime natural number. In particular, a zero-capacity queue
cannot retain an element.

## Finger-tree sequences

`Data.Seq.Unsized` and `Data.Seq.Sized` support efficient end operations,
concatenation, indexed access, and splitting using finger trees.

```mermaid
flowchart TD
    A["Finger tree"] --> B["Left digit"]
    A --> C["Middle tree"]
    A --> D["Right digit"]
    B --> E["cons / viewl"]
    D --> F["snoc / viewr"]
    C --> G["index / split / update"]
```

### Unsized vs. sized sequences

| Property | `Seq.Unsized` | `Seq.Sized` |
| --- | --- | --- |
| Type | `Seq a` | `Seq n a` |
| Empty | `Seq a` | `Seq 0 a` |
| Add element | `Seq a` | `Seq (S n) a` |
| Left view | `Maybe (a, Seq a)` | `Maybe (a, Seq n a)` |
| Index result | `Maybe a` | `Maybe a` |
| Index bounds | Runtime | Proof or `Fin n` |
| Split | `Maybe` pair | `Maybe` pair with indexed lengths |
| Adjustment/update | `Maybe (Seq a)` | `Maybe (Seq n a)` |
| Vector conversion | — | `Maybe (Vect n a)` |

The sized view in the table takes a sequence of length `S n`. Its returned
remainder has length `n` on success. The sized `index` and `index'` operations
retain their static bounds checks.

```idris
import Data.Seq.Unsized

sequenceExample : Maybe Int
sequenceExample = do
  let xs = Data.Seq.Unsized.fromList [10, 20, 30]
  ys <- Data.Seq.Unsized.update 1 40 xs
  Data.Seq.Unsized.index 1 ys
```

The example returns `Just 40`. Unsized indexing outside the sequence returns
`Nothing`, an out-of-range immutable adjustment is a successful no-op.
Unsized splitting beyond the length yields the original sequence and an empty
remainder on success. `take` and `drop` propagate splitting failures.

### Key operations

| Operation | Complexity | Sized behavior |
| --- | --- | --- |
| `cons`, `snoc` | Amortized O(1) | Length increases |
| `viewl`, `viewr` | Amortized O(1) | Nonempty input, checked result |
| `(++)` | O(log(min(m, n))) | Length `m + n` |
| `index`, `update` | O(log(min(i, n-i))) | Bounds checked by type |
| `splitAt` | O(log(min(i, n-i))) | Split lengths tracked |
| `length` | O(1) | Length index available |

`Data.Seq1.Unsized` provides a mutable sequence interface. Indexed reads return
`F1 s (Maybe a)`, `adjust` and `update` return `F1 s Bool`, leaving the original
state unchanged on failure or an invalid index.

## Finite-capacity and snoc vectors

`Data.FVect` tracks the current length within a fixed capacity:

```idris
FVect : (capacity : Nat)
     -> (len : Fin (S capacity))
     -> (elem : Type)
     -> Type
```

Filtering or shortening can change the length without changing capacity.
`Data.FVect.Capacity` supplies `Full` and `NotFull` evidence for capacity-aware
operations.

`Data.SnocVect` grows at the right end with `(:<)` rather than at the left.

```idris
import Data.SnocVect

suffix : SnocVect 3 Int
suffix = [<] :< 1 :< 2 :< 3
```

## Finite rose trees

`Data.Tree` provides finite rose trees (`Tree a`), each containing a value
and a list of children. `Forest a` is a list of trees. The module supports
construction, traversal, path indexing, and text rendering.

```idris
import Data.Tree

treeExample : Tree String
treeExample = T "root"
  [ T "left" []
  , T "right" [T "leaf" []]
  ]

leafExample : Maybe String
leafExample = Data.Tree.index [1, 0] treeExample
```

`index` uses zero-based child positions and returns `Nothing` for an invalid
path. `flatten` lists nodes in preorder, and `layers` groups values by depth.
`singleton`, `replicate`, and `unfold` construct trees, `drawTree` and
`prettyTree` render string-labelled trees. `Tree` implements `Functor`,
`Foldable`, `Traversable`, `Applicative`, and `Monad`.

## Ordered maps and sets

`Data.Map` and `Data.Set` provide persistent balanced search trees. Ordinary
key-based operations use logarithmic tree paths, traversal and reconstruction
have separate costs. Qualify imports when using the Idris2 base containers
alongside these modules.

| Operation | Map result | Set result |
| --- | --- | --- |
| `empty`, `singleton` | `Map k v` | `Set a` |
| `fromList` | `Maybe (Map k v)` | `Maybe (Set a)` |
| `insert`, `delete` | `Maybe (Map k v)` | `Maybe (Set a)` |
| `union`, `difference` | `Maybe (Map k v)` | `Maybe (Set a)` |
| `intersection` | `Maybe (Map k v)` | `Maybe (Set a)` |
| `findIndex` | `Maybe Nat` | `Maybe Nat` |
| `elemAt` | `Maybe (k, v)` | `Maybe a` |
| `findMin`, `findMax` | `Maybe (k, v)` | `Maybe a` |
| `deleteAt` | `Maybe (Map k v)` | `Maybe (Set a)` |
| `deleteMin`, `deleteMax` | `Maybe (Map k v)` | `Maybe (Set a)` |
| `minView`, `maxView` | Checked view | `Maybe (a, Set a)` |

Additional operations such as filtering, splitting, and subset/submap queries
propagate failure when they depend on checked tree operations. Read-only
operations such as membership and traversal retain their ordinary result types.

```idris
import Data.Map as M

mapExample : Maybe (Map Nat String)
mapExample = do
  m <- M.fromList [(1, "one"), (2, "two")]
  m <- M.insert 3 "three" m
  M.delete 1 m
```

### Set mapping and comparison

`Data.Set.map` accepts arbitrary transformations with an `Ord` constraint on
the destination element type. It rebuilds the tree and returns a checked set,
restoring ordering, uniqueness, and cached cardinality.

```idris
import Data.Set as S

setMappingExample : Maybe (Set Integer)
setMappingExample = do
  s <- S.fromList [1, 2, 3]
  S.map (const 0) s
```

The result contains just `0`. General mapping requires O(n log n) time in the
worst case. `mapMonotonic` preserves the original tree in O(n), but requires a
strictly increasing transformation (an obligation of the caller).

The unrestricted `Functor Set` instance has been removed because it cannot
express the destination ordering constraint or the checked result. `Map` can
retain its value-mapping `Functor` instance because keys remain unchanged.

`Set` equality compares cardinality and ascending contents, not tree shape.
Ordering compares ascending contents lexicographically. Insertion order and
rebalancing therefore do not affect equality for valid sets with equal contents.

### Linear maps and sets

`Data.Map1` and `Data.Set1` use opaque handles allocated in a shared store:
`MapStore1 s region k v` or `SetStore1 s region a`. Each store maintains a
`Ref1` containing a `SortedMap` of persistent values keyed by natural-number
identifiers and a monotonically increasing allocation counter.

```mermaid
flowchart TD
    A["MapStore1 / SetStore1"] --> B["Shared Ref1"]
    B --> C["Store state"]
    C --> D["nextid : Nat"]
    C --> E["SortedMap Nat collection"]
    E --> F["Handle 0"]
    E --> G["Handle 1"]
    F --> H["Map / Set"]
    G --> I["Map / Set"]
    J["casmod1 / casupdate1"] --> B
```

Construction from a list returns `Maybe` inside `F1 s`. A failed construction
is not allocated. Checked mutations report failure and retain the previous
state. Snapshots returned by `freeze` are persistent and unaffected by later
updates. Binary mutations such as union, difference, intersection, map swapping,
and set transfer operate within a single CAS callback on the shared store.

Both handles must originate from the same store. `withStore` and `withStoreIO`
introduce a scoped region parameter that binary operations require to match.

### Linear map example

```idris
import Data.Map1

linearMapExample : F1 s (Maybe (Maybe String))
linearMapExample t =
  Data.Map1.withStore (\store => \t =>
    let m # t := Data.Map1.singleton 1 "one" store t
        ok # t := Data.Map1.insert 2 "two" m t
     in case ok of
          True  => Data.Map1.lookup 2 m t
          False => Nothing # t) t
```

### Linear set example

```idris
import Data.Set1

linearSetExample : F1 s (Maybe (List Nat))
linearSetExample t =
  Data.Set1.withStore (\store => \t =>
    let a # t := Data.Set1.fromList [1, 2, 3] store t
     in case a of
          Nothing => Nothing # t
          Just x =>
            let b # t := Data.Set1.fromList [3, 4] store t
             in case b of
                  Nothing => Nothing # t
                  Just y =>
                    let ok # t := Data.Set1.union x y t
                     in case ok of
                          True  => Data.Set1.toList x t
                          False => Nothing # t) t
```

The successful results are `Just (Just "two")` and `Just [1, 2, 3, 4]`.
Both examples explicitly propagate failure instead of discarding mutation
results. The union is committed atomically within the shared store.

### Linear API overview

The following table abbreviates map and set handles as `Handle` and their
persistent counterparts as `Collection`.

| Operation | Result shape |
| --- | --- |
| `withStore` | `(forall region . Store -> F1 s b) -> F1 s b` |
| `withStoreIO` | `(forall region . Store -> IO b) -> IO b` |
| `empty`, `singleton` | `F1 s Handle` |
| `fromList`, `map` | `F1 s (Maybe Handle)` |
| `insert`, `delete` | `F1 s Bool` |
| `lookup` (`Map1`) | `F1 s (Maybe (Maybe v))` |
| `member` | `F1 s (Maybe Bool)` |
| `freeze` | `F1 s (Maybe Collection)` |
| `union`, `difference`, `intersection` | `F1 s Bool` |
| `swap` (`Map1`) | `F1 s Bool` |
| `transfer` (`Set1`) | `F1 s (Maybe Bool)` |
| `updateAt` (`Map1`), `deleteAt` (`Set1`) | `F1 s (Maybe Bool)` |

For checked indexed modifications and transfers, `Just False` represents a
successful operation that did not modify the collection, while `Nothing`
represents failure. Mapping allocates a destination handle and does not create
a transaction spanning separate stores.

## Priority search queues

Priority search queues associate a key with a priority and a value. They support
key-based lookup and minimum-priority selection for scheduling and eviction.

| Module | Key discipline |
| --- | --- |
| `Data.HashPSQ` | Hashable ordered keys |
| `Data.NatPSQ` | Natural-number keys |
| `Data.OrdPSQ` | Ordered keys |

```mermaid
flowchart LR
    A["Key + Priority + Value"] --> B["Priority search queue"]
    B --> C["Lookup by key"]
    B --> D["Find minimum priority"]
    B --> E["Insert / alter / delete"]
    D --> F["Scheduling or eviction"]
```

`OrdPSQ` and `HashPSQ` propagate failures from balancing, bucket reconstruction,
and checked modifications. The following result shapes abbreviate the queue
as `PSQ`, `NatPSQ` retains its own operation contracts.

| Operation | Result shape |
| --- | --- |
| `empty`, `singleton` | `PSQ` |
| `fromList`, `insert`, `delete` | `Maybe PSQ` |
| `lookup` | `Maybe (p, v)` |
| `findMin` | `Maybe (k, p, v)` |
| `insertView` | `Maybe (Maybe (p, v), PSQ)` |
| `deleteView` | `Maybe (p, v, PSQ)` |
| `minView` | `Maybe (k, p, v, PSQ)` |
| `deleteMin` | `Maybe PSQ` |
| `alter`, `alterMin` | `Maybe (b, PSQ)` |

```idris
import Data.OrdPSQ as Q

psqExample : Maybe (Nat, Nat, String)
psqExample = do
  q <- Q.fromList [(1, 2, "later"), (2, 1, "first")]
  Q.findMin q
```

The result is `Just (2, 1, "first")`. Equal priorities are resolved using the
queue's key-ordering rules.

### Equality and ordering

`OrdPSQ` compares canonical key-ordered bindings rather than tournament-tree
shape. Its equality requires `Ord k`, `Eq p`, and `Eq v`, ordering requires
`Ord` for all three types. Canonicalization sorts bindings, taking O(n log n)
time in the worst case, with a cached-size shortcut for equality.

The stronger key constraint also applies to equality of `HashPSQ` and
`LRUCache`. This does not imply that every container's equality has been changed
to extensional comparison, in particular, the outer hash queue and cache
retain their existing representation-level comparison semantics.

### Linear priority search queues

`Data.HashPSQ1`, `Data.NatPSQ1`, and `Data.OrdPSQ1` provide mutable
counterparts to the persistent PSQs. Like `Map1` and `Set1`, each uses an
opaque shared store with a monotonic allocation counter and a `SortedMap`
of immutable queues behind one `Ref1`-managed reference.

The handle types are `HashPSQ1 s region k p v`, `NatPSQ1 s region p v`,
and `OrdPSQ1 s region k p v`. Their stores are `HashPSQStore1`,
`NatPSQStore1`, and `OrdPSQStore1`, respectively. The key type of
`NatPSQ1` is always `Nat`.

`withStore` and `withStoreIO` scope store creation. Mutations commit via
CAS, and `freeze` returns an immutable snapshot. The same store-identity
restriction and region qualification described for `Map1` and `Set1`
also apply to the linear PSQs.

`minView` removes the minimum-priority binding, while `atMostView` removes
all bindings at or below a priority threshold in one atomic update.
`transfer` moves a binding between queues in the same store, replacing
any binding with the same key in the destination. `swap` exchanges two
queues atomically. Both reject identical handles. `mapInPlace` changes
values atomically, whereas `map` allocates in a destination store and is
not a cross-store transaction.

### Linear PSQ example

```idris
import Data.NatPSQ1
import Data.Linear.Ref1

psqExample : F1 s (Maybe (Maybe (Nat, Nat, Nat)))
psqExample t =
  Data.NatPSQ1.withStore (\store => \t =>
    let q # t := Data.NatPSQ1.singleton 1 10 100 store t
        ok # t := Data.NatPSQ1.insert 2 5 200 q t
     in case ok of
          False => Nothing # t
          True  => Data.NatPSQ1.minView q t) t
```

The example returns `Just (Just (2, 5, 200))` and removes that binding.

### Linear PSQ API overview

Here, `H` denotes a mutable handle, `Q` its immutable queue, and `k`,
`p`, and `v` the key, priority, and value types. For `NatPSQ1`, `k` is
`Nat`. Interface constraints are omitted for readability.

| Operation | Result |
| --- | --- |
| `withStore`, `withStoreIO` | Scoped store |
| `empty`, `singleton`, `fromPSQ` | `F1 s H` |
| `fromList` (Hash/Ord) | `F1 s (Maybe H)` |
| `fromList` (Nat) | `F1 s H` |
| `freeze` | `F1 s (Maybe Q)` |
| `null`, `member`, `notMember` | `F1 s (Maybe Bool)` |
| `size` | `F1 s (Maybe Nat)` |
| `lookup` | `F1 s (Maybe (Maybe (p, v)))` |
| `findMin`, `minView` | `F1 s (Maybe (Maybe (k, p, v)))` |
| `insert`, `delete`, `deleteMin`, `clear` | `F1 s Bool` |
| `insertView`, `deleteView` | `F1 s (Maybe (Maybe (p, v)))` |
| `atMostView`, `toList` | `F1 s (Maybe (List (k, p, v)))` |
| `keys` | `F1 s (Maybe (List k))` |
| `alter`, `alterMin` | `F1 s (Maybe b)` |
| `map` | `F1 s (Maybe destinationHandle)` |
| `mapInPlace` | `F1 s Bool` |
| `fold` | `F1 s (Maybe b)` |
| `foldl`, `foldr` (Nat/Ord) | `F1 s (Maybe b)` |
| `transfer` | `F1 s (Maybe Bool)` |
| `swap` | `F1 s (Maybe ())` |

An outer `Nothing` indicates an invalid handle or operation failure.
`Just Nothing` in nested results indicates a successful operation with
no associated binding. Ordinary mutations return `False` on failure,
failed updates leave the store unchanged. `transfer` returns `Just False`
when the source key is absent, and `Just True` when it is moved.

Operations inherit the underlying PSQ algorithms, with an additional
O(log m) store lookup or replacement cost for `m` allocated queues per
CAS attempt. Updates sharing a store may contend on the same reference.

## Least-recently-used caches

`Data.LRUCache` stores entries in a hash-based priority search queue. Recency
is represented by a logical clock. A successful access refreshes the entry's
priority, insertion beyond capacity evicts the least recently used binding.

```mermaid
flowchart TD
    A["Insertion or lookup hit"] --> B["Advance clock"]
    B --> C["Refresh priority"]
    C --> D{"Over capacity?"}
    D -->|No| E["Retain entries"]
    D -->|Yes| F["Evict minimum priority"]
```

### Immutable cache API

| Operation | Result |
| --- | --- |
| `empty` | `Nat -> LRUCache k v` |
| `insert` | `Maybe (LRUCache k v)` |
| `insertView` | `Maybe (Maybe (k, v), LRUCache k v)` |
| `lookup` | `Maybe (Maybe v, LRUCache k v)` |

The outer `Maybe` signals operation success, the inner `Maybe` reports an
optional eviction or lookup hit. Keep the cache returned by successful lookups
so subsequent operations observe updated recency. Zero capacity is supported,
a successful insertion into a zero-capacity cache retains no entries.

### Linear cache API

`Data.LRUCache1` wraps its state in a `Ref1` and commits updates through CAS.
For brevity, `Cache` below denotes `LRUCache1 s k v`.

| Operation | Result shape |
| --- | --- |
| `empty` | `F1 s Cache` |
| `insert` | `F1 s (Maybe Cache)` |
| `insertView` | `F1 s (Maybe (Maybe (k, v), Cache))` |
| `lookup` | `F1 s (Maybe (Maybe v, Cache))` |

Failed checked updates preserve the previous cache state. A lookup miss is not
itself an internal operation failure.

## Testing and profiling

The Hedgehog suite covers ordinary container behavior and regression cases for
empty inputs, missing keys, invalid indices, checked construction, tree
balancing, set mapping, comparison semantics, and mutable/immutable parity.
The linear tests also exercise transfers, store and allocation isolation, and
snapshot preservation. The repository includes concurrent container tests.

Build the test executable:

```sh
cd test
pack build
```

Build the profiling executable:

```sh
cd ../profile
pack build
```

The profiling functions propagate `Maybe` rather than substituting empty
containers after failures. Map lookups and set membership benchmarks retain
the results of their queries. The corresponding `SortedMap` lookup benchmark
uses the same keys (`0` through `9`). Validate successful results when comparing
performance: a prematurely failed workload is not a valid timing comparison.

## Choosing a container

| Requirement | Suggested type |
| --- | --- |
| Persistent FIFO | `Queue a` |
| Rolling bounded history | `BoundedQueue a` |
| Admission-controlled queue | `BoundedQueue1 s a` |
| Two-ended persistent sequence | `Seq a` |
| Statically bounded sequence indexing | `Seq n a` |
| Mutable sequence | `Seq1 s a` |
| Capacity encoded in the type | `FVect c l a` |
| Right-growing vector | `SnocVect n a` |
| Finite hierarchical data | `Tree a` |
| Ordered key-value bindings | `Map k v` |
| Ordered unique elements | `Set a` |
| Shared mutable map | `Map1 s region k v` |
| Shared mutable set | `Set1 s region a` |
| Keyed minimum-priority selection | A PSQ variant |
| Atomic keyed minimum-priority selection | A PSQ1 variant |
| Persistent recency-based eviction | `LRUCache k v` |
| CAS-backed recency-based eviction | `LRUCache1 s k v` |
