# A balanced subfamily of an atomic family

## Original statement

For all sufficiently large $k$, every atomic family $F$ on $k$ vertices contains an atomic subfamily $H$ on a set $S$ of size $ak\le s\le 2ak$. Exactly $k-s$ members remain. If every vertex belongs to at least two members of $F$, every vertex outside $S$ belongs to at least two remaining members.

## Source or original work

Oren Dubin and Yuval Peled, arXiv 2612.01128, version one, Lemma 5.3.

## Definitions and assumptions

Fix an integer $d\ge2$ and $0<a<1/2$. An atomic family on a set of size $d+1$ consists of the whole set alone. Larger atomic families are unions of two atomic families on proper subsets covering the ground set and intersecting in exactly $d$ vertices.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On the structure of minimally weakly saturated graphs for cliques

https://arxiv.org/pdf/2612.01128v1

File SHA-256: 51c21ee4707a66bd6eb135613aa00a86d2664fbfb0854def745dc75ebb2b794b

p. 17, Lemma 5.3

Lemma 5.3. Fix 0 < a < 1/2. For all sufficiently large k, every atomic family F on
[k] contains an atomic subfamily Hon a set S whose size s satisfies ak ≤s≤2ak. The
remainder F\Hhas k−s members. If Fis core-atomic, then every vertex outside S
belongs to at least two members of the remainder.
