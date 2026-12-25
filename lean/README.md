# GF96: Lean files

Convex bodies in 3-space that two hands cannot take apart: explicit locks of eight and nine bodies, a lock of every size from 8 on, with the depth of the slabs, no lock of five, the reason why a certificate isolates a group, the four touching pairs across every split, and for the eight and the nine bodies which pairs touch. The column Paper gives the number of the statement in the paper.

## Files

- `Lock8.lean`: a lock of eight bodies. `Lock9.lean`: a lock of nine bodies. `NoFiveLock.lean`: five bodies never form a lock. `Isolates.lean`: a certificate isolates a group, to first order and for finite motions. `Slices.lean`: the slice theorem, also with an explicit depth. `LockEveryN.lean`: a lock of every size from 8 on, and the depth 65/256 of the slabs. `FourPairs.lean`: at least four touching pairs cross every split of a lock. `Touching.lean`: which pairs of the eight and of the nine bodies touch, and the removal of one of the eight bodies.
- `gen/common.lean` (definitions), `gen/basic.lean`, `gen/bridge.lean`, `gen/five.lean`, `gen/five2.lean`, `gen/five3.lean`, `gen/five4.lean`, `gen/sep.lean`, `gen/five5.lean`, `gen/four.lean`, `gen/isolates.lean`, `gen/slices.lean`, `gen/everyn.lean`, `gen/pairs.lean`, `gen/pairsthm.lean`, `gen/head.lean`: the parts, all by hand. In `gen/everyn.lean` the words `SLICEPLANE0` to `SLICEW2` and `SLICEV0` to `SLICEV2` are filled in by the generator.
- `gen/data.py`: reads the planes and certificates from the data files, checks them again in exact integers, writes the coordinate lists. `gen/build.py`: puts the parts and the lists together into the eight files; for `Touching.lean` it also computes, for each pair of bodies that do not touch, multipliers that prove it, and it holds the groups and directions of Table 3 of the paper. `gen/mutate.py`: the mutation tests.

The definitions are the same text in all eight files, and so is the first group of lemmas. Each file imports Mathlib only and compiles on its own.

## The central definition

Points and vectors are `V = Fin 3 -> R`, with the scalar product and the vector product of Mathlib. The topology of `V` is that of Euclidean space; the norm of Mathlib on `V` is the maximum norm and is not used in the definitions.

- "A body is a compact convex set with non-empty interior": `IsBody`.
- "A configuration is a finite set of bodies with pairwise disjoint interiors": `IsConfiguration B` for a family `B : I -> Set V`. The index type is `Fin n` in the results about a number of bodies; the general lemmas hold for every index type. The paper asks for at least two bodies; `IsConfiguration` and `IsLock` do not, so a family of fewer than two bodies is a lock in the sense of `IsLock`, since it has no split. This makes no difference for `lock8`, `lock9`, `lock_every_n` and `no_five_lock`; the theorems of `FourPairs.lean` that need a second body say so (`2 <= n`, or a body `j != i`).
- "A split is a partition of the bodies into two non-empty groups S and T": a set `S` of indices, with `S` and its complement non-empty.
- "Finitely many pairs a in S, b in T": a list of `Contact`, each with `a_mem : a in S` and `b_notMem : b not in S`. A pair may occur more than once, as in the text.
- "A plane separating a from b": a normal `N`, not 0 (`normal_ne`), and a point `p`; the plane is `N.x = N.p`; `a_side` says `N.x <= N.p` on the body `a`, `b_side` says `N.x >= N.p` on the body `b`. So `N` points out of `a`. `N` need not have length 1; its length can be moved into the weight.
- "A mark p on it that is the centre of a disc of this plane contained in both bodies": `disc_subset`, for some `r > 0` all `x` with `N.x = N.p` and Euclidean distance below `r` from `p` lie in both bodies.
- "A weight w > 0": `weight_pos`.
- "Sum w N = 0, sum w p x N = 0, and the N span R^3": the three further clauses of `HasCertificate`. `HasForceBalance` is the same without the moments.
- "A lock is a configuration in which every split has a certificate": `IsLock`. Both groups of a partition are asked for, although one certificate serves both (`HasCertificate.compl`).
- "A first-order motion of S against T": `IsFirstOrderMotion B S v u`, a pair `(v, u)`, not both 0, with `N.(v + u x q) <= 0` whenever a body `a` of `S` and a body `b` outside share a disc, `N` is a normal, of any length, out of `a` of the plane of this disc, and `q` is any common point of `a` and `b`. The disc is given by `N`, its centre `p` and a radius `r > 0`, as in `Contact`, and its plane separates `a` from `b`. For bodies with disjoint interiors every plane of a shared disc does so.
- "A rigid motion": `x -> R x + t` with `R` orthogonal (`move`). Rotations are among the orthogonal matrices. "The interiors of g(S) and T are disjoint": `NoOverlap`, for every `a` in `S` and `b` outside.

## Theorems

| File | Lean name | Paper | Meaning |
|---|---|---|---|
| `Lock8.lean` | `isLock_of_checks` | proof of Theorem A (method) | integer checks on lists of half-spaces, interior points and certificates imply that the polytopes form a lock; compactness, interior points and disjoint interiors are proved |
| `Lock8.lean` | `lock8` | Theorem A | the eight polytopes of the 28 integer planes form a lock (127 splits, and their complements) |
| `NoFiveLock.lean` | `no_five_setting` | Theorem 5.1 | ten affine functions with (P1) at each of five labels and points with the sign conditions of (P2) do not exist; the five convex sets are not needed and do not occur |
| `NoFiveLock.lean` | `no_five_balanced_sets` | Theorem C(a), for sets more general than bodies | five sets with interior points never all have a force balance as single bodies |
| `NoFiveLock.lean` | `no_five_balanced` | Theorem C(a), first sentence | the same for a configuration of five bodies |
| `NoFiveLock.lean` | `no_five_lock` | Theorem C(a), second sentence | five bodies never form a lock |
| `Isolates.lean` | `certificate_isolates_first_order` | Proposition 2.1, first conclusion: no first-order motion | a split with a certificate has no first-order motion |
| `Isolates.lean` | `certificate_isolates` | Proposition 2.1, second conclusion: some e > 0 | there is e > 0 such that every rigid placement of S other than the identity, with all entries of R - 1 and t below e, makes interiors overlap |
| `Isolates.lean` | `no_continuous_motion` | Proposition 2.1, third conclusion: no continuous motion | a continuous rigid motion of S that starts at the identity and never overlaps stays at the identity |
| `Slices.lean` | `slices` | Theorem 4.2 | the slice theorem: one e0 > 0 serves all m and all e > 0 with m e <= e0 |
| `Slices.lean` | `slices_depth` | proof of Theorem 4.2, the part after the choice of s_0 | with the shifts v_j (n_j.v_j = 0, f.v_j = 1) and a depth s0 given: if for 0 <= s <= s0 the points Q_j - s v_j are centres of discs in K and B_j, and for 0 <= s <= s0, h - s0 <= l <= h a point P in the interior of K has f.P = l and P x f = sum w_j (Q_j - s v_j) x n_j, then the m slabs of thickness e form a lock with the bodies of the lock whenever e > 0 and m e <= s0 |
| `Slices.lean` | `slices_corners` | the step "it suffices to check them at the four corners" in the proof of Proposition 4.4(ii) | the same conclusion from the conditions at s = 0 and s = s0 and four interior points of K at the levels h and h - s0 |
| `Lock9.lean` | `isLock_of_checks` | proof of Proposition 4.3 (method) | as in `Lock8.lean` |
| `Lock9.lean` | `lock9` | Proposition 4.3, first sentence | the nine polytopes form a lock (255 splits, and their complements) |
| `LockEveryN.lean` | `slices`, `lock8` | Theorem 4.2, Theorem A | as above |
| `LockEveryN.lean` | `lock9_cut` | Proposition 4.4(i) | the nine bodies with body 1 cut by 45x - 357y - 428z >= 65 form a lock |
| `LockEveryN.lean` | `lock_nine_depth` | Proposition 4.4(ii), with the depth | these nine and m slabs of thickness e below the cut form a lock of 9 + m bodies whenever e > 0 and m e <= 65/256 |
| `LockEveryN.lean` | `lock_nine_slabs` | Proposition 4.4(ii) as stated | for every m >= 1 these nine and the m slabs of thickness (65/256)/m, which divide the part 65 - 65/256 <= f.x <= 65 of body 1, form a lock of 9 + m bodies |
| `LockEveryN.lean` | `lock_nine_add` | Proposition 4.4(ii), without the explicit depth | these nine and m slabs of equal thickness below the cut form a lock of 9 + m bodies, for every m and every small enough thickness |
| `LockEveryN.lean` | `lock_every_n` | Theorem B | for every n >= 8 there is a lock of n convex bodies |
| `FourPairs.lean` | `four_pairs_cross` | proof of Proposition 2.2 | in a configuration, a split with a certificate is crossed by at least four pairs (a, b), a in the group and b outside, of bodies with a common point |
| `FourPairs.lean` | `lock_four_pairs` | Proposition 2.2, first sentence | in a lock at least four pairs of touching bodies cross every split |
| `FourPairs.lean` | `lock_four_neighbours` | proof of Proposition 2.2 | in a lock with a second body every body has a common point with at least four others |
| `FourPairs.lean` | `lock_card_ge_five` | the sentence after Proposition 2.3: a lock has at least five bodies | a lock of n >= 2 bodies has n >= 5 |
| `FourPairs.lean` | `lock_two_n_pairs` | Proposition 2.2, second sentence | a lock of n >= 2 bodies has at least 2 n pairs i < j of bodies with a common point |
| `Touching.lean` | `eight_touch_count`, `eight_touch`, `eight_apart` | Proposition 3.2(i) | the list `touch8` holds 20 different pairs i < j; the two bodies of each of them share a disc of a plane; the two bodies of every other pair have no common point |
| `Touching.lean` | `eight_minus_one` | Proposition 3.2(iii) | for every body d of the eight there are a non-empty group G of other bodies, with a body other than d left outside, and a vector u != 0 such that for every t >= 0 the translates by t u of the bodies of G have interiors disjoint from those of the remaining bodies outside G |
| `Touching.lean` | `nine_touch_count`, `nine_touch`, `nine_apart` | Proposition 4.3, third sentence | the same as for the eight bodies, with 24 pairs in `touch9` |

No theorem has a hypothesis that stands for an unproved step.

The data: list `i` of `planes8` holds, for the other bodies `j` in increasing order, the half-space `(a, b, c, h)`, meaning `a x + b y + c z <= h`, of body `i` given by the plane of the pair; list `j` holds the opposite half-space. A row `(i, j, k, w, x, y, z)` of a certificate names the body `i` in the group, the body `j` outside, the number `k` (from 0) of the half-space in list `i`, the weight `w` and the mark `(x, y, z) / w`. Certificate number `m` belongs to the group of the bodies `i` with bit `i` of `m` set; the last body is never in it. In `Touching.lean` a row `(i, j, k, w, x, y, z)` of `touch8` or `touch9` is a mark on the plane of the pair `i < j`; an entry `(i, j, [(l, half-space), ...])` of `apart8` or `apart9` holds multipliers `l >= 0` on half-spaces of the bodies `i` and `j` with `sum l (a, b, c) = 0` and `sum l h < 0`, so the two bodies have no common point; entry `d` of `moves8` is the group and the direction of row `d` of Table 3 of the paper.

## Not formalized

- Theorem C(b): some member of a configuration of five can be translated to infinity. It rests on Lemma 8 of Snoeyink and Stolfi, the step from there to Theorem 5.1. Corollary 1.2, which uses their results as well.
- Proposition 2.3, Example 2.4.
- Proposition 3.2(ii) and (iv): the symmetries, the numbers of vertices, edges and facets, the diameters, the smallest contact polygons. In (i), "touch in a polygon with interior points" is formalized as "share a disc of a plane"; that the common part is a polygon is not stated. In (iii) the translation is formalized for all t >= 0 with disjoint interiors; that the distance between the groups grows without bound is not stated.
- Proposition 4.3: the group of isometries, and what happens when a body is removed.
- Proposition 4.5, the lock of thirteen bodies.
- Theorem 6.1 and Corollary 6.3.
- Propositions 7.1 and 7.2.

## Versions and re-check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In a Lake project with these versions copy the folder to `R/gf96` and run from the project root `lake env lean R/gf96/Lock8.lean`, and so on. A file passes if the exit status is 0 and the output consists of the following lines `'GF96.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`, one for each name and in this order, and nothing else. For `eight_touch_count` and `nine_touch_count`, which are finite checks only, the line is `'GF96.<name>' does not depend on any axioms`.

| File | Expected output: names, in order | Time |
|---|---|---|
| `Lock8.lean` | `isLock_of_checks`, `lock8` | 94 s |
| `Lock9.lean` | `isLock_of_checks`, `lock9` | 182 s |
| `NoFiveLock.lean` | `no_five_setting`, `no_five_balanced_sets`, `no_five_balanced`, `no_five_lock` | 165 s |
| `Isolates.lean` | `certificate_isolates_first_order`, `certificate_isolates`, `no_continuous_motion` | 61 s |
| `Slices.lean` | `slices_depth`, `slices_corners`, `slices` | 113 s |
| `LockEveryN.lean` | `slices`, `lock8`, `lock9_cut`, `lock_nine_depth`, `lock_nine_slabs`, `lock_nine_add`, `lock_every_n` | 164 s |
| `FourPairs.lean` | `four_pairs_cross`, `lock_four_pairs`, `lock_four_neighbours`, `lock_card_ge_five`, `lock_two_n_pairs` | 27 s |
| `Touching.lean` | `eight_touch_count`, `eight_touch`, `eight_apart`, `eight_minus_one`, `nine_touch_count`, `nine_touch`, `nine_apart` | 13 s |

The times are for two threads on a laptop shared with other work, the import of Mathlib included. The times of `FourPairs.lean` and `Touching.lean` are from another machine, on which the other six files took between 22 and 49 s. The files with coordinate lists take about 4 GB of memory at the peak; the lists of `LockEveryN.lean` hold integers of up to 134 digits, and the certificates are checked in blocks of 32 to keep the memory down.

To write the files again: `python gen/build.py [data folder] [file ...]`, with file names such as `Lock8`; without a name all eight files are written. The data folder holds `eight_bodies.json`, `nine_bodies.json`, `nine_bodies_cut.json` and `slices.json`; without it the folder `data` beside the folder of these files is read, as in the supplementary material of the paper. The mutation tests: `python R/gf96/gen/mutate.py <scratch folder> [test ...]` from the project root; with the word `write` before the tests the changed files are only written, to be compiled one by one, and each must give errors.
