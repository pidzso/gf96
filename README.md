# Supplementary programs for "Convex bodies that two hands cannot take apart: eight suffice, five do not"

This folder holds the programs, data and Lean files of the paper `gf96.tex`, `gf96.pdf`. A lock is a finite set of convex bodies in space with disjoint interiors in which every split into two groups has a certificate: finitely many contacts with positive weights whose forces and moments balance and whose normals span the space. The two groups of such a split cannot start to move against each other (Proposition 2.1), so two hands cannot take a lock apart. With the computer the paper gives a lock of eight convex polytopes (Theorem A), with the properties in Proposition 3.2, and locks of nine and thirteen bodies with symmetry (Propositions 4.3 and 4.5). For every n >= 8 there is a lock of n bodies (Theorem B): this follows from the locks of eight and nine bodies, a lock of nine bodies in which one body is cut, and slabs added below the cut (Theorem 4.2, proved by hand, and Proposition 4.4, computed). The other results are proved by hand: no five convex bodies form a lock, and some member of every configuration of five can be translated to infinity (Theorem C, from Theorem 5.1), so the least number of convex bodies that two hands cannot take apart is 6, 7 or 8 (Corollary 1.2); among six bodies permuted by the half-turns about three perpendicular axes through one point, with orbits not of sizes 4 and 2, some body can move alone, so they form no lock (Theorem 6.1 and Corollary 6.3); a body can be immobile without a certificate (Example 2.4); disjoint bodies can always be taken apart by two hands that regroup, but a slightly shrunk lock not by a fixed split (Propositions 7.1 and 7.2).

**Requirements.** Python 3, and numpy and scipy for `splits_from_planes.py`, `nine_data.py` and `slab_locks.py`; all other programs use the standard library only. The commands were run with Python 3.14.11, numpy 2.5.5 and scipy 1.18.1, with two threads for numpy and scipy. Run every command from this folder; the output goes to the screen, and nothing is written except temporary files of `controls.py`, which it deletes. Run times are from a Windows laptop at low priority. A run passes when its output has the expected text; the exit code is not the test. The rows marked "Control, must fail" show that a check can fail: there the expected text reports the failure. `check_lock.py`, `check_slices.py` and `slab_locks.py` end with exit code 1 when they reject the data, so the row with `slab_locks.py deep` ends with 1; every other command ends with 0.

**Two programs for one statement.** `check_lock.py` reads the planes and the certificates and checks each certificate against Definition 1.1 in integers. `eight_from_planes.py` (eight bodies) and `splits_from_planes.py` (nine, ten to twelve, and thirteen bodies) read the planes only, compute all contact polygons, and find for every split a relation with positive coefficients, as described in Section 8. The three share no code; `eight_from_planes.py` uses the module `exact_simplex.py`, `splits_from_planes.py` the module `geometry.py`. `check_tables.py` and `figures.py` have their own code for the geometry.

**Notation.** The bodies are 0, ..., n-1. The number of a split is m = 1, ..., 2^(n-1)-1, and body i is in the first group if bit i of m is 1. A pair such as 36 stands for the bodies 3 and 6.

## Theorem A: eight bodies

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem A | the certificates of all 127 splits, in integers; the bodies are bounded and have interior points | `python check_lock.py data/eight_bodies.json` | `planes 28 ; largest absolute value of an entry 20`; `splits checked 127 ; contacts per certificate 4 to 14`; `VERIFIED` | under 1 s |
| Theorem A | second method, from the planes alone, exact simplex algorithm; the stored certificates are checked once more | `python eight_from_planes.py` | `stored certificates that satisfy the definition: 127 of 127`; `splits 127 ; with a positive relation of rank 6: 127 ; with a first-order motion: 0`; `certificates built from the relations that satisfy the definition: 127 of 127` | 4 s |
| Theorem A | **Control, must fail.** seven false certificates for the second program, and each of the 28 planes raised by 1 | `python eight_from_planes.py controls` | seven lines with `REJECTED`; `planes whose raising by 1 destroys the lock: 20 of 28` | 67 s |
| Theorem A, Propositions 4.3, 4.4, 4.5 | **Control, must fail.** altered copies of all five data files for `check_lock.py` and `check_slices.py`: a plane, a mark or a weight changed, a contact or a certificate missing, the certificate of another split, a deeper cut, deeper slabs | `python controls.py` | `unaltered data accepted: 5 of 5; altered data rejected: 48 of 48` | 60 s |
| Table 1, Table 2, Table 3 and Propositions 3.2, 4.3 to 4.5 | the numbers printed in `gf96.tex` against the data files and against values computed from them: all of Tables 1 to 5; the certificate of Table 2 and its sums; the translations of Table 3 (Proposition 3.2(iii)); the decimal numbers in Proposition 3.2(iv) and after Proposition 4.3; the numbers of Proposition 4.4; the images of P under the group and P_0 are the thirteen bodies of the data file | `python check_tables.py` | `ALL AGREE : 31 of 31` | 5 s |
| the same | **Control, must fail.** twelve numbers or marks of the text changed in memory, one after the other | `python check_tables.py altered` | twelve lines with `DIFFERS`; `changes noticed: 12 of 12` | 49 s |
| Proposition 3.2, Table 3; Section 8, removal of a body | vertices, edges, facets, diameters, contact polygons, volumes and centroids; without any one body some splits have a first-order motion and a group can be translated to infinity. Controls in the same run: the volumes of the nine bodies are not pairwise different, and with all eight bodies no group can move | `python eight_data.py` | `diameter of the union 21.373`; `touch in point []`; `0.06996 (3, 6)`; `(3, 7) 3 0.001798`; `volumes pairwise different (exact) True  centroids span space True`; a `translation` in each of the eight lines `without body`; `volumes pairwise different False , different volumes 3`; `strictly opening motion 0 ; groups that translate to infinity 0` | 10 s |
| Figure 2 | the coordinates and the hidden parts, computed from the planes, give the code in `gf96.tex` (without the labels); the same command does Figure 3 | `python figures.py` | `drawings equal to those in the paper: 4 of 4` | 6 s |
| Figure 2 | **Control, must fail.** another direction of projection | `python figures.py control` | `NOT in the paper`; `drawings equal to those in the paper: 0 of 1` | under 1 s |

## Theorem B: nine bodies, the cut and the slabs

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 4.3 | the certificates of all 255 splits | `python check_lock.py data/nine_bodies.json` | `splits checked 255`; `VERIFIED` | under 1 s |
| Proposition 4.3 | second method, from the planes alone | `python splits_from_planes.py data/nine_bodies.json` | `contact polygons 24`; `rank 6: 255 of 255`; `ALL SPLITS HAVE A CERTIFICATE` | 10 s |
| Proposition 4.3 | **Control, must fail.** second method without body 4 | `python splits_from_planes.py data/nine_bodies.json without 4` | `rank 6: 107 of 127 ; splits without one: 20`; `NOT A LOCK BY THIS METHOD` | 8 s |
| Proposition 4.3 and the diameters after it | the isometries, the pairs that touch, the diameters; without any one body a split of the other eight has a first-order motion, checked exactly | `python nine_data.py` | `isometries of the configuration: 3`; `pairs that touch 24 ; in a polygon with interior points 24 ; pairs that do not touch 12`; `bodies without which the other eight form no lock: 9 of 9` | 9 s |
| Proposition 4.3 | **Control, must fail.** one plane raised by 1: the symmetry is lost | `python nine_data.py raise 0 3` | `isometries of the configuration: 1` | 9 s |
| Proposition 4.4(i) | the nine bodies with body 1 cut: the certificates of all 255 splits, with the additional half-space of body 1 | `python check_lock.py data/nine_bodies_cut.json` | `additional half-spaces 1`; `splits checked 255`; `VERIFIED` | under 1 s |
| Proposition 4.4(i) | second method, from the planes and the cut | `python splits_from_planes.py data/nine_bodies_cut.json` | `rank 6: 255 of 255`; `ALL SPLITS HAVE A CERTIFICATE` | 11 s |
| Proposition 4.4(ii) | the hypotheses of Theorem 4.2 at the four corners of the square, for every number m of slabs at once | `python check_slices.py data/nine_bodies_cut.json data/slices.json` | `f = (45, -357, -428)  lambda = 65  s0 = 65/256`; `corners of the square checked 4`; `VERIFIED: the hypotheses hold for m slabs of depth s0/m, for every m` | under 1 s |
| Theorem 4.2, Proposition 4.4 | a test on explicit locks of 10, 11 and 12 bodies (m = 1, 2, 3), built with their certificates; all splits by both methods | `python slab_locks.py 1 2 3` | `VERIFIED` three times; `511 of 511`; `1023 of 1023`; `2047 of 2047` | 2.4 min |
| Theorem 4.2, Proposition 4.4 | **Control, must fail.** slabs 16 times as deep, m = 1; ends with exit code 1 | `python slab_locks.py deep 1` | `REJECTED` | 3 s |

## Proposition 4.5: thirteen bodies

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 4.5 | the certificates of all 4095 splits | `python check_lock.py data/thirteen_bodies.json` | `planes 78`; `splits checked 4095`; `VERIFIED` | 11 s |
| Proposition 4.5 | second method, from the planes alone | `python splits_from_planes.py data/thirteen_bodies.json` | `rank 6: 4095 of 4095`; `ALL SPLITS HAVE A CERTIFICATE` | 3 min |
| Proposition 4.5 | **Control, must fail.** second method without body 0 | `python splits_from_planes.py data/thirteen_bodies.json without 0` | `rank 6: 2018 of 2047 ; splits without one: 29`; `NOT A LOCK BY THIS METHOD` | 84 s |

That the thirteen bodies are the images of P and the polytope P_0 is checked by `check_tables.py`, and Figure 3 by `figures.py`, in the first table.

## Theorem C, Theorem 6.1 and Example 2.4: checks of proofs by hand

The proofs do not depend on these programs.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem 5.1 (used for Theorem C), Lemmas 5.2 and 5.3 | the signs in Steps 1, 2 and 3 for all 1024 choices of the ten signs. Controls in the same run: without the names given by the five-cycle the table of Step 2 fails, and without mu nu >= 0 sign patterns are left in Step 3 | `python signs_five.py` | `sign choices 1024 : contradiction in Step 1 1000 , in Steps 2 and 3 24`; `the table FAILS for 960 of 1024 choices`; `mu nu >= 0 left over 0 ; control, with mu nu < 0: LEFT OVER 18`; `ALL SIGNS CONFIRMED` | 1 s |
| Theorem 6.1 | the signs in Step 2 for all sign patterns, and in Step 3 at random rational points and by signs. Controls in the same run: Step 2 without the assumption that no body can move, Step 3 without the inequalities | `python signs_six.py` | Step 2: the two patterns with all signs equal; `PATTERNS LEFT 1000`; `the rule FAILS at 1511`; `ALL SIGNS CONFIRMED` | 5 s |
| Example 2.4 | the position of the bodies, and the sign of the third component of p x n_i. Control in the same run: boxes on both sides of the points n_i | `python prism_example.py` | `NEGATIVE FOR EVERY MARK (0 < s < 1/2): no certificate`; `(0,e_3) is a first-order motion of the prism: True`; control `NOT ALWAYS NEGATIVE` | under 1 s |

No program belongs to the numerical searches for a lock of seven bodies in Section 8; they prove nothing.

## Folders and files

- `gf96.tex`, `gf96.pdf`: the paper. `check_tables.py` and `figures.py` read `gf96.tex`.
- `data/eight_bodies.json`, `data/nine_bodies.json`, `data/nine_bodies_cut.json`, `data/thirteen_bodies.json`: the planes and certificates of the locks of Theorem A and Propositions 4.3, 4.4(i) and 4.5. `planes` has one entry [a,b,c,h] for each pair i < j in lexicographic order; body i satisfies a x1 + b x2 + c x3 <= h, body j the opposite. `cuts` has further half-spaces [body,a,b,c,h]. `certificates` has one list for each split m; an entry [k,w,X,Y,Z] is the contact on plane number k (counted from 0) with weight w and mark (X,Y,Z)/w. `pairs` lists the pairs and `contacts` the pairs that touch; `contacts` is read by no program. The full description is in the first lines of `check_lock.py`.
- `data/slices.json`: the data of Proposition 4.4(ii). `K` is the body that is cut, `neighbours` are the three bodies B_i, `F` and `h` are f and lambda, `weights`, `marks` and `shift` are w_i, Q_i and v_i, `s0` is s_0.
- `geometry.py`: module of `splits_from_planes.py`, `nine_data.py` and `slab_locks.py`. `exact_simplex.py`: module of `eight_from_planes.py` and `eight_data.py`. `slab_locks.py` also imports `check_lock.py` and `splits_from_planes.py`, `nine_data.py` imports `splits_from_planes.py`, and `controls.py` runs `check_lock.py` and `check_slices.py`.
- `lean`: the Lean files, see below.

## Lean formalization

The folder `lean` holds the Lean 4 formalization described in the paragraph "Formalization" of Section 8, in eight files; its `README.md` states what is proved and how to check it. Formalized are Theorems A, B, C(a), 4.2 and 5.1, Propositions 2.1, 2.2 and 4.4, parts (i) and (iii) of Proposition 3.2, and the first and the third sentence of Proposition 4.3. Not formalized are Theorem C(b), Corollary 1.2, Proposition 2.3, Example 2.4, parts (ii) and (iv) of Proposition 3.2, the second and the last sentence of Proposition 4.3, Proposition 4.5, and Sections 6 and 7.

## Exact arithmetic

Planes, weights and marks are integers or fractions, and every decision rests on integers and fractions. Floating point is used in four places. `splits_from_planes.py` finds the coefficients of a relation with a linear program in floating point; they are then turned into fractions, six of them are solved for exactly, and the relation, the signs of all coefficients and the rank are checked exactly, so a rounding error can only make a split fail. That a split has no relation is not proved by this program. `nine_data.py` finds the motions after the removal of a body in the same way; each is rounded to fractions and its strict inequalities are checked exactly. `eight_data.py`, `nine_data.py` and `check_tables.py` take square roots only for diameters, areas and volumes that are printed or compared as decimal numbers; `check_tables.py` also orders the vertices of a polygon by angles in floating point to compute its area. `figures.py` uses square roots for the scale, the shades of the faces and the rounded coordinates; which parts are hidden is decided with fractions.

## License

The programs and the Lean files are under the MIT license (`LICENSE`). The paper is not covered by it.
