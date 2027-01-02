# Lean formalization

Proofs checked by Lean 4 with Mathlib (both at v4.35.0) for four things in this repository: the simplex and orthoplex bounds that the Grassmannian table prints as upper bounds, with the best value of seven Grassmannian cells placed within 2e-9 of a bound; certificates for 7,575 cells of the seven distance tables in `cells.csv`, of which 7,575 match the data files of version 1.15.0 (see "Coverage of the tables"); a certificate for each of the seven codes in `brouwer-codes/` and each of the seven binary constant-weight codes in `brouwer-cw/`; and the best arrangement of 2, 3, 4, 5, 6, 8, 9 and 10 points in a cube, with its uniqueness for each of those N except 10. Every theorem named below depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No file of the library uses `sorry` or `native_decide`. The statements in `Challenge/` end in `sorry` on purpose (see "Statements checked with `lake comparator`").

## Coverage of the tables

A certificate is tied to its data file through the sha256 in `cells.csv`. When a version of the data replaces a file, the certificate of the earlier file stays in the git history and holds for that file only. `gate/count_certified.py` counts the cells whose certificate matches the file of this tree: the cell is listed in `cells_scope.txt`, its manifest row records the sha256 that `cells.csv` gives for its file (`links_manifest.tsv` for a Grassmannian cell, `points_manifest.tsv` for the others), and the result files hold an `ok` line for each of its modules. Its output for version 1.15.0, run on 2027-01-02:

| Table | Cells in version 1.15.0 | In `cells_scope.txt` | Certificate matches the version 1.15.0 file |
|---|---|---|---|
| Grassmannian | 1,675 | 1,666 | 1,666 |
| Spherical codes | 5,107 | 5,107 | 5,107 |
| Game of Sloanes | 53 | 52 | 52 |
| Packomania hsp4, hsp5, hsp6 | 511 | 511 | 511 |
| Packomania scu | 239 | 239 | 239 |
| All seven tables | 7,585 | 7,575 | 7,575 |

The 10 cells that versions 1.8 and 1.9 added (the Grassmannian cells 7-1-19, 7-1-37, 7-1-49, 8-1-25, 8-1-46, 8-1-57, 9-1-36, 9-1-54 and 9-2-27, and the Game of Sloanes cell 7x31) are not in `cells_scope.txt` and have no certificate. Of the code files, the 14 of `codes_manifest.tsv` have a certificate that matches the file; the 29 code cells that version 1.9 added (9 unrestricted or mixed, 20 constant-weight) have none.

The 7,575 cells of `cells_scope.txt` date from these runs and replacements:

- 2026-11-12 to 2026-11-14: certificates for all 2,817 cells of the seven distance tables of version 1.4.
- 2026-11-15: version 1.5 replaced 1,837 of those files, removed 63 cells and added 4,075. The certificates of the 917 cells whose file was the same in both versions carried over, and the 1,572 other Grassmannian cells of version 1.5 were generated and checked again. That gave 2,489 cells in `cells_scope.txt`, each matching its version 1.5 file. The other 4,340 cells of version 1.5, all spherical codes, had no certificate in this tree.
- Versions 1.6 (2026-11-19) and 1.7 (2026-11-28) replaced the files of 1,408 of the 2,489 cells: 1,407 Grassmannian cells and the spherical code 7-479. Until 2026-12-08 the generators, the three lists, the manifests and the result files in this tree were those of the 2,489 cells and the earlier files, so 1,081 cells had a certificate that held for the version 1.7 file.
- 2026-12-08: the Grassmannian certificates were moved to version 1.7. The 8 Grassmannian cells that version 1.6 added joined `cells_scope.txt`, `All.lean`, `AllLinks.lean`, `cells_manifest.tsv` and `links_manifest.tsv` were generated from the version 1.7 files for all 1,666 cells, and both modules of the 788 cells whose file version 1.7 replaced were checked (see "Run record"). The 831 point cells of `cells_scope.txt`, their list and their manifest were left as they were.
- 2026-12-14: the point certificates were moved to version 1.7. The 5,078 spherical codes that version 1.5 added joined `cells_scope.txt`. `points_manifest.tsv` and `AllPoints.lean` are those of the run of 2026-11-18 to 2026-11-26 (below), whose certificates match the version 1.7 file for all 5,909 point cells, 7-479 included. The point modules whose compiled file that run had not kept were checked again, and `AllPoints.lean` was compiled (see "Run record").
- 2026-12-27: the certificates were moved to version 1.9.1. Versions 1.8, 1.9 and 1.9.1 replaced the files of 965 cells of `cells_scope.txt` (754 Grassmannian, 62 hsp4, 146 scu and 3 Game of Sloanes) and the words files of N(4,10,7) and A(27,8,8). The generators were run on the version 1.9.1 files, both modules of the 754 Grassmannian cells and the modules of the 211 point cells and the two codes were checked, and `All.lean`, `AllLinks.lean`, `AllPoints.lean`, the four manifests and the result rows of those modules were replaced (see "Run record"). `N_4_10_7_108.lean` and `CW_27_8_8_780.lean` replace `N_4_10_7_86.lean` and `CW_27_8_8_778.lean`.
- 2026-12-30: the certificates were moved to version 1.12.0. Versions 1.10, 1.11 and 1.12 replaced the files of 188 cells of `cells_scope.txt` (118 Grassmannian, 69 hsp5 and 1 hsp4; 104 cells in version 1.10, 26 in 1.11 and 58 in 1.12, counting each cell at its first replacement), eight of them twice. The generators were run on the version 1.12 files, and both modules of the 118 Grassmannian cells and the modules of the 70 point cells were checked (see "Run record"). Version 1.13 then replaced the files of 46 Grassmannian cells, 12 of them among the 118. The rows of the other 176 cells (106 Grassmannian, 69 hsp5 and 1 hsp4) in `All.lean`, `AllLinks.lean`, `AllPoints.lean`, the three manifests and the three result files were replaced on 2026-12-31; the 12 cells are certified for their version 1.13 file by the next entry.
- 2026-12-31: the certificates were moved to version 1.13.0. Version 1.13 replaced the files of 46 Grassmannian cells of `cells_scope.txt`. `gen/gen_cert.py` and `gen/gen_links.py` were run on the version 1.13 files, both modules of the 46 cells were checked, and their rows in `All.lean`, `AllLinks.lean`, `cells_manifest.tsv`, `links_manifest.tsv`, `cells_results.tsv` and `links_results.tsv` were replaced (see "Run record").
- 2027-01-01: the certificates were moved to version 1.14.0. Version 1.14 replaced the files of 15 Grassmannian cells of `cells_scope.txt`, one of them (12-4-72) also replaced in version 1.13. `gen/gen_cert.py` and `gen/gen_links.py` were run on the version 1.14 files, both modules of the 15 cells were checked, and their rows in `All.lean`, `AllLinks.lean`, `cells_manifest.tsv`, `links_manifest.tsv`, `cells_results.tsv` and `links_results.tsv` were replaced (see "Run record").
- 2027-01-02: the certificates were moved to version 1.15.0. Version 1.15 replaced the files of 38 Grassmannian cells of `cells_scope.txt`, 10 of them also replaced in version 1.13 and none in version 1.14. `gen/gen_cert.py` and `gen/gen_links.py` were run on the version 1.15 files, both modules of the 38 cells were checked, and their rows in `All.lean`, `AllLinks.lean`, `cells_manifest.tsv`, `links_manifest.tsv`, `cells_results.tsv` and `links_results.tsv` were replaced (see "Run record").

A run from 2026-11-18 to 2026-11-26 on three machines checked certificates for all 7,575 cells of the seven distance tables of version 1.6. It checked the cell and link modules of the 1,394 Grassmannian cells whose file version 1.6 added or replaced, the 2,705 point cells with no earlier passing check of the same certificate file, and, in a run over the version 1.5 point files, 2,374 point cells whose certificate files version 1.6 left unchanged; the other 1,102 cells (272 Grassmannian, 830 point cells) kept the results of the runs in this tree. Every module passed. Against the files of version 1.7, its certificates match for 878 of the 1,666 Grassmannian cells and all 5,909 point cells. The Grassmannian part is in this tree since 2026-12-08: the result rows of that run for 627 of the 878 cells are in `cells_results.tsv` and `links_results.tsv` (the other 251 keep the rows of the earlier runs). The point part is in this tree since 2026-12-14: `points_manifest.tsv` and `AllPoints.lean` are those of that run, and `points_results.tsv` holds its rows for 3,458 point cells (1,084 from its own check, 2,374 from its run over the version 1.5 files) and the rows of the check of 2026-12-08 to 2026-12-11 for the other 2,451.

The cells with an optimality bracket (see the second table under "Theorems") are generated from the version 1.7 files when `Packing.Cert.OptimalCells` and `Packing.Cert.Optimal_6_3_17` are built; for those cells the cell module is checked against the current file, without a link module. Since 2026-12-08 `All.lean` states the same lower ends for all seven.

Each code certificate matches its words file in `brouwer-codes/` or `brouwer-cw/` (sha256 in `codes_manifest.tsv`, also checked by `gate/count_certified.py`).

To add cells, list them in `cells_scope.txt` and run the generators and the checks of "Build" again.

## Theorems

| File | Theorem | Statement |
|---|---|---|
| `Packing/Rankin.lean` | `rankin_simplex` | Among N >= 2 points on a sphere of squared radius rho in a real inner product space, two are at squared distance at most 2 rho N/(N-1). |
| | `rankin_orthoplex` | Among more than d + 1 points on that sphere in dimension d, two are at squared distance at most 2 rho. |
| `Packing/Obtuse.lean` | `card_le_two_mul_finrank_of_mem` | Nonzero vectors with pairwise nonpositive inner products in a subspace of dimension d number at most 2d. |
| | `rankin_orthoplex_strict` | Among more than 2d points on that sphere, with rho > 0, two are at squared distance less than 2 rho. |
| | `chs_orthoplex_strict`, `chs_orthoplex_strict_subspace` | Among more than (m-1)(m+2) subspaces of dimension n in R^m, with 0 < n < m, two are at squared chordal distance less than n(m-n)/m. |
| `Packing/Grassmannian.lean` | `chs_simplex` | Among N >= 2 projectors of rank n on R^m, two are at squared chordal distance at most n(m-n)/m * N/(N-1). |
| | `chs_orthoplex` | Among more than m(m+1)/2 projectors of rank n on R^m, two are at squared chordal distance at most n(m-n)/m. |
| `Packing/Subspace.lean` | `chs_simplex_subspace`, `chs_orthoplex_subspace` | The same two bounds for subspaces of R^m of dimension n. |
| `Packing/Optimal.lean` | `le_of_hasSphericalCode_simplex`, `nonneg_of_hasSphericalCode_orthoplex`, `pos_of_hasSphericalCode_orthoplex_strict` | If `HasSphericalCode d N t` holds, then t >= -1/(N-1) for N >= 2, t >= 0 for N > d + 1, and t > 0 for N > 2d. |
| | `le_of_hasPacking_simplex`, `le_of_hasPacking_orthoplex`, `lt_of_hasPacking_orthoplex_strict` | If `HasPacking m n N t` holds, then t <= n(m-n)/m * N/(N-1) for N >= 2, t <= n(m-n)/m for N > m(m+1)/2, and t < n(m-n)/m for N > (m-1)(m+2) with 0 < n < m. |
| | `grassOpt_mem_of_bracket`, `grassBracket_simplex`, `grassBracket_orthoplex` | A bracket puts `grassOpt m n N` between its two ends; a certified value and the simplex or orthoplex bound make a bracket. |
| `Packing/Code/Sound.lean` | `hasMixedCode_of_check`, `hasCode_of_check`, `hasBinTerCode_of_check` | If the Boolean code checker accepts a list of words, the words form a code with that minimum distance: `HasMixedCode`, `HasCode q n d M` (A_q(n,d) >= M) or `HasBinTerCode m n d M` (N(m,n,d) >= M). |
| `Packing/Code/SoundCW.lean` | `hasCWCode_of_check` | If `checkCW s n d w M c` evaluates to `true`, there are M distinct binary words of length n, each with w ones, pairwise at Hamming distance at least d: `HasCWCode n d w M` (A(n,d,w) >= M). |
| `Packing/Cube.lean` | `isMaxMinDist_two`, `_three`, `_four`, `_eight`, `_nine` | The largest minimum distance among N points of the unit cube is sqrt(3), sqrt(2), sqrt(2), 1 and sqrt(3)/2 for N = 2, 3, 4, 8 and 9. |
| `Packing/Cube5.lean` | `isMaxMinDist_five` | The largest minimum distance among 5 points of the unit cube is sqrt(5)/2. |
| | `isMaxRadius_five` | The largest radius of 5 equal balls packed in the unit cube is (5 - 2 sqrt(5))/2. |
| `Packing/Cube5Unique.lean` | `isUniqueMaxMinDist_five` | Every arrangement of 5 points of the unit cube with pairwise distances at least sqrt(5)/2 is the image of Schaer's arrangement, in some order, under a symmetry of the cube. |
| | `isUniqueUpToIsometry_five` | Every such arrangement is congruent to Schaer's. |
| `Packing/CubeUnique.lean` | `isUniqueMaxMinDist_two` | Two points of the unit cube at distance at least sqrt(3) are two opposite corners. |
| `Packing/CubeUniqueSmall.lean` | `isUniqueMaxMinDist_three`, `isUniqueMaxMinDist_four` | Three or four points of the unit cube pairwise at distance at least sqrt(2) are corners of a regular tetrahedron inscribed in the cube. |
| `Packing/Cube8Unique.lean` | `isUniqueMaxMinDist_eight` | Eight points of the unit cube pairwise at distance at least 1 are the eight corners. |
| `Packing/Cube9Unique.lean` | `isUniqueMaxMinDist_nine` | Nine points of the unit cube pairwise at distance at least sqrt(3)/2 are the centre and the eight corners. |
| `Packing/Cube10.lean` | `isMaxMinDist_ten` | The largest minimum distance among 10 points of the unit cube is 3/4. Built by `lake build PackingCube10`, not by `lake build`. |
| `Packing/Cube6.lean` | `isMaxMinDist_six` | The largest minimum distance among 6 points of the unit cube is 3 sqrt(2)/4. |
| | `isMaxRadius_six` | The largest radius of 6 equal balls packed in the unit cube is (9 - 6 sqrt(2))/2. |
| `Packing/Cube6Unique.lean` | `isUniqueMaxMinDist_six` | Every arrangement of 6 points of the unit cube with pairwise distances at least 3 sqrt(2)/4 is the image of Schaer's octahedron, in some order, under a symmetry of the cube. |
| | `isUniqueUpToIsometry_six` | Every such arrangement is congruent to Schaer's. |
| `Packing/CubeBalls.lean` | `maxRadius_of_maxMinDist` | If d is that largest minimum distance for N points, the largest radius of N equal balls packed in the unit cube is d/(2(1+d)). |
| `Packing/Cert/Sound.lean` | `hasPacking_of_check` | If `check m n N k c` evaluates to `true`, there are N subspaces of dimension n in R^m that are pairwise at squared chordal distance at least k/10^10. |
| `Packing/Cert/SoundLink.lean` | `spansPack_of_link` | If `checkLink m n R c K` also evaluates to `true`, the spans of the vectors in R, the vectors of the data file, are such N subspaces: of dimension n and pairwise at squared chordal distance at least k/10^10. |
| `Packing/Cert/SoundPoints.lean` | `hasSphericalCode_of_check` | If `checkSph d N t c` evaluates to `true`, there are N unit vectors in R^d with pairwise inner products at most t/10^12. |
| | `hasBallPackingInBall_of_check` | If `checkBall d N t S c` evaluates to `true`, N balls of radius t/10^12 fit in the unit ball of R^d with disjoint interiors. |
| | `hasBallPackingInCube_of_check` | If `checkCube N t S c` evaluates to `true`, N balls of radius t/10^12 fit in the unit cube with disjoint interiors. |
| `Packing/Cert/SoundCoh.lean` | `hasCoherence_of_check` | If `checkCoh d N t c` evaluates to `true`, there are N unit vectors in C^d whose pairwise Hermitian products have absolute value at most t/10^12. |

An independent formalization of the bound in `card_le_two_mul_finrank_of_mem` is `card_le_two_mul_finrank_of_pairwise_inner_nonpos` in `PaperLib/Geometry/Sphere/RankinBound.lean` of [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Geometry/Sphere/RankinBound.lean), which bounds the family by the dimension of the whole space where ours bounds it by the dimension of a subspace `W` that contains it. Neither proof uses the other.

The generated files hold two instances of these theorems per cell.

| Generated file | Cells | Theorems per cell |
|---|---|---|
| `Packing/Cert/All.lean` | 1,666 Grassmannian | `packing_<m>_<n>_<N> : HasPacking m n N (k / 10^10)` |
| `Packing/Cert/AllLinks.lean` | 1,666 Grassmannian | `packing_file_<m>_<n>_<N> : SpansPack m n N (k / 10^10) <vectors of the file>` |
| `Packing/Cert/AllPoints.lean` | 5,107 spherical codes | `sph_<d>_<N> : HasSphericalCode d N (t / 10^12)` and `sph_file_<d>_<N>` |
| | 52 Game of Sloanes | `gos_<d>_<N> : HasCoherence d N (t / 10^12)` and `gos_file_<d>_<N>` |
| | 511 Packomania hsp4, hsp5, hsp6 | `hsp4_<N> : HasBallPackingInBall 4 N (t / 10^12)` and `hsp4_file_<N>`; the same for hsp5 and hsp6 |
| | 239 Packomania scu | `scu_<N> : HasBallPackingInCube N (t / 10^12)` and `scu_file_<N>` |
| `Packing/Cert/OptimalCells.lean` | Grassmannian 10-4-60, 10-5-56, 10-5-88, 11-4-69, 12-3-79, 13-5-92 | `bracket_<m>_<n>_<N> : GrassBracket m n N (k / 10^10) b` with b the orthoplex bound n(m-n)/m, and `grassOpt_<m>_<n>_<N>`: the best value lies between k/10^10 and b. k = 23999999999, 24999999999, 24999999999, 25454545454, 22499999999, 30769230769 and b = 12/5, 5/2, 5/2, 28/11, 9/4, 40/13, so the interval has width 10^-10 for 10-4-60, 10-5-56, 10-5-88 and 12-3-79, 6/(11 * 10^10) (about 5.5e-11) for 11-4-69 and 3/(13 * 10^10) (about 2.3e-11) for 13-5-92 |
| `Packing/Cert/Optimal_6_3_17.lean` | Grassmannian 6-3-17 | `bracket_6_3_17 : GrassBracket 6 3 17 (15937499980 / 10^10) (51/32)` and `grassOpt_6_3_17`: the best value is within 2 * 10^-9 of 51/32 |
| `Packing/Code/All.lean` | 14 codes | `code_A3_15_10_31 : HasCode 3 15 10 31` and so on, `code_N_4_10_7_108 : HasBinTerCode 4 10 7 108`, `code_CW_30_12_9_45 : HasCWCode 30 12 9 45` and so on (see "Codes") |

A `_file_` theorem states the property for the data of the cell, which are the numbers of the data file multiplied by one power of ten. It includes the number of vectors and the number of entries of each vector. The other theorem states that a configuration with the property exists.

`Audit.lean` prints the axioms behind the theorems of the first table, `AuditOptimal.lean` those of the 14 bracket theorems and `AuditCodes.lean` those of the code certificates.

## Definitions behind the statements

- `IsProjector P n`: the m x m real matrix P is symmetric, idempotent and has trace n.
- `chordalSq P Q`: `tr((P-Q)^T (P-Q)) / 2`. For two projectors of rank n this is `n - tr(PQ)` (`chordalSq_eq`), the value the repository's checker computes as `n - ||U_i^T U_j||_F^2`.
- `projMatrix U`: the matrix, in the standard basis, of Mathlib's orthogonal projection onto the subspace U of `EuclideanSpace ℝ (Fin m)`. `isProjector_projMatrix` proves that it is a projector whose trace is the dimension of U.
- `subspaceChordalSq U V`: `chordalSq (projMatrix U) (projMatrix V)`.
- `HasPacking m n N t`: there is a family of N subspaces of `EuclideanSpace ℝ (Fin m)`, each of dimension n, with `t <= subspaceChordalSq (U i) (U j)` for all `i != j`.
- `SpansPack m n N t R`: R holds N lists of n vectors with m entries each, each span has dimension n, and every two spans are at squared chordal distance at least t.
- `HasSphericalCode d N t`: there are N vectors of norm 1 in `EuclideanSpace ℝ (Fin d)` with pairwise inner products at most t.
- `HasCoherence d N t`: there are N vectors of norm 1 in `EuclideanSpace ℂ (Fin d)` with `|<x i, x j>| <= t` for all `i != j`.
- `HasBallPackingInBall d N r`: r is nonnegative and there are N centres in `EuclideanSpace ℝ (Fin d)`, each of norm at most `1 - r`, pairwise at distance at least 2r.
- `HasBallPackingInCube N r`: r is nonnegative and there are N centres whose coordinates lie in `[r, 1 - r]`, pairwise at distance at least 2r.
- `SphericalData d N t c`, `CoherenceData d N t c`, `BallData d N S r c`, `CubeData N S r c`: the data c hold N vectors with d entries each (3 for the cube), and those vectors have the property after normalization (the two code tables), after division by the positive scale S (the two ball tables) and after the move to `[0, 1]^3` (the cube).
- `grassOpt m n N`: the supremum of the t for which `HasPacking m n N t` holds. `GrassBracket m n N vlo vhi`: `HasPacking m n N vlo` holds and no t with `HasPacking m n N t` exceeds vhi.
- `HasMixedCode a d M`, `HasCode q n d M`, `HasBinTerCode m n d M`, `HasCWCode n d w M`: see "Codes".
- `IsMaxMinDist N d`: some N points of `[0,1]^3` are pairwise at distance at least d, and any N points of `[0,1]^3` include two at distance at most d.
- `IsMaxRadius N r`: `HasBallPackingInCube N r` holds and no larger radius has that property.
- `cubeSymm v σ`: the map of `[0,1]^3` to itself that permutes the coordinates by σ and then replaces x by 1 - x in the coordinates where v is true. These are the 48 symmetries of the cube.
- `IsUniqueUpToCubeSymm N d q`: every family of N points of `[0,1]^3` with pairwise distances at least d is `cubeSymm v σ` applied to q, with the points in some order. `IsUniqueUpToIsometry N d q` is the same with any isometry of space. The first implies the second. Both hold for every q when no family is feasible.
- `IsUniqueMaxMinDist N d q`: q lies in `[0,1]^3` with pairwise distances at least d, any N points of `[0,1]^3` include two at distance at most d, and `IsUniqueUpToCubeSymm N d q` holds. It implies `IsMaxMinDist N d`.

The families in these definitions are indexed, so two members can coincide. They cannot coincide when t > 0 for subspaces, when t < 1 for unit vectors and lines, or when r > 0 for centres. Outside those ranges, and for N <= 1, the existence statements hold for trivial reasons. `IsMaxMinDist N d` is false for every d when N <= 1, and `IsMaxRadius 0 r` is false for every r. In the 2,489 cells of `cells_scope.txt` N is at least 6, every Grassmannian bound is at least 0.066, every cosine and coherence bound is between 0.13 and 0.81, and every radius is at least 0.05.

## Limits of what is proved

- The simplex and orthoplex theorems are inequalities. The configurations that attain them are not characterized. The condition N <= m(m+1)/2 for equality in the simplex bound is not formalized. The condition N <= (m-1)(m+2) for equality in the orthoplex bound is `chs_orthoplex_strict`.
- A cell theorem states that a configuration with that value exists. It does not state that the configuration is optimal, and it does not compare the value with the table. The generators make that comparison, and `check/check_all.sh` makes it independently.
- The Lean data of a cell are written by a generator from the data file. Lean does not read the data file. `gen_points.py` and `gen_links.py` stop unless the file has the sha256 recorded in `cells.csv`, and their manifests record that sha256. `gen_cert.py` does not read the sha256: it stops unless the bound it computes agrees with `our_value` in `cells.csv`. The link module is what ties a Grassmannian cell to the sha256 of its file, so the seven bracket cells, which are built without a link module, are tied to their files by value only.
- `HasBallPackingInBall` and `HasBallPackingInCube` describe a packing by its centres. They are not derived from `Metric.ball`.
- The harmonic-energy and Thomson tables have no Lean certificates. Their values need square roots and real powers.
- A bracket bounds the best value of a cell from both sides. It does not prove that the bound is attained, and the brackets cover seven cells only: 6-3-17 (simplex bound) and 10-4-60, 10-5-56, 10-5-88, 11-4-69, 12-3-79, 13-5-92 (orthoplex bound).
- A code certificate states a lower bound: the words exist. It does not state that the bound is the largest possible. The words of a certificate are written into its Lean file by `gen/gen_codes.py`, which stops unless they meet the statement; the sha256 in the file header ties them to the words file, and where a words file came from is not part of any theorem.
- For points in a cube, N = 14 is solved in the literature and is not formalized here. Uniqueness of the configuration is proved for N = 2, 3, 4, 5, 6, 8 and 9. For N = 10 only the value is proved; Schaer's paper also proves that the arrangement is unique.
- The proof for N = 10 is a case analysis found by a search and checked by the kernel. It is not a formalization of Schaer's proof, which we have not read. `isMaxMinDist_ten` is not among the theorems of `comparator.json`, and `Audit.lean` does not print its axioms; `AuditCube10.lean` does. It has its own statement file and comparator configuration, `ChallengeCube10.lean` and `comparator_cube10.json`, which have been run with Lean's kernel only and not with `--paranoid`.

## Five points in a cube

`Packing/Cube5.lean` follows Schaer's proof with strict inequalities. Take five points of the cube that are pairwise further apart than sqrt(5)/2. Among all points and all corners, take the pair with the least coordinatewise distance a. A reflection and a swap of coordinates move that corner to the origin and that point to (p1, p2, a) with p1, p2 <= a <= 1/2, and then every point has a coordinate at distance at least a from every corner. The proof then needs:

1. No other point y has y1 + y2 + y3 <= 3/2 and y1 + y2 <= 3/2 - a, because such a point is within sqrt(5)/2 of (p1, p2, a).
2. Two of the other four points have the same least coordinate, and two such points are within sqrt(5)/2 of each other.

Both facts are polynomial inequalities on polytopes: 28 of degree 4 in four variables for the first, 5 of degree 3 in seven variables for the second. `gen/gen_n5.py` finds, for each one, nonnegative rational coefficients that write the difference of the two sides as a combination of products of the constraints. It checks that identity in exact arithmetic and writes the lemma to `Packing/Cube5Cert.lean` with the products as hints. Lean's `linarith` then proves the lemma from the hints and finds its own coefficients. The generated file is in the repository, so the build does not run the generator, which needs `numpy` and `scipy`.

### Uniqueness

`Packing/Cube5Unique.lean` runs the same argument with the distances at least sqrt(5)/2 and follows where each inequality is tight. If a = 0, one point is a corner, the opposite corner is forced, and the other three points are alternate vertices of the hexagon cut from the cube by the plane through its centre; the two choices are mirror images. If a > 0, the first fact can be tight only at a = 1/2, and the second forces a = 0.

Schaer's text takes 0 < a <= 1/2 in one step, with strict inequality in the first fact. At a = 1/2 the points (0, 1/2, 1/2) and (1, 0, 1/2) satisfy its hypotheses at distance exactly sqrt(5)/2, so the formal proof treats a = 1/2 separately: the two points are then determined, and two of the remaining three points are too close to each other.

`gen/gen_n5_unique.py` writes the 61 lemmas of `Packing/Cube5EqCert.lean` that locate the tight cases. Each comes from an identity of the same kind as before, with one more term subtracted from the gap: a multiple of the constraints that vanish at the extremal point, or of a(1 - 2a), or of a.

## Six points in a cube

`Packing/Cube6.lean` follows Schaer's proof with strict inequalities. Take six points of the cube that are pairwise further apart than 3 sqrt(2)/4, so at squared distance more than 9/8.

1. A half-cube of side 1/2 has squared diameter 3/4, so the six points lie in six different half-cubes and two half-cubes are empty.
2. `push`: two points in half-cubes that share a face are more than 3/4 apart across that face. Each is then within 1/4 of the opposite face of the cube.
3. `prism_three`: a slab `[0,1] x [0,1] x [0,1/4]` does not hold three of the points.
4. `layer_full`: the four half-cubes of one layer do not all hold a point. Steps 2 and 3 would confine the other two points to a box of side 1/2. So every layer has an empty half-cube, and the two empty half-cubes are opposite.
5. `six_normal`: with the empty half-cubes at (0,0,0) and (1,1,1), steps 2 and 3 put the three points nearest the origin in the cube `[0, 3/4]^3`, where two of three points are at squared distance at most 9/8.

Step 3 is the one inequality here that is not a bound on a diameter. For three points in three given quadrants of the square, `gen/n6_prism_search.py` finds by linear programming three nonnegative polynomials of degree 2, one per pair of points, and a nonnegative combination of products of the constraints, such that the sum of the polynomials times `9/8 - d^2` equals that combination. `gen/gen_n6_prism.py` solves for exact rational coefficients on the support the search found, checks the identity in exact arithmetic and writes `Packing/Cube6Prism.lean`. Two of the three polynomials contain the squares of `y` and of `1/2 - y` for the same coordinate y, so they do not vanish together, and the three strict inequalities give a contradiction. The other quadrant assignments follow by the reflections `x -> 1 - x` and `y -> 1 - y` (`Packing/Cube6Cases.lean`).

`Packing/Cube6Cases.lean`, `Packing/Cube6Core.lean` and `Packing/Cube6.lean` are case analyses written by `gen/gen_n6_cases.py`, `gen/gen_n6_core.py` and `gen/gen_n6_glue.py`. All four generated files are in the repository. The four files take about half an hour to compile on one core.

### Uniqueness

`Packing/Cube6Unique.lean` runs the argument with distances at least 3 sqrt(2)/4. Steps 1, 2 and 4 hold as before, because the bounds they use have room to spare. Step 3 becomes: three of the points in a slab `[0,1] x [0,1] x [0,1/4]` do not all have third coordinate below 1/4 (`prism_three_ge`). Its certificate has one more term on the right, the product of the three numbers 1/4 - z (`gen/n6_prism_ge_search.py`, `gen/gen_n6_prism_ge.py`, `Packing/Cube6PrismGe.lean`). In step 5 the three points nearest the origin then lie in `[0, 3/4]^3` with every pair at squared distance exactly 9/8, which makes them (3/4, 0, 0), (0, 3/4, 0) and (0, 0, 3/4) (`six_normal_ge`). The same statement for the arrangement reflected in all three coordinates gives the other three points.

The generators of the case analyses write the files for this argument when called with `--ge`: `Packing/Cube6CasesGe.lean`, `Packing/Cube6CoreGe.lean` and `Packing/Cube6Opposite.lean`. These three files and `Cube6PrismGe.lean` take about half an hour to compile on one core.

## Ten points in a cube

Schaer (1994) proved that ten points of the unit cube can be pairwise at distance 3/4 and no more. `Packing/Cube10.lean` checks his arrangement pair by pair: the four corners of the bottom face, the same four corners at height 3/4, and the points (1/2, 1/2, 1/4) and (1/2, 1/2, 1).

The upper bound is proved another way.

1. Each point gets a key from 0 to 15: the halves of [0, 1] that hold its first two coordinates and the quarter that holds its third (`key` in `Packing/Cube10Main.lean`). The box of a key measures 1/2 by 1/2 by 1/4, so two points with the same key are at squared distance at most 1/4 + 1/4 + 1/16 = 9/16. Ten points pairwise further apart than 3/4 therefore have ten different keys.
2. Sorted, the ten keys are one of the 8,008 sublists of length 10 of 0, ..., 15. The eight reflections of the cube in its three coordinates permute these patterns (`keyT`, `reflPt`), and 1,050 patterns represent them all.
3. For each of the 1,050 patterns, the data hold a proof that no ten points, one in each box of the pattern, are pairwise further apart than 3/4. A proof is a tree. An inner node splits the interval of one coordinate of one point. A leaf names two points that are at squared distance at most 9/16 wherever they lie in their intervals, or gives nonnegative weights for which the weighted sum of the squared distances minus 9/16 is at most 0. The checker bounds that sum at the vertices of the boxes, which is enough because a sum of squares is convex in each coordinate.

`Packing/Cube10Check.lean` holds the checker `check`, the proof that a state it accepts contains no ten points pairwise further apart than 3/4 (`check_sound`), and a second version `checkK` written with `Nat` operations and recursors, which the kernel evaluates quickly and which is proved equal to the first. Coordinates are integers out of 1,024. `exists_dist_le_ten_of_data` in `Packing/Cube10Main.lean` derives the bound from any list of accepted proofs that covers the 1,050 patterns.

The data are generated. `gen/gen_n10_run.py` searches for the trees with `gen/gen_n10.py`: a branch and bound that splits intervals, with the weights of a leaf taken from a linear program in floating point and then rounded to integers. The search is not trusted; the kernel checks every tree. Nine patterns are searched with other settings than the rest (`OVERRIDES` in `gen_n10_run.py`), because the kernel needs less memory for the trees those settings give. `gen/gen_n10_emit.py` writes the trees to `Packing/Cube10D00.lean` to `Cube10D39.lean`, each tree with a theorem of its own, the table that sends each of the 8,008 patterns to its representative to `Packing/Cube10SymBase.lean`, `Cube10S00.lean` to `Cube10S08.lean` and `Cube10Sym.lean`, and the assembly to `Packing/Cube10Data.lean`. All 52 generated files are in the repository (4.7 MB), so the build does not run the generators, which need `numpy` and `scipy`. Another run of the search can return different trees; the files here are those of the run in the run record.

```
cd gen
uv run --script gen_n10_run.py 0 1 <dir> 64 256
uv run --script gen_n10_emit.py <dir> ../Packing 15000
```

The first command takes a part number and a number of parts, so that several processes can share the work.

## Cell certificates

### Grassmannian

1. `gen/gen_cert.py` reads `grassmannian/<m>-<n>-<N>.txt` with the parser of `check/exact.py`, scales the decimals to integers, and runs exact integer Gram-Schmidt on the n vectors of each subspace. It writes the orthogonal vectors as data. A vector is stored as a list of natural numbers `e` and an offset `off`, which stand for the integer vector `e - off`, with the sum of `e` and the squared norm of the vector.
2. `Packing.Cert.check` verifies the data. There are N frames of n vectors of length m. Every stored sum and squared norm is correct, and every squared norm is positive. The vectors of each frame are pairwise orthogonal. For every two frames F and G, the sum over u in F and v in G of `floor(10^40 (u.v)^2 / (|u|^2 |v|^2)) + 1` is at most `(n 10^10 - k) 10^30`.
3. `hasPacking_of_check` proves that these checks give the bound. The orthogonal projector onto the span of an orthogonal frame is the sum of `w w^T / |w|^2` over its vectors, so `tr(P_F P_G)` is the sum of `(u.v)^2 / (|u|^2 |v|^2)`, and the squared chordal distance is n minus that trace.
4. `gen/gen_links.py` writes a second file per cell with the vectors of the data file and, for every frame vector w, integers g >= 1 and coefficients with `g w` equal to that integer combination of the file's vectors of the same subspace. `Packing.Cert.checkLink` verifies these equations entry by entry. A frame of n orthogonal nonzero vectors inside the span of n vectors spans the same subspace, which is `spansPack_of_link`.
5. Each generated file states that its checker returns `true` and closes the statement with `decide +kernel`. The Lean kernel evaluates the checker on the data. The compiler is not trusted.

Steps 2 and 4 check everything the proofs need, so an error in a generator cannot produce a false theorem. It can make a check fail.

The bound of a cell is k/10^10, where k is the largest integer the checker accepts. The generator stops if k differs from the cell's `our_value` rounded down to 10 decimals, or if k does not exceed the table value. For all 1,666 cells k equals `our_value` rounded down to 10 decimals. `cells_manifest.tsv` lists k and the table value for each cell.

The `+ 1` in step 2 makes the bound strict. A pair of lines at squared chordal distance exactly 1/2 is accepted at k = 4999999999 and rejected at k = 5000000000.

### Point tables

`gen/gen_points.py` writes the points of a data file, multiplied by one power of ten S, as integer vectors in the same stored form. The checkers of `Packing/Cert/CheckPoints.lean` compare integers, with a threshold t that stands for t/10^12.

- Spherical codes, `checkSph`: every vector is nonzero, and for every two vectors u and v either `u.v <= 0` or `(u.v)^2 10^24 <= t^2 |u|^2 |v|^2`.
- Game of Sloanes, `checkCoh`: a vector has a real and an imaginary part. Every vector is nonzero, and for every two vectors `|<u, v>|^2 10^24 <= t^2 |u|^2 |v|^2`, with the real and the imaginary part of the Hermitian product computed from four real dot products.
- Packomania hsp4, hsp5 and hsp6, `checkBall`: every centre c satisfies `|c|^2 10^24 <= (10^12 - t)^2 S^2`, and every two centres satisfy `|c - c'|^2 10^24 >= 4 t^2 S^2`.
- Packomania scu, `checkCube`: every coordinate x of a centre satisfies `2 10^12 |x| <= (10^12 - 2t) S`, and every two centres satisfy the same distance condition. The file uses the cube `[-1/2, 1/2]^3`. The theorem moves it to `[0, 1]^3`.

The kernel's memory grows with the number of pairs it evaluates in one theorem: cell 25-971 of the version 1.4 spherical codes passed 48 GB. For spherical codes with N^2 d above 12.5 million (89 of the version 1.4 cells, 777 of the 5,107 here), the generator cuts the points into 4 or 5 consecutive blocks and states one kernel-evaluated theorem for the count and the vectors, one for the pairs inside each block, and one for the pairs between every two blocks. `Packing/Cert/CheckBlocks.lean` joins these into the same statement `checkSph d N t c = true` that the other cells prove in one evaluation, so the theorems of `AllPoints.lean` are the same for all cells. Checked in blocks, that cell took 14 minutes and 5 GB.

For the spherical codes and the Game of Sloanes t is the smallest integer the checker accepts. For the Packomania tables it is the largest. The generator stops unless t agrees with the cell's `our_value` to within one unit of 10^-12 and beats the table value. `points_manifest.tsv` lists t and the table value for each cell.

### Tests

`Packing/Cert/Test.lean`, `TestPoints.lean`, `TestLink.lean` and `TestBlocks.lean` hold 103 cases with known answers. Each checker is run at the last threshold it must accept and at the next one, which it must reject, and on data that break one condition at a time: the count, the length of a vector, a stored sum, a stored norm, a zero vector, orthogonality, the container, the separation, a coefficient. For the block check the failing pair is placed at the end of either block, between two blocks that each pass, and between the first and the third of three blocks.

## Codes

The lower bounds below, from A. E. Brouwer's tables of unrestricted codes, are checked by the Lean kernel. Each one is a finite statement: the listed words are distinct, every symbol lies in its coordinate's alphabet, and every two words differ in at least d places.

| Theorem | Statement | Words |
|---|---|---|
| `Packing.Code.Cells.code_A3_15_10_31` | A_3(15,10) >= 31 | 31 |
| `Packing.Code.Cells.code_A3_16_11_21` | A_3(16,11) >= 21 | 21 |
| `Packing.Code.Cells.code_A4_12_7_320` | A_4(12,7) >= 320 | 320 |
| `Packing.Code.Cells.code_A4_12_8_145` | A_4(12,8) >= 145 | 145 |
| `Packing.Code.Cells.code_A5_9_5_905` | A_5(9,5) >= 905 | 905 |
| `Packing.Code.Cells.code_A5_9_6_166` | A_5(9,6) >= 166 | 166 |
| `Packing.Code.Cells.code_N_4_10_7_108` | N(4,10,7) >= 108 | 108 |

The definitions are in `Packing/Code/Sound.lean`:

- `HasMixedCode a d M`: there are M distinct words of length n, the symbol at coordinate i taken from `Fin (a i)`, every two at Hamming distance (Mathlib's `hammingDist`) at least d.
- `HasCode q n d M` is `HasMixedCode` with every alphabet of size q, so it reads A_q(n,d) >= M.
- `HasBinTerCode m n d M` is `HasMixedCode` over m + n coordinates, the first m binary and the last n ternary. This is N(m,n,d) >= M as defined by Brouwer, Hämäläinen, Östergård and Sloane (IEEE Trans. Inf. Theory 44 (1998), 140-161) and used on https://aeb.win.tue.nl/codes/23codes.html. Their definition does not fix an order of the coordinates; putting the binary ones first loses nothing, because permuting coordinates preserves Hamming distance.

`Packing/Code/Check.lean` is a Boolean checker with no Mathlib import, in the same style as the Grassmannian checker: natural-number arithmetic and `List.rec` only. `checkCode qs d M c` tests the number of words, `1 <= d`, each word's length and symbols against the alphabet sizes `qs`, and the distance of every pair. `hasMixedCode_of_check` proves that `true` implies `HasMixedCode`, and `hasCode_of_check` and `hasBinTerCode_of_check` specialize it to the two tables. Distinctness follows from `d >= 1`. The three soundness theorems are in `Audit.lean` and `comparator.json`.

`gen/gen_codes.py SPEC WORDS` writes `Packing/Code/Cells/<SPEC>.lean` from a words file of `brouwer-codes/`. It records the sha256 of the words file in the header and checks the words in exact integer arithmetic before writing, so a file that does not meet SPEC stops the run. Each certificate closes `checkCode ... = true` with `decide +kernel`. `native_decide` is not used. The seven generated files are in the repository (`codes_manifest.tsv` lists each words file with its sha256), and `lake build Packing.Code.All` checks them; `lake env lean AuditCodes.lean` prints their axioms.

### Constant-weight codes

The lower bounds below, from A. E. Brouwer's table of binary constant-weight codes (https://aeb.win.tue.nl/codes/Andw.html), are checked by the Lean kernel. Each one is a finite statement: the listed words are distinct binary words of length n with exactly w ones each, and every two of them differ in at least d places.

| Theorem | Statement | Words | Pairs |
|---|---|---|---|
| `Packing.Code.Cells.code_CW_30_12_9_45` | A(30,12,9) >= 45 | 45 | 990 |
| `Packing.Code.Cells.code_CW_29_10_8_98` | A(29,10,8) >= 98 | 98 | 4,753 |
| `Packing.Code.Cells.code_CW_25_10_12_142` | A(25,10,12) >= 142 | 142 | 10,011 |
| `Packing.Code.Cells.code_CW_26_10_12_214` | A(26,10,12) >= 214 | 214 | 22,791 |
| `Packing.Code.Cells.code_CW_27_8_8_780` | A(27,8,8) >= 780 | 780 | 303,810 |
| `Packing.Code.Cells.code_CW_29_6_6_1207` | A(29,6,6) >= 1207 | 1,207 | 727,821 |
| `Packing.Code.Cells.code_CW_27_8_12_3387` | A(27,8,12) >= 3387 | 3,387 | 5,734,191 |

`HasCWCode n d w M` is defined in `Packing/Code/SoundCW.lean`: there are M distinct words in `Fin n -> Fin 2`, each with Hamming norm w (Mathlib's `hammingNorm`, the number of nonzero coordinates), every two at Hamming distance (Mathlib's `hammingDist`) at least d. This is A(n,d,w) >= M.

`Packing/Code/CheckCW.lean` is a second checker with no Mathlib import. It stores each word as one natural number: symbol i of the word is digit i in base 2^s, and every digit is 0 or 1. The certificates use s = 5, so the base is 32. When n + 2 <= 2^s, the remainder of such a number mod 2^s - 1 is its number of ones, because 2^s leaves the remainder 1. `Nat.xor` acts on each block of s bits separately, so the digits of `Nat.xor x y` are 1 exactly where the words x and y differ, and its remainder mod 2^s - 1 is their Hamming distance. The kernel evaluates `Nat.xor` and `Nat.mod` on literals natively, so the check of one pair is two arithmetic operations. `checkCode` takes one step per coordinate. `checkCW s n d w M c` tests the number of words, `1 <= d`, `n + 2 <= 2^s`, that each word has at most n digits and each digit is 0 or 1, that the remainder of each word is w, and that the remainder for each pair is at least d. `hasCWCode_of_check` proves that `true` implies `HasCWCode n d w M`. It is in `Audit.lean` and `comparator.json`.

`gen/gen_codes.py CW-n-d-w-M WORDS` writes `Packing/Code/Cells/CW_<n>_<d>_<w>_<M>.lean` from a words file of `brouwer-cw/` and records the sha256 of the file in the header. Before writing, it checks the words twice in exact integer arithmetic, once as bit strings and once as the base-32 numbers that `checkCW` reads, so a file that does not meet the statement stops the run. A code with more than 400,000 pairs is checked in blocks of at most 800 words: one theorem `headCW ... = true` for the count and the words, one theorem for the pairs inside each block and one for the pairs between each two blocks, joined by `checkCW_of_blocks` and the lemmas of `Packing/Cert/CheckBlocks.lean`. A(29,6,6) >= 1207 is checked in 2 blocks and A(27,8,12) >= 3387 in 5. `codes_manifest.tsv` lists the seven words files with their sha256, and `lake build Packing.Code.All` builds the 14 code certificates.

`Packing/Code/TestCW.lean` holds 18 cases for `checkCW` with known answers. All words of length 4 and weight 2 together are accepted with d = 2 and rejected with d = 3. The other cases each break one condition: the count, the weight, a pair too close, a repeated word, d = 0, a digit 2, a word of length 5 checked as length 4, and a base too small for n.

## Build

Requirements: `elan`, and 11 GB of disk for the toolchain, Mathlib and its cache.

```
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

`lake build` compiles the bounds, the cube theorems for up to nine points, the checkers, their soundness proofs and the tests, and then the held-out statements and the configurations that meet their hypotheses (see "Held-out statements"). Every line that `Audit.lean` prints must end with `[propext, Classical.choice, Quot.sound]`.

To check the theorem for ten points:

```
lake build PackingCube10
lake env lean AuditCube10.lean
```

`lake build` compiles none of the `Packing/Cube10*.lean` files, because `Packing.lean` does not import them; that keeps the statements in `Challenge/` as they are. `lake build PackingCube10` compiles the checker and its soundness proof (about six minutes) and then starts one Lean process per core for the 40 data files. One at a time they took 84 minutes (see the run record).

Memory: the figures here are the maximum resident set size that GNU `time` reports in kB, divided by 10^6, so 15.8 GB is 15.1 GiB. A Lean process that only imports Mathlib and the checker uses 6.9 GB. A data file uses between 7.0 and 15.8 GB. The kernel keeps what it computed for a tree until the theorem of that tree is checked, so a file needs the memory of its largest tree, and the largest trees need about 15 GB each. On a machine with less than about 16 GB per core, `lake build PackingCube10` can run out of memory. `gate/build_cube10.sh` builds the same target with one data file at a time (`PAR=2 gate/build_cube10.sh` for two), and then needs 16 GB in all. In the first version of these files a data file held all its trees in one theorem and needed up to 28 GB.

To check the cells:

```
python3 gen/gen_cert.py
python3 gen/gen_links.py
python3 gen/gen_points.py
lake build PackingCells
```

The generators write 4,147 files under `Packing/Cert/Cells/` (ignored by git), the three generated lists and three manifests. `lake build PackingCells` starts one Lean process per core. To check one cell, run `python3 gen/gen_cert.py 6-2-15` and then `lake build Packing.Cert.Cells.C_6_2_15`.

To check the seven brackets:

```
python3 gen/gen_cert.py 6-3-17 10-4-60 10-5-56 10-5-88 11-4-69 12-3-79 13-5-92
lake build Packing.Cert.OptimalCells Packing.Cert.Optimal_6_3_17
lake env lean AuditOptimal.lean
```

## Statements checked with `lake comparator`

`Audit.lean` shows which axioms the theorems use, but the theorems and the definitions they mention sit in the same library as the proofs. `Challenge.lean` and `Challenge/` separate them. They import only Mathlib, copy every definition that a statement mentions from `Packing/` (the structures, the checkers, the points such as `five` and `nine`), and state the 59 theorems of `Audit.lean` and one cell of each of the seven tables (`Challenge/Cert/Cells.lean`) with `sorry` in place of the proof. They are about 900 lines. To check what is proved, read these files next to the tables under "Theorems" and "Definitions behind the statements". The proofs do not need to be read.

`lake comparator` (Lean 4.35) builds `Solution.lean`, which imports the library and the seven sampled cell files, exports it, and accepts only if every theorem named in `comparator.json` has the same statement as in the challenge, every constant of the challenge (definitions included) is identical in the library, the proofs use only `propext`, `Classical.choice` and `Quot.sound`, and Lean's kernel replays them. `--paranoid` also requires the external kernels shipped with Lean to accept.

```
python3 -I gen/gen_cert.py 3-1-43
python3 -I gen/gen_points.py game-of-sloanes:3-24 spherical-codes:6-138 packomania-hsp4:30 packomania-hsp5:39 packomania-hsp6:16 packomania-scu:135
lake comparator --paranoid
```

The sandbox needs `bwrap` on Linux. `gen/gen_challenge.py` writes `Challenge/` from the library and `gen/gen_challenge.py --check` fails if the files differ from a fresh run. `Challenge/Cert/Cells.lean` is written by hand. One definition is copied without being named by a statement: Lean gave `Packing.Cube5.T` an auxiliary proof that the value of `five` reuses, so `cd` and `T` precede `five` in `Challenge/Cube5.lean`.

When to run it again: before a pull request that changes a file under `Packing/` other than the generated cell files, or that adds a theorem to `Audit.lean`, run `python3 -I gen/gen_challenge.py` (and commit what it writes), then `lake comparator --paranoid`, or `gate/comparator_run.py` on a Kaggle CPU kernel. A pull request that only adds or replaces cells does not need it, because the cell statements use the definitions the challenge already fixes.

## Held-out statements

`Heldout.lean` is a second copy of the 59 theorems of `Audit.lean` and of every definition they mention, written out as Lean text under the namespace `Heldout` and checked against the library each time it builds. Unlike `Challenge/`, it is not written by a script, and it is not meant to be regenerated: it is the copy that the library is compared with. For each definition `X` it proves `@Packing.X = @Heldout.X` by `rfl`; for `checkCoh`, `checkBall` and `checkCube` it unfolds both sides and rewrites with the identities of their parts, because the kernel took too long to check `rfl` for them, and for the structures `IsProjector` and `OkFrame`, which it declares again field by field, it uses `propext`. The data structures `Vec`, `Coef` and `CVec` are the library's own types, because a second declaration would give the checkers a different type; for each of them a theorem `X_mk_same` fixes the names, the order and the types of the fields, and the source text is kept in a comment. Each theorem is then stated against the held-out definitions as it reads in the library, and proved by applying the library's theorem. `HeldoutCube10.lean` does the same for `isMaxMinDist_ten`. The generated cell theorems are not copied: they are instances of the checkers and definitions that the file fixes.

What this proves: if a definition of the library changes in a way that is not definitionally equal, or a headline theorem is weakened (a weaker conclusion, or a stronger or extra hypothesis), `Heldout.lean` fails to compile. When a statement or a definition is changed on purpose, change it in `Heldout.lean` by hand in the same commit. A change that strengthens a theorem also stops the build, until the copy is updated.

`Vacuity.lean` shows that the hypotheses of the headline theorems can be met, so that no theorem is about an empty set of configurations. Each of its theorems is stated against the held-out definitions:

- `rankin_hyps`, `rankin_unit_hyps`: N points of `ℝ^d` with squared norm ρ, or norm 1, for d >= 1 and every N (the `rankin_*` bounds).
- `card_le_two_mul_finrank_of_mem_hyps`: the vectors 1 and -1 of `ℝ^1`, which meet the bound 2d with equality.
- `exists_subspace`, `exists_isProjector`: a subspace of `ℝ^m` of every dimension n <= m and its projector (the `chs_*` bounds and `chordalSq_eq`), from `isProjector_projMatrix`.
- `span_frames_hyps`: the standard basis (`subspaceChordalSq_span_frames`).
- `hasSphericalCode_one`, `hasSphericalCode_antipodal`, `hasPacking_zero`, `grassBracket_hyps`: the hypotheses of the theorems of `Packing/Optimal.lean`. `HasSphericalCode 1 2 (-1)` meets the simplex bound -1/(N-1) with equality.
- `check_hyps`, `link_hyps`, `checkSph_hyps`, `checkCoh_hyps`, `checkBall_hyps`, `checkCube_hyps`, `hasMixedCode_of_check_hyps`, `hasCode_of_check_hyps`, `hasBinTerCode_of_check_hyps`, `hasCWCode_of_check_hyps`: certificates that each checker accepts, taken from the known-answer tests or as small (every `*_of_check` theorem and `spansPack_of_link`).

The cube theorems needed no new theorem, because `IsMaxMinDist`, `IsMaxRadius` and `IsUniqueMaxMinDist` contain the existence of an arrangement. `IsUniqueUpToIsometry` does not: it holds for every q when no arrangement is feasible. `isUniqueUpToIsometry_five_hyps` and `isUniqueUpToIsometry_six_hyps` restate the arrangements that `isUniqueMaxMinDist_five` and `isUniqueMaxMinDist_six` give, and `maxRadius_of_maxMinDist_hyps` restates `isMaxMinDist_two` for the hypothesis of `maxRadius_of_maxMinDist`.

```
lake build Heldout
lake env lean AuditHeldout.lean
lake build HeldoutCube10
```

`lake build` builds `Heldout` too. No line that `AuditHeldout.lean` prints may list an axiom other than `propext`, `Classical.choice` and `Quot.sound`; the certificates checked by `decide +kernel` use fewer or none. `lake build HeldoutCube10` needs `lake build PackingCube10` first (see "Build").

## Independent kernels

`gate/kernels_run.py` runs the comparator's check again with less taken on trust, after Andrew Sutherland's check of a Lean proof (https://math.mit.edu/~drew/erh/): the packages are fetched fresh and compared with the ones the certificates were built against, no Lean process has a network, every module is replayed by two checkers, and the full export goes to every kernel that comes with Lean. It needs a Linux host with user namespaces (`unshare -n`), and about 20 GB of disk for the exports (6.3 GB for `Challenge`, 6.5 GB for `Solution` and 6.5 GB for the planted solution).

```
export LEAN_TC=<the toolchain directory of lean-toolchain>
python3 -I gate/kernels_run.py setup WORK <commit>
python3 -I gate/kernels_run.py run WORK
python3 -I gate/kernels_run.py plant WORK
```

`finish WORK` completes a `run` that stopped after `export`, from the recorded exports.

`setup` is the only phase with a network: it clones this repository at the commit into `WORK/repo`, fetches the packages of `lake-manifest.json` and the Mathlib cache into an empty cache directory, and builds lean4lean from a pinned commit. `run` checks that the project it builds holds the sources of the commit, that a connection from inside `unshare -n` finds no network, that each package is at its manifest revision with the same sources and compiled files (.olean, .olean.private, .olean.server, .ir) as the fresh copy, that six packages rebuilt from source, the modules the cache holds named one by one, give the compiled files of the cache and no others, that `Challenge` compiles against the fresh packages, and that the source scan finds none of its patterns (`sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `debug.skipKernelTC` and 17 more). It then replays each module that `Challenge` and `Solution` import with `leanchecker` and lean4lean, exports both modules, runs each kernel on the solution export, runs `lake comparator` in bubblewrap with the external kernels, and checks that `git status` of the clone is empty and that the sources of the built project and the package hashes are as they were before the build. `plant` makes one change per check in a scratch copy, and each check must reject it for that change. Each phase writes `WORK/summary.json`, prints `DONE` when every step passed, and otherwise prints `FAILED` with the steps and exits 1. An export starts only with 16 GB of free disk; with less, the phase prints `STOPPED` and exits 3. The summary of a run goes to `gate/summaries/kernels_<version>.json`.

## A second kernel on the cell certificates

`lake comparator --paranoid` runs nanoda and the other external kernels on the library and on seven cells. `gate/nanoda_run.py` runs nanoda on the cell modules themselves. nanoda is a kernel for Lean 4 written in Rust, which shares no code with Lean's kernel. The cell modules import only the checkers, not Mathlib: a Grassmannian cell module imports `Packing/Cert/Check.lean`, its link module `CheckLink.lean` and the cell module, an `S_` module `CheckBlocks.lean` and the other point modules `CheckPoints.lean`; `CheckLink` and `CheckBlocks` import `CheckPoints`, which imports `Check`, which imports nothing outside Lean's core library. So an export of a batch of cells holds Lean's core library, the checkers and the cells: about 350 MB for one cell and 475 MB for 311 small ones. The soundness theorems that turn a passing check into a statement about packings use Mathlib; nanoda sees those only in the comparator.

`gate/nanoda_build.sh` builds the two programs from source at pinned commits: `nanoda_bin` from nanoda_lib `7aa17cf6` (cargo, or a pinned Rust Docker image where cargo is not installed) and `lean4export` at tag `v4.35.0` (`5a9a355d`), the toolchain of this project. Lean 4.35.0 also ships builds of both (`nanoda_bin`, `leanexport`); the runner uses those when `NANODA` and `LEAN4EXPORT` are not set.

```
bash gate/nanoda_build.sh ../nanoda-tools          # prints NANODA=... and LEAN4EXPORT=...
export NANODA=... LEAN4EXPORT=... OUT=../nanoda
python3 -I gate/nanoda_run.py plan                  # batches of the modules of cells_scope.txt
python3 -I gate/nanoda_run.py run --par 3
python3 -I gate/nanoda_run.py summary               # OUT/summary.json, OUT/modules.tsv
python3 -I gate/nanoda_run.py control C_10_1_100    # the planted-change control
```

The cell modules must be compiled first (`lake build PackingCells`). `plan` groups the modules into batches of at most 400 MB of compiled files (`--batch-mb`); `--modules FILE` takes the modules from a file instead of the scope, and `sample HEAVY RANDOM TABLES` writes such a file: the HEAVY largest source files of each table and RANDOM others, chosen by a sha256 of a fixed seed and the module name. For each batch `lean4export` writes one export file and `nanoda_bin` checks every declaration in it, on one thread with a 1 GB stack, the Nat and String extensions on, and only `propext`, `Classical.choice` and `Quot.sound` admitted (`sorryAx`, which the core library declares and no cell uses, is skipped). A batch passes when every theorem of each of its modules is declared in the export and nanoda exits 0 and prints `Checked N declarations with no typechecker errors`. The theorems expected of a module are the `theorem` lines of its generated source (`ok_m_n_N` in a cell module, `link_m_n_N` in a link module, `ok_gos_…`, `ok_hsp…`, `ok_scu_…` or the several `ok_sph_…` theorems in a point module), each under `Packing.Cert.Cells`; `presence EXPORT MODULE…` runs this check alone, and `verify` exports the batches of `OUT/batches.tsv` and runs only this check. A batch with a missing theorem is marked MISSING, is not given to nanoda, and is split into single modules. A batch that nanoda rejects is split into single modules; a batch that is killed or reaches the time limit (`--limit`, 4 hours) is split in halves. A module whose batch of one is killed or times out has no verdict, which is not a failure of its certificate. `run` records the time and the peak memory (maximum resident set size) of every export and every check, and it resumes where it stopped. On a shared machine a new batch waits while any of these holds: outside the night with `--night-only`, free disk under `MIN_FREE_GB`, a file `OUT/PAUSE`, a CPU or memory sensor at `HOT_CPU` or `HOT_MEM`, or `MAX_PROCS` Lean, export and checker processes already running, other jobs' included (the docstring gives the defaults); `held` prints which one applies.

`control MODULE` is the test of the test. It exports one Grassmannian module, whose theorem says that the certificate has squared chordal distance at least k/10^10, and runs nanoda on three versions of that export: as written, which must be accepted; with k multiplied by 10^6, a false statement, which must be rejected; and with k - 1, a weaker true statement, which must be accepted. k occurs once in the export. The third version is the check that a rejection comes from the false statement and not from any change to the file: the export stores each literal once, and a value that is already in the file (1, for example) makes nanoda stop before it checks anything ("Attempted to insert duplicate Expr"). Two more versions test the list of admitted axioms. In both, the declaration of the module's theorem `ok_m_n_N` moves to the end of the export (no other declaration uses it). Unchanged, it must be accepted; with its proof replaced by `sorryAx T false` (T the theorem's type, three new expressions), it must be rejected, because nanoda leaves `sorryAx` out of its environment.

In `gate/gate.py`, `NANODA = True` adds the same steps to the clean-clone gate: it installs Rust, runs `gate/nanoda_build.sh`, checks the modules of the slice that passed, and runs the control on the first Grassmannian module of the slice. It is off by default: nanoda took about 60% of the process time of Lean's own check on the Grassmannian modules and about 140% on a sample of the point modules (see the run record).

## Run record

The runs below were made from 2026-11-12 to 2026-11-14 with Lean 4.35.0 and Mathlib v4.35.0, on the version 1.4 data. They cover all 2,817 cells of that version, of which the 917 of this tree are a part; the result files here keep the lines of those 917. A tree hash is the sha256 that `gate/gate.py` computes over the paths and contents of `lean/`.

**One machine** (Xeon E5-1650 v2, 12 threads, 64 GB).

| Step | Result | Process time |
|---|---|---|
| Grassmannian cells (`cells_results.tsv`) | 1,486 of 1,486 | 5.0 h |
| Links to the data files (`links_results.tsv`) | 1,486 of 1,486 | 2.1 h |
| Point tables (`points_results.tsv`) | 1,331 of 1,331 | 43.7 h |
| `All.lean`, `AllLinks.lean`, `AllPoints.lean` | compile, no output | |
| `lake build` and `Audit.lean` | 45 lines, each ending with the three standard axioms | |

That is every one of the 2,817 cells of version 1.4. Unsplit, the 13 largest spherical codes did not finish on this machine, and one of them passed 48 GB. They pass in blocks.

**From a clean clone** (Kaggle CPU kernels, 4 cores, about 30 GB). `gate/gate.py` clones this repository at a pinned commit (version 1.4 for these runs), lays `lean/` over it, installs the toolchain, builds the library, runs the audit, writes the cell files of its share from the data files, checks them, and compiles the theorems of `All.lean`, `AllLinks.lean` and `AllPoints.lean` for its share. `gate/summaries/` holds the summary of each kernel.

| Kernels | Tree hash | Modules | Passed |
|---|---|---|---|
| `s0` to `s4`, a fifth of the cells each, 4 processes | `c4880c63` | 4,303 | 3,919 |
| `r0a` to `r4b`, the 384 others one at a time | `c4880c63` | 384 | 295 |
| `giants`, the 89 others, checked in blocks | `319479da` | 89 | 89 |
| `final`, build and audit and one cell | `d28fb11d` | 1 | 1 |

The 384 modules that did not pass in the first row were stopped by the memory limit with four processes running. The 89 that did not pass alone are the spherical codes that are now checked in blocks. So each of the 4,303 cell modules passed from a clean clone: 4,214 at the first tree and 89 at the second. Build and audit were clean in every kernel. The third tree is the second plus the proofs for eight points.

The files that the cells import, the three lists and the three manifests are the same in the three trees. `gen/gen_points.py` differs between the first tree and the others. Run again on the first machine, the later version wrote all 1,331 point files byte for byte as they were checked, and left `AllPoints.lean` and the manifest unchanged.

**Replay.** `leanchecker` replayed 96 modules in the kernel on the first machine, each in its own process: the 37 modules of the library, the three lists, and 56 cell modules (`gate/replay_modules.txt`). The cells are seven per table, the smallest, the largest and five spaced evenly between them by cost, with both modules of each Grassmannian cell. All 96 ended with exit code 0 and no output (`gate/replay_results.tsv`). The root module `Packing`, which holds only imports, was also on the list: the checker ran out of memory on it, at 40 GB when run alone.

**After the merge with version 1.5** (2026-11-15, first machine). The generators were run on the version 1.5 data for the 917 cells of `cells_scope.txt`. All 1,003 files came out byte for byte as they were checked, so their results above stand. The three lists for the 917 cells compile with no output, `lake build` succeeds, and `Audit.lean` prints 45 lines that each end with the three standard axioms. From a clean clone at the version 1.5 commit (kernel `v15`, tree hash `c871590d`), the library builds, the audit prints the same 45 lines, and one cell of each of the seven tables passes with its theorems from the three lists.

**Nine points, uniqueness** (2026-11-15). On the first machine `Packing/Cube9Unique.lean` builds and `isUniqueMaxMinDist_nine` depends on the three standard axioms; the full library was not rebuilt there. From a clean clone at the merge commit `abc1eed` with this tree laid over it (kernel `cube9`), `lake build` succeeds, `Audit.lean` prints 46 lines that each end with the three standard axioms, and one cell of each of the seven tables passes. An earlier run of that kernel copied the tree into a subdirectory and so built the tree of the merge commit; `gate/gate.py` now copies over an existing `lean/`.

**Grassmannian cells of version 1.5** (2026-11-15, first machine, three Lean processes). The generators were run for all 6,829 cells of version 1.5. The 1,572 Grassmannian cells whose file is new or changed pass: 1,572 of 1,572 cell modules in 5.4 h of process time and 1,572 of 1,572 links to the data files in 2.4 h, the slowest module in 141 s. Their lines are appended to `cells_results.tsv` and `links_results.tsv`; the lines of the 86 earlier cells carry the module names of the version 1.4 run, without the `C_` prefix. `All.lean` and `AllLinks.lean`, now with 1,658 theorems each, compile with no output. The library is unchanged from the merge commit, so `lake build` and the audit were not run again. From a clean clone at the merge commit `abc1eed` with this tree laid over it (kernel `v15g`), the library builds, the audit prints 45 lines, and all 1,572 of these cells pass again with their links, together with one cell of each table: 3,152 of 3,152 modules, and the two lists for them compile with no output.

**Comparator** (2026-11-16, Kaggle CPU kernel `packing-lean-comparator`, 4 cores, summary in `gate/summaries/comparator.json`). `gate/comparator_run.py` clones this repository at `beb5b9f`, lays this tree over it, writes the seven sampled cell files, builds `Challenge` and `Solution` and runs `lake comparator` on the 53 theorems of `comparator.json`. Kaggle containers do not allow the namespaces `bwrap` needs, so each run was repeated with `--inadvisably-no-sandbox` and the container was the only isolation. `lake comparator` accepted (Lean's kernel, 287 s). `lake comparator --paranoid` accepted: Lean's paranoid and default kernels, lean4lean, nanoda, con-leche and con-ron (con-leche and con-ron report 35,817 declarations, `--verified`), 702 s. As a control, the same run with `d ≤ dist` changed to `d < dist` in the challenge's `IsMaxMinDist` was rejected: `Const does not match between challenge and target 'Packing.Cube.IsMaxMinDist'`. A comparison of the 195 constants of the challenge with the library's (level parameters, reducibility hints, safety and hashes of type and value) found no difference.

**Ten points** (2026-11-19, a 12-core x86-64 machine, clean clone at `238da19` with the three hand-written files and the three generators laid over it). The search ran in six processes with Python 3.12.14, numpy 2.5.5 and scipy 1.18.1 and returned a tree for each of the 1,050 patterns in 15 minutes. `gen_n10_emit.py` wrote the 53 files that are in this tree. Built three modules at a time on that machine (47 GB), the 41 data files, the nine table files, `Cube10SymBase`, `Cube10Sym`, `Cube10Data` and `Cube10` passed in 87 minutes of wall time, the slowest three data files in 572 s. `isMaxMinDist_ten` depends on the three standard axioms. Checked one at a time, the seven largest data files took 109 to 364 s and 14.2 to 28.0 GB each, and three of the smallest 43 to 60 s and 9.8 to 10.9 GB. An earlier emission of the same trees into 1,051 smaller files also passed. From a clean clone at `238da19` with this tree laid over it (Kaggle CPU kernel `packing-lean-gate-cube10`, 4 cores, 31 GB, `gate/gate_cube10.py`, summary in `gate/summaries/cube10.json`), `gate/build_cube10.sh` built `PackingCube10` with one data file at a time in 102 minutes: the 41 data files in 5,569 s, the slowest in 402 s. `AuditCube10.lean` printed the three standard axioms, and `gen_challenge.py --check` found `Challenge/` unchanged. A first run of that kernel with `lake build PackingCube10`, four processes at once, ran out of memory on seven data files.

**Ten points, one theorem for each tree** (2026-11-20). The files of the record above held the trees of a data file in one theorem, and the largest file needed 28.1 GB. Checked as seven theorems in one Lean process, the seven trees of that file needed 14.4 GB. The emitter now writes one theorem for each tree, and nine patterns are searched with other settings: for each of the 14 patterns with the largest trees, the trees of several settings were checked one per Lean process, and the setting whose tree needed the least memory was kept (24.8 GB to 8.5 GB for the largest; for three patterns a tree with fewer bytes needed 21 to 26 GB where the tree in use needs about 15). On the 12-core machine, from a clean checkout of `10bb9a0` with the two changed generators laid over it, the nine patterns were searched again and `gen_n10_emit.py` wrote the 52 files that are in this tree. Built one at a time, the 40 data files took 5,050 s and between 7.0 and 15.8 GB each; `lake build PackingCube10` then succeeded and `isMaxMinDist_ten` depends on the three standard axioms. From a clean clone at `10bb9a0` with the generated `Cube10` files of that commit removed and this tree laid over it (Kaggle CPU kernel `packing-lean-gate-cube10`, 4 cores, 31 GB, summary in `gate/summaries/cube10.json`), `gate/build_cube10.sh` built `PackingCube10` in 88 minutes: the 40 data files in 4,655 s, the slowest in 409 s. `AuditCube10.lean` printed the three standard axioms, and `gen_challenge.py --check` found `Challenge/` unchanged.

**Comparator for ten points** (2026-11-20, Kaggle CPU kernel `packing-lean-comparator-cube10`, 4 cores, 31 GB, `gate/comparator_cube10_run.py`, summary in `gate/summaries/comparator_cube10.json`). After the same build, `lake comparator --config comparator_cube10.json` judged `PackingCube10` against `ChallengeCube10.lean`, which imports only Mathlib, copies `Pt`, `InCube` and `IsMaxMinDist` from `Packing/Cube.lean` and states `isMaxMinDist_ten` with `sorry`. Lean's kernel accepted in 4,284 s with 8.9 GB. With `3 / 4` changed to `2 / 3` in the challenge it was rejected: `Challenge and solution theorem statement do not match`. As in the comparator record above, `bwrap` cannot create a namespace in a Kaggle container, so both runs used `--inadvisably-no-sandbox`. `--paranoid` was not run. The build step of this kernel also compiled the `Cube10D40.lean` of `10bb9a0`, which no file of this tree imports; `gate/comparator_cube10_run.py` now removes it first.

**Version 1.7** (2026-11-28, a 16-core x86-64 machine, four Lean processes at most, summary in `gate/summaries/comparator_1.7.json`). On the version 1.7 tree, `lake build Packing` and `lake build Challenge` succeed; `lake env lean Audit.lean` prints 58 lines, each on `propext`, `Classical.choice` and `Quot.sound`; `gen/gen_challenge.py --check` reports that `Challenge/` matches a fresh run. `gen/gen_cert.py 10-5-56 12-3-79 6-3-17` writes the three bracket cells from the files of this version, and `Packing.Cert.OptimalCells` and `Packing.Cert.Optimal_6_3_17` build; their six theorems depend on the three standard axioms. `lake build Packing.Code.All` builds the seven code certificates (125 s with the library already built) and `AuditCodes.lean` shows all ten of its theorems on the three standard axioms. `lake comparator` judged the 65 theorems of `comparator.json`: Lean's kernel accepted (201 s), and `--paranoid` accepted with Lean's paranoid and default kernels, lean4lean (35,882 declarations), nanoda, con-leche and con-ron (35,885 declarations, `--verified`), 500 s. `bwrap` was not installed on that machine, so every run used `--inadvisably-no-sandbox`. Two controls were rejected: `d ≤ dist` changed to `d < dist` in the challenge's `IsMaxMinDist` (`Const does not match between challenge and target 'Packing.Cube.IsMaxMinDist'`), and `d ≤ hammingDist` changed to `d < hammingDist` in the challenge's `HasMixedCode` (`Const does not match ... 'Packing.Code.HasMixedCode'`). The code certificates were first built on 2026-11-26 on an x86-64 Linux host limited to 6 CPUs and 20 GB, one module at a time; `codes_manifest.tsv` records the build time and peak memory of each (7 to 64 s; 7.0 to 17.9 GB, of which about 7 GB is the loaded Mathlib). Planted failures from `gen/gen_codes.py SPEC WORDS --plant dup|close` (a repeated word in A5_9_5_905 and in A3_15_10_31, one symbol changed so that the minimum distance is d-1 in A5_9_5_905 and in N_4_10_7_86) were rejected by the kernel.

**Brackets for four more cells** (2026-11-28, the 16-core machine of the version 1.7 record, two cores and one Lean process at a time, summary in `gate/summaries/brackets_1.7.json`). On the version 1.7 tree with this `OptimalCells.lean`, `gen/gen_cert.py` wrote the seven bracket cells from the files of this version; `C_12_3_79` has the sha256 of the earlier record. `Packing.Cert.Cells.C_10_4_60`, `C_10_5_88`, `C_11_4_69` and `C_13_5_92` built in 14, 41, 19 and 59 s with at most 2.1, 5.8, 2.8 and 8.0 GB, then `Packing.Cert.OptimalCells` and `Packing.Cert.Optimal_6_3_17` built, and `AuditOptimal.lean` printed 14 lines, each on the three standard axioms. Two planted failures per new cell were rejected: `grassOpt` with the lower end (k+1)/10^10, one unit above the certified value, did not compile, and the cell file with k+1 in place of k was rejected by the kernel (`decide` proved the proposition false); the same file with k unchanged passed. The library under `Packing.lean` is unchanged, and `lake comparator` was run again on the 65 theorems of `comparator.json`: Lean's kernel accepted (217 s), `--paranoid` accepted with the same six kernels as in the version 1.7 record (638 s), and the two controls of that record were rejected with the same messages. `gen/gen_challenge.py --check` reported that `Challenge/` matches a fresh run, and `Audit.lean` printed 58 lines on the three standard axioms.

**Certificate count at version 1.7, before the Grassmannian cells were checked again** (2026-11-28). `python3 -I gate/count_certified.py` on the version 1.7 tree gave the table under "Coverage of the tables": 1,081 of the 2,489 cells of `cells_scope.txt` have a certificate whose manifest sha256 matches the version 1.7 file and an `ok` line for each module, all seven code certificates match their words files, and the seven brackets have widths 2 * 10^-9 (6-3-17), 10^-10 (10-4-60, 10-5-56, 10-5-88, 12-3-79), 6/(11 * 10^10) (11-4-69) and 3/(13 * 10^10) (13-5-92).

**Grassmannian cells of version 1.7** (2026-12-08, first machine, three Lean processes). `gen/gen_cert.py` and `gen/gen_links.py` were run for all 1,666 Grassmannian cells of version 1.7. For 878 cells both generated files came out byte for byte as they were last checked, so their results stand. Both modules of the other 788 cells were checked: 788 of 788 cell modules and 788 of 788 link modules pass, in 38 minutes of wall time. `All.lean` and `AllLinks.lean`, each with 1,666 theorems, then compiled with no output. `python3 -I gate/count_certified.py` gave the table under "Coverage of the tables": 2,496 of the 2,497 cells of `cells_scope.txt` have a certificate whose manifest sha256 matches the version 1.7 file and an `ok` line for each module. `AllPoints.lean`, the comparator and `leanchecker` were not run again; the cell sampled in `Challenge/Cert/Cells.lean` (3-1-43) keeps its file and its value.

**Point cells of version 1.7** (2026-12-08 to 2026-12-11, the first machine and a 12-core x86-64 Linux machine with 62 GB of memory, Lean v4.35.0 and the same Mathlib on both). The run of 2026-11-18 to 2026-11-26 did not keep the compiled files of the modules it checked on its other two machines, and on the first machine some compiled files were older than their source, so 2,451 of the 5,909 point modules were checked again from the source files of that run (the sha256 of each source was compared with that run's before the check). 2,451 of 2,451 pass: 1,133 on the first machine and 1,441 on the second, 123 of them on both, in 208 hours of process time; the largest took 31.8 GB. Two checks on the first machine were stopped by a signal with no output; both modules passed on the second machine. Two modules compiled on both machines gave byte-identical .olean files, and every .olean copied from the second machine to the first has the same sha256 on both. `AllPoints.lean`, 11,818 theorems for 5,909 cells, then compiled on the first machine with no output (268 s, 8.5 GB). `python3 -I gate/count_certified.py` gave the table under "Coverage of the tables": 7,575 of 7,575 cells. The comparator and `leanchecker` were not run again.

**Constant-weight codes** (2026-12-08, a 12-core x86-64 Linux machine with 62 GB of memory, shared with other jobs, one Lean process at a time at nice 10). `gen/gen_codes.py` wrote the seven `CW_` cells from the files of `brouwer-cw/` and wrote the seven earlier code cells again byte for byte. `lake build` succeeded for each module of `Packing.lean`, one module at a time, and `lake env lean Audit.lean` printed 59 lines and `AuditCodes.lean` 18 lines, each on `propext`, `Classical.choice` and `Quot.sound`. The constant-weight cells built in 10 to 463 s with at most 6.9 to 8.5 GB (`codes_manifest.tsv`). Those times depend on the load from the other jobs. An earlier build of the same file took 273 s for A(27,8,12) >= 3387. Checked in one theorem instead of 5 blocks, that cell took 295 s and about 25 GB. On the same machine A_5(9,5) >= 905 took 172 s and 18.3 GB with `checkCode`. Each condition of `checkCW` was removed from its own copy of `CheckCW.lean` (the count, `1 <= d`, `n + 2 <= 2^s`, the digit check, the weight and the pairs), and in one more copy the pair test compared with d - 1. With each of these seven copies `TestCW.lean` failed to compile, and with an unchanged copy it compiled. The kernel rejected the planted failures of `gen/gen_codes.py --plant`: in A(30,12,9) >= 45 a repeated word, a swap that leaves two words at distance 10, a one moved past coordinate 30, the weight stated as 10 and the count stated as 46; in A(29,6,6) >= 1207 a swap that leaves two words at distance 4 (rejected in the theorem for the pairs between its two blocks); in A(27,8,12) >= 3387 a repeated word (rejected in the theorem for blocks 1 and 5). `gen/gen_challenge.py --check` reported that `Challenge/` matches a fresh run, and `lake build Challenge` succeeded. `lake comparator` judged the 66 theorems of `comparator.json`: Lean's kernel accepted (372 s), and `--paranoid` accepted with Lean's paranoid and default kernels, lean4lean (36,035 declarations), nanoda, con-leche and con-ron (36,038 declarations, `--verified`), 964 s. `bwrap` was not installed on that machine, so both runs used `--inadvisably-no-sandbox`. With `d ≤ hammingDist` changed to `d < hammingDist` in the challenge's `HasCWCode`, the comparator rejected: `Const does not match between challenge and target 'Packing.Code.HasCWCode'`. `gate/count_certified.py` reports that all 14 code certificates match their words files.

**Independent kernels** (2026-12-18 to 2026-12-21, the first machine, three Lean processes at most, Lean 4.35.0, summary in `gate/summaries/kernels_1.7.json`). The run checked commit `0c64fba`. `setup` ran with the script of that commit (sha256 `6597749b`). The first `run` failed in two steps: the dependency rebuild, because building whole libraries made 9 importGraph modules that the Mathlib cache does not hold (every compiled file that the cache does hold matched), and the export, which filled the disk. `run` and `plant` were then run in the same work directory with the script of this tree (sha256 `87ef3df4`), which rebuilds the cached modules by name and stops before an export with less than 16 GB free. Since `0c64fba` this tree has added `Heldout.lean`, `HeldoutCube10.lean`, `Vacuity.lean`, `AuditHeldout.lean` and their libraries in `lakefile.toml`; `comparator.json`, `lake-manifest.json` and the files that `Challenge` and `Solution` import are the same. The results:

- The built project held the 260 files of `lean/` at the commit (tree hash `d652434d`).
- A TCP connection from inside `unshare -n` failed with "Network is unreachable"; from outside it connected.
- The nine packages were at their manifest revisions with clean git trees. Their sources and compiled files (.olean, .olean.private, .olean.server, .ir) were the same in a project whose packages were fetched fresh (`lake exe cache get` into an empty cache directory, 9,031 files), in the project that was built, and in the packages that the earlier certificate runs on this machine built against.
- `Challenge` compiled against the fresh packages (534 s).
- batteries, Qq, aesop, plausible, importGraph and LeanSearchClient, rebuilt from source module by module, gave the same 1,572 compiled files as the cache (the four files of each of 393 modules) and no other file. Mathlib (about 25 to 30 process-hours on this machine) and ProofWidgets (its build fetches JavaScript) were not rebuilt; their compiled files are those of the cache.
- The source scan found none of its 23 patterns in 137 files.
- `leanchecker` and lean4lean (commit `b3ad4b3` of digama0/lean4lean) each replayed the 97 modules that `Challenge` and `Solution` import and that hold declarations, one module per process: 97 of 97 for each (5,762 s and 5,855 s of process time). `Challenge` and `Packing` hold only imports.
- `leanexport` wrote `Challenge` (6,258,915,778 bytes, sha256 `b7160a14169070b42e63f5f55954d07bf16d214e0c1c90b7494a08bb4b9ba9fe`) and `Solution` (6,457,937,951 bytes, sha256 `69fdd92441dfa53bac485927d83621f564104c18b45021315188b3825037b4ed`), each with its full import closure. The exports were not kept; these sizes and hashes identify them for a rerun at this commit.
- On the solution export, Lean's default kernel (32,020 s), its paranoid kernel (26,724 s), the lean4lean that comes with Lean 4.35.0 (713,077 declarations, 10,787 s), con-leche and con-ron (713,080 declarations each, `--verified`, 2,025 s and 1,075 s) accepted.
- `lake comparator`, in bubblewrap 0.12.0, from the two exports and with Lean's paranoid kernel, lean4lean, con-leche and con-ron as external kernels, accepted the 66 theorems of `comparator.json` (43,904 s).
- After the run, `git status` of the clone was empty, the 260 files of the built project had the hash they had before the build, and the package hashes had not changed.

The solution export holds 518,586 theorem, 184,553 definition, 7,020 inductive, 2,913 opaque, 4 axiom and 4 quotient records: 713,080, the count of con-leche and con-ron. lean4lean `b3ad4b3` adds the four quotient constants with one `quotDecl` (`Lean4Lean/Replay.lean`), which counts them as one declaration and gives 713,077. The source of the lean4lean that comes with Lean 4.35.0 was not read.

nanoda was not run. On this machine (62 GB) the out-of-memory guard stopped it twice in an earlier run, about 29 minutes into the solution export, before it gave a verdict. The con-leche and con-ron of Lean 4.35.0 have no `--compare` mode, so the statements are compared only by `lake comparator`.

35 planted failures, each in a scratch copy, were all rejected, and for each one the check named the planted change: one byte changed in `Mathlib/Order/Basic.lean` and, separately, in its .olean (the package comparison reported the Mathlib source and the Mathlib .olean files); each of the 23 scan patterns added to `Packing/Rankin.lean`; a newline added to `Packing/Rankin.lean` in the clone (`git status`) and in the built project (tree hash). In a copy of the built project, one number of the 3-1-43 certificate was raised by one (323661032736420221480759022972 to 323661032736420221480759022973) and the cell was built with `debug.skipKernelTC`, so that the elaborator did not check it. `leanchecker` and lean4lean rejected `Packing.Cert.Cells.C_3_1_43` on replay. On the export of that solution, Lean's default and paranoid kernels, lean4lean, con-leche and con-ron each rejected it with an application type mismatch in the 3-1-43 theorem, and `lake comparator` rejected it.

An earlier run, 2026-12-13 to 2026-12-15 at `6e04bda` with earlier revisions of the script, is recorded in this file and in `gate/summaries/kernels_1.7.json` at commit `0c64fba`.

**nanoda on the cell certificates** (2026-12-17 and 18, first machine, shared with other jobs, at most three Lean processes, summary in `gate/summaries/nanoda_1.7.json`, one line per module in `nanoda_results.tsv`). `gate/nanoda_build.sh` built nanoda_lib `7aa17cf6` with rustc 1.100.1 in the Docker image `rust@sha256:996ea1f6…` and lean4export `v4.35.0` (`5a9a355d`) with Lean 4.35.0; run a second time into an empty directory it gave the same two binaries, byte for byte (sha256 `27e2c371…` and `87f4fe98…`). The generators, run on the files of this tree, wrote every cell file again and left the lists and manifests unchanged. The cell modules were compiled from those files where needed: of the compiled files kept from the earlier runs, those of 788 Grassmannian cells were for the version 1.6 files and those of 77 more were older than their source, so both modules of these 865 cells were compiled again, and so were 37 of the sampled point modules; all 1,767 compiled with no output.

- Grassmannian cells: all 3,332 modules of the 1,666 cells (cell and link), in 17 batches of at most 100 MB of compiled files, three at a time. nanoda accepted all 17 exports (1,022,058 declarations, counting the core library once for each export). Exports took 1,321 s and nanoda 16,704 s of process time (Lean's own check of the same modules took 7.9 hours); the largest export was 479 MB, and no process used more than 4.0 GB. Wall time 94 minutes.
- Point tables: a sample of 68 of the 5,909 point modules, written by `nanoda_run.py sample 3 50 S,G,H4,H5,H6,U` (the three largest source files of each of the six tables and 50 others by the keyed hash), in 12 batches of at most 15 MB, three at a time. nanoda accepted all 12 exports. Exports took 564 s and nanoda 20,034 s, where Lean's check of the same modules took 14,570 s; at most 8.1 GB. The ratio to Lean's time varied by batch from 0.5 (`S_28_777` and `S_25_990`: 1,113 s against 2,186 s) to 2.8 (`S_12_902`, `S_13_828`, `S_13_861` and `S_12_989`: 3,681 s against 1,327 s).
- Control on `C_10_1_100` (k = 7849803090): the export as written was accepted (59,383 declarations, 84 s); with k * 10^6 nanoda stopped with `assertion failed: self.def_eq(u, v)`, exit code 101 (rejected); with k - 1 it was accepted. In a first run the weaker version used 1 in place of k, and nanoda stopped before checking with "Attempted to insert duplicate Expr", because the literal 1 is already in the export; the control uses k - 1 and checks that the value is new. Run again on 2026-12-18 with the two axiom versions: the moved theorem was accepted, and the proof by `sorryAx` was rejected with exit code 101 and `infer_const: declaration Packing.Cert.Cells.ok_10_1_100 depends on sorryAx which was not found in the environment`.
- Theorem presence (2026-12-18): the 17 Grassmannian and 12 point-sample batches above were exported again with the same lean4export and checked with `nanoda_run.py verify`, without nanoda. Every export had the same size in bytes as the export nanoda checked, and every theorem was found: 3,332 of 3,332 in the Grassmannian batches (one per module) and 166 of 166 in the point batches (one per module, several in an `S_` module). The control on `C_10_1_100` found its theorem in the export as written and reported it missing from a copy without its declaration; in a separate test, a two-module export (`G_6_49`, `H6_129`) passed, and a copy without the declaration of `ok_hsp6_129` was reported missing that theorem.

**Versions 1.8.0 to 1.9.1** (2026-12-26 and 27, the 12-core x86-64 Linux machine with 62 GB of memory of the point-cell record, shared with other jobs, three Lean processes at most at nice 10, Lean 4.35.0 and the Mathlib of `lake-manifest.json` from `lake exe cache get`). The run used a clean clone of this repository at `70c6a2a2` (version 1.9.1). `gen/gen_cert.py` and `gen/gen_links.py` wrote the files of all 1,666 Grassmannian cells of `cells_scope.txt`; for 754 cells both files differ from the last checked ones, because versions 1.8 and 1.9.1 replaced the data file (751 cells in version 1.8, 3 in version 1.9.1). `gen/gen_points.py` wrote the 211 point cells whose file version 1.9 replaced (62 hsp4, 146 scu, 3 Game of Sloanes), and `gen/gen_codes.py` wrote `N_4_10_7_108` from `brouwer-codes/N-4-10-7.txt` and `CW_27_8_8_780` from `brouwer-cw/27-8-8.txt`. The 13 library modules that the cells import compiled with `lean -o`, one process per module.

| Modules | Passed | Process time | Slowest | Most memory |
|---|---|---|---|---|
| Grassmannian cell modules (`C_`) | 754 of 754 | 6.0 h | 153 s | 7.9 GB |
| Grassmannian link modules (`L_`) | 754 of 754 | 2.5 h | 35 s | 1.7 GB |
| hsp4 (`H4_`) | 62 of 62 | 0.2 h | 26 s | 1.6 GB |
| scu (`U_`) | 146 of 146 | 2.9 h | 213 s | 10.2 GB |
| Game of Sloanes (`G_`) | 3 of 3 | 14 s | 6 s | 0.6 GB |
| `N_4_10_7_108`, `CW_27_8_8_780` | 2 of 2 | 45 s, 42 s | 45 s | 7.2 GB, 7.9 GB |

A module passes when `lean` exits with code 0 and prints nothing. The 1,721 modules took 14,273 s of wall time. Their result rows replace the rows of the earlier files in `cells_results.tsv`, `links_results.tsv` and `points_results.tsv` (process time in milliseconds, here whole seconds times 1000); for the four cells 8-1-51, 8-2-73, 9-1-70 and 10-1-73 the replaced rows had the module name without the `C_` prefix. `codes_manifest.tsv` holds the build time and memory of the two codes. `gen/gen_points.py` with no argument then wrote `AllPoints.lean` and `points_manifest.tsv` for the 5,909 point cells, and wrote the 211 point files again byte for byte.

Two planted failures were rejected: in a copy of `C_8_1_30` with k raised by one (8888903472 to 8888903473), and in a copy of `H4_65` with t raised by one (265313016776 to 265313016777), `decide` reported that the proposition is false. An unchanged copy of `C_8_1_30` in the same folder compiled with no output.

`python3 -I gate/count_certified.py` on the version 1.9.1 tree gave 7,575 of the 7,575 cells of `cells_scope.txt` and 14 of the 14 codes. `All.lean`, `AllLinks.lean`, `AllPoints.lean` and `Packing.Code.All` were not yet compiled against the files of this version when this record was written: the machine kept no compiled files of the cells that versions 1.8 to 1.9.1 left unchanged, so a run that compiles every module of the tree and then the four lists started on 2026-12-27.

**Versions 1.10.0 to 1.12.0** (2026-12-30, a 12-core Debian machine with 64 GB of memory, shared with other jobs, one module at a time at nice 10 and at most two Lean processes on the machine, Lean 4.35.0). The run used a clean clone of this repository at `95fba5d8` (version 1.12.0). `gen/gen_cert.py`, `gen/gen_links.py` and `gen/gen_points.py`, run with no argument, wrote the files of all 1,666 Grassmannian cells and all 5,909 point cells of `cells_scope.txt`. Compared with this tree's lists and manifests, only the rows of the 188 cells changed, the cells whose file versions 1.10 to 1.12 replaced. The checker modules `Check`, `CheckPoints`, `CheckBlocks` and `CheckLink` were not compiled again: their compiled files were copied from another checkout on the same machine whose sources are byte for byte the same.

| Modules | Passed | Process time | Slowest | Most memory |
|---|---|---|---|---|
| Grassmannian cell modules (`C_`) | 118 of 118 | 1.4 h | 107 s | 5.1 GB |
| Grassmannian link modules (`L_`) | 118 of 118 | 0.5 h | 28 s | 1.3 GB |
| hsp5 (`H5_`) | 69 of 69 | 0.3 h | 32 s | 1.8 GB |
| hsp4 (`H4_`) | 1 of 1 | 16 s | 16 s | 1.1 GB |

A module passes when `lean -o` exits with code 0 and prints nothing. The 306 modules took 8,192 s of process time and 8,255 s of wall time. In `All.lean`, `AllLinks.lean` and `AllPoints.lean` only numbers changed: the lower end k of the Grassmannian theorems, the threshold t of the two theorems of each point cell, and for hsp4 cell 217 the scale S of the coordinates (10^35 to 10^20).

Version 1.13.0 replaced the files of 12 of the 118 Grassmannian cells before these rows were added to this tree: 8-4-75, 8-4-78, 9-4-82, 9-4-90, 10-3-76, 10-4-78, 10-4-96, 11-3-61, 11-3-63, 12-3-72, 12-4-70 and 12-4-72. Their certificates of this run hold for the version 1.12 file only, so their rows were left out; the entry "Version 1.13.0" below certifies them for their version 1.13 file. The result rows (process time in milliseconds) of the other 176 cells replace the rows of the earlier files in `cells_results.tsv`, `links_results.tsv` and `points_results.tsv`, and their rows in the three lists and the three manifests are those of this run. Each of those 176 manifest rows records the sha256 that `cells.csv` of version 1.13.0 gives for the file.

`python3 -I gate/count_certified.py` on `8dd9cdb1` (version 1.13.0) with these rows added gave 7,529 of the 7,575 cells of `cells_scope.txt` and 14 of the 14 codes; on `8dd9cdb1` itself it gave 7,353. This run did not include planted failures. `All.lean`, `AllLinks.lean` and `AllPoints.lean` were not compiled against the files of this version when this record was written: compiling them needs the compiled files of every cell module, and this run compiled only the 306 modules above. The cell files of the other cells were generated again but not compared byte for byte with the last checked ones.

**Version 1.13.0** (2026-12-31, a 12-core Debian machine with 64 GB of memory, shared with other jobs, one module at a time at nice 19 and at most three Lean processes on the machine, Lean 4.35.0). The run used a clean clone of this repository at `8dd9cdb1` (version 1.13.0). The sha256 of each of the 46 data files equalled `cells.csv`. `gen/gen_cert.py` and `gen/gen_links.py`, run with no argument, wrote the files of all 1,666 Grassmannian cells of `cells_scope.txt`; `gen/gen_points.py` was not run, as version 1.13 replaced no point file. Their `All.lean`, `AllLinks.lean`, `cells_manifest.tsv` and `links_manifest.tsv` are byte for byte those of this tree, so the rows of the 106 Grassmannian cells of the entry above are also what the generators write from the version 1.13 files. The checker modules `Check`, `CheckPoints` and `CheckLink` were compiled in the clone from its own sources (3 of 3 passed).

| Modules | Passed | Process time | Slowest | Most memory |
|---|---|---|---|---|
| Grassmannian cell modules (`C_`) | 46 of 46 | 1,183 s | 77 s | 4.7 GB |
| Grassmannian link modules (`L_`) | 46 of 46 | 481 s | 21 s | 1.2 GB |

A module passes when `lean -o` exits with code 0 and prints nothing. The 92 modules took 1,663.5 s of process time, from 19:22 to 19:50 UTC. The result rows (process time in milliseconds) of the 46 cells replace their rows in `cells_results.tsv` and `links_results.tsv`, and their rows in `All.lean`, `AllLinks.lean` and the two manifests are those of this run. Each of the 46 `links_manifest.tsv` rows records the sha256 that `cells.csv` of version 1.13.0 gives for the file.

`python3 -I gate/count_certified.py` on the version 1.13.0 tree with these rows gave 7,575 of the 7,575 cells of `cells_scope.txt` and 14 of the 14 codes. Version 1.14.0 then replaced the files of 15 Grassmannian cells of `cells_scope.txt`, one of them (12-4-72) among these 46 (see "Version 1.14.0" below), and version 1.15.0 replaced the files of 38 more, 10 of them among these 46: 8-3-78, 8-4-78, 9-4-83, 10-4-96, 11-4-62, 12-4-64, 13-2-41, 13-2-50, 15-2-47 and 15-2-48 (see "Version 1.15.0" below). This run did not include planted failures. `All.lean` and `AllLinks.lean` were not compiled against the files of this version: this run compiled only the 3 checker modules and the 92 cell modules above.

**Version 1.14.0** (2027-01-01, the machine of the version 1.13.0 entry, shared with other jobs, one module at a time at nice 19 and at most three Lean processes on the machine, Lean 4.35.0). The run used a clean clone of this repository at `8b9db16a` (version 1.14.0). The sha256 of each of the 15 data files equalled `cells.csv`: 7-1-89, 7-2-65, 8-3-64, 8-3-67, 8-3-80, 9-4-88, 10-2-74, 10-3-70, 10-3-74, 10-4-51, 10-4-79, 10-4-80, 10-4-97, 12-4-67 and 12-4-72. `gen/gen_cert.py` and `gen/gen_links.py`, run with no argument, wrote the files of all 1,666 Grassmannian cells of `cells_scope.txt`; `gen/gen_points.py` was not run, as version 1.14 replaced no point file. Their `All.lean`, `AllLinks.lean`, `cells_manifest.tsv` and `links_manifest.tsv` are byte for byte those of this tree, so the rows of the other 1,651 Grassmannian cells are also what the generators write from the version 1.14 files. The checker modules `Check`, `CheckPoints` and `CheckLink` were compiled in the clone from its own sources (3 of 3 passed).

| Modules | Passed | Process time | Slowest | Most memory |
|---|---|---|---|---|
| Grassmannian cell modules (`C_`) | 15 of 15 | 377 s | 52 s | 4.7 GB |
| Grassmannian link modules (`L_`) | 15 of 15 | 153 s | 15 s | 1.2 GB |

A module passes when `lean -o` exits with code 0 and prints nothing. The 30 modules took 530.4 s of process time, from 04:02 to 04:11 UTC. The result rows (process time in milliseconds) of the 15 cells replace their rows in `cells_results.tsv` and `links_results.tsv`, and their rows in `All.lean`, `AllLinks.lean` and the two manifests are those of this run. Each of the 15 `links_manifest.tsv` rows records the sha256 that `cells.csv` of version 1.14.0 gives for the file.

`python3 -I gate/count_certified.py` on the version 1.14.0 tree with these rows gave 7,575 of the 7,575 cells of `cells_scope.txt` and 14 of the 14 codes; on `8b9db16a` it gave 7,560. Version 1.15.0 then replaced the files of 38 Grassmannian cells of `cells_scope.txt`, none of them among these 15 (see "Version 1.15.0" below). This run did not include planted failures. `All.lean` and `AllLinks.lean` were not compiled against the files of this version: this run compiled only the 3 checker modules and the 30 cell modules above.

**Version 1.15.0** (2027-01-02, the machine of the "Versions 1.10.0 to 1.12.0" entry, shared with other jobs, one module at a time at nice 10 and at most three Lean processes on the machine, Lean 4.35.0). The run used a clean clone of this repository at `eaaf83c2` (version 1.15.0). The sha256 of each of the 38 data files equalled `cells.csv`: 7-2-35, 7-2-43, 7-2-44, 7-2-49, 7-2-58, 8-2-61, 8-2-62, 8-3-78, 8-3-79, 8-4-78, 9-1-34, 9-2-39, 9-2-41, 9-2-48, 9-2-50, 9-2-52, 9-3-87, 9-3-97, 9-4-68, 9-4-73, 9-4-81, 9-4-83, 9-4-89, 10-2-76, 10-3-72, 10-4-77, 10-4-96, 10-4-98, 11-3-48, 11-3-71, 11-3-75, 11-4-62, 12-4-64, 12-4-73, 13-2-41, 13-2-50, 15-2-47 and 15-2-48. `gen/gen_cert.py` and `gen/gen_links.py`, run with no argument, wrote the files of all 1,666 Grassmannian cells of `cells_scope.txt`; `gen/gen_points.py` was not run, as version 1.15 replaced no point file. Their `All.lean`, `AllLinks.lean`, `cells_manifest.tsv` and `links_manifest.tsv` are byte for byte those of this tree, so the rows of the other 1,628 Grassmannian cells are also what the generators write from the version 1.15 files. The checker modules `Check`, `CheckPoints` and `CheckLink` were compiled in the clone from its own sources (3 of 3 passed).

| Modules | Passed | Process time | Slowest | Most memory |
|---|---|---|---|---|
| Grassmannian cell modules (`C_`) | 38 of 38 | 1,093 s | 86 s | 4.6 GB |
| Grassmannian link modules (`L_`) | 38 of 38 | 433 s | 25 s | 1.1 GB |

A module passes when `lean -o` exits with code 0 and prints nothing. The 76 modules took 1,526.2 s of process time, from 04:22 to 04:48 UTC. The result rows (process time in milliseconds) of the 38 cells replace their rows in `cells_results.tsv` and `links_results.tsv`, and their rows in `All.lean`, `AllLinks.lean` and the two manifests are those of this run. Each of the 38 `links_manifest.tsv` rows records the sha256 that `cells.csv` of version 1.15.0 gives for the file.

`python3 -I gate/count_certified.py` on this tree gives the table under "Coverage of the tables": 7,575 of the 7,575 cells of `cells_scope.txt` and 14 of the 14 codes; on `eaaf83c2` it gave 7,537. This run did not include planted failures. `All.lean` and `AllLinks.lean` were not compiled against the files of this version: this run compiled only the 3 checker modules and the 76 cell modules above.

## Notes on kernel speed

These measurements on cell 11-2-60 decided the shape of `Check.lean`.

- Recursion written with `List.rec` took 5.1 s. The same checker written with pattern matching took 11.8 s.
- Natural-number arithmetic took 5.1 s. Integer arithmetic took 18.5 s. The kernel evaluates `Nat.add`, `Nat.mul`, `Nat.div` and `Nat.sub` on literals natively and unfolds everything on `Int`, so signed entries are stored as a natural number minus an offset.
- A data literal with negative integers written as `-5` did not elaborate within the default heartbeat limit for 1,320 entries. Natural-number literals inside a structure elaborate in about one second.
- The data of a cell is a `noncomputable def`. For cell 15-2-60 the compiled file is 0.54 MB that way and 5.0 MB when Lean also generates code for the data.

## References

- R. A. Rankin, "The closest packing of spherical caps in n dimensions", Proc. Glasgow Math. Assoc. 2 (1955), 139-144.
- J. H. Conway, R. H. Hardin and N. J. A. Sloane, "Packing lines, planes, etc.: packings in Grassmannian spaces", Experimental Mathematics 5 (1996), 139-159.
- J. Schaer, "On the densest packing of spheres in a cube", Canad. Math. Bull. 9 (1966), 265-270.
- J. Schaer, "The densest packing of five spheres in a cube", Canad. Math. Bull. 9 (1966), 271-274.
- J. Schaer, "The densest packing of six spheres in a cube", Canad. Math. Bull. 9 (1966), 275-280.
- J. Schaer, "The densest packing of ten congruent spheres in a cube", in Intuitive Geometry (Szeged, 1991), Colloq. Math. Soc. János Bolyai 63, North-Holland (1994), 403-424.

The Lean files and the generators were written with AI coding assistants. The Lean kernel checks every proof.
