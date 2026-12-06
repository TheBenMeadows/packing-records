# History

Corrections and withdrawals of claims, counts, certificates and verification runs on `main`, oldest first, each under the date of the commit that made it. Files that a later version replaces with a better file, and status changes that follow a keeper's later listing (`accepted`, `pending`, `not listed`), are recorded in `cells.csv` and the version sections of `README.md` and are not repeated here unless a commit corrects an earlier statement. Statements in the current prose that no commit has corrected yet are listed under `known_discrepancies` in `lean/formalization.yaml`.

No commit on `main` withdraws a Lean theorem. The Lean corrections below narrow the coverage the READMEs state.

## November 6, 2026

**Withdrawal of record status, 48 hsp4 cells** (`6c97f30`, merged in `964b32e`, pull request #3, version 1.2.1). Version 1.0 presented the 108 hsp4 files as improvements on the Packomania table. The public Moki & Julio collection (MANIFEST.csv of 2026-09-26, before this data set's first release) already held an equal or better radius for 48 of them: higher for 23, equal within 1e-10 for 13, less than 1e-7 below for 12. `README.md` gained a paragraph that lists the 48 and says they are not new records, and each of the 48 rows of `cells.csv` gained a note. The files stayed, because they still beat the Packomania table as read on 2026-10-31.

## November 13, 2026

**Withdrawal of 63 spherical-code files** (`b4a2dc5`, version 1.5). For each of 63 version 1.4 cells the spherical-codes test server rejected the upload, no later file of ours for the cell was accepted, and the server's live value was lower than ours by at least 3.6e-7. The 63 files were removed from `spherical-codes/` and from `cells.csv`.

## November 15, 2026

**Lean certificate coverage cut to the files version 1.5 kept** (`0066586`, merged in `abc1eed`, pull request #8). Version 1.5 replaced 1,837 of the data files the cell certificates had been generated from and removed 63 cells, so those certificates no longer held for the files in the tree. `lean/cells_scope.txt` was added with the 917 cells whose file was unchanged, the generators, lists, manifests and result files were cut down to those cells, and both READMEs stated the coverage. The other 5,912 cells of version 1.5 had no Lean certificate at that commit.

**Clean-clone run of the wrong tree** (`27c17ad`, merged in `d664326`, pull request #9). When the pinned commit already had `lean/`, `lean/gate/gate.py` copied the tree under test into `lean/lean`, so a clean-clone kernel built the pinned commit's tree instead. An earlier run of the nine-point kernel was affected. `gate.py` now copies the contents over `lean/`, and the run record in `lean/README.md` says that the earlier run built the tree of the merge commit.

## November 17, 2026

**Keeper status and counts, first round of the 2026-11-17 audit of version 1.5.0** (`905b820`, merged in `238da19`, pull request #12). Grassmannian cells 9-1-52, 11-1-80 and 12-1-88 were marked `accepted`, but Henry Cohn's table as read on 2026-11-07 and 2026-11-13 credits each to himself with a higher value (0.8563488903, 0.8634444826 and 0.8889385042 against ours 0.8513877508, 0.8566215176 and 0.8889014559). They became `not listed`, and the Grassmannian status counts changed from 86 accepted, 1572 pending, 0 not listed to 83, 1572 and 3. `README.md` had said that Cohn's table cites versions 1.0.0, 1.1 and 1.3 for all of their Grassmannian cells. It cites them for 1442 of 1486. `README.md` had said 87 of the 108 earlier hsp4 cells started from a posted Packomania configuration, where `cells.csv` marks 65. Three records in `floor/results_2026-11-10.jsonl` named their input by a local home path and now use the repository path. No coordinate file changed.

**README statements, second round of the same audit** (`6cbbcbb`, merged in `238da19`, pull request #12). `README.md` said every test-server rejection had the reason that the first N points of a larger code gave an equal or lower cosine. The replies give that reason for all 72 rejected version 1.3 files and 87 of the 207 rejected round-2 files, and the other 120 did not beat a record already on the server. The README now also states that `check/check_all.py` does not read the Moki & Julio collection, that `floor/polish.py` covers only the hsp4 and scu posted files, that the proven-optimal exclusion was not checked for 1216 batch files whose cell had no row in the 2026-11-07 read, that https://cohn.mit.edu/harmonic-optima returned 404 on 2026-11-17 (both the README and `tables/cohn_harmonic.tsv` now give the Wayback copy of 2024-06-04), and what the harmonic file headers record. No coordinate file, `cells.csv` value or table fact changed.

## November 28, 2026

**hsp4 credit count and the status of N = 98** (`b132a09`, merged in `2f38706`, pull request #16, version 1.7). `README.md` said the Packomania hsp4 table credits 79 of the hsp4 files, and the table read on 2026-11-28 credits 78. The one it does not credit is N = 98, which it lists with a lower radius than our file, credited to another reference. That row of `cells.csv` changed from `accepted` to `pending`.

**Lean certificate count for version 1.7** (`46ead52`, merged in `ef9e818`, pull request #17). `lean/README.md` said "a certificate for 2,489 of the 6,829 cells", a version 1.5 figure, and versions 1.6 and 1.7 had replaced the files of 1,408 of those cells. `lean/gate/count_certified.py` now counts the cells whose manifest sha256 matches the current data file and whose modules have `ok` lines: 1,081 of the 2,489 cells of `cells_scope.txt` (251 Grassmannian, 28 spherical codes, 52 Game of Sloanes, 511 hsp4, hsp5 and hsp6, 239 scu). The recertification run of 2026-11-18 to 2026-11-26 on the version 1.6 data is described as adding nothing to the count, because its scope, manifests and result tables are not in the repository and its lists were not compiled.
