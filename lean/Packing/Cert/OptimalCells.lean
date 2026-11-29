/-
Cells of the Grassmannian table whose certified value meets the orthoplex bound to within
`10^-10`. For each, the best value is pinned to an interval of that width: the lower end is
the kernel-checked certificate of the record file, the upper end is the orthoplex bound.

Needs the cell files written by gen/gen_cert.py
(`python3 gen/gen_cert.py 10-4-60 10-5-56 10-5-88 11-4-69 12-3-79 13-5-92`).
-/
import Packing.Optimal
import Packing.Cert.Cells.C_10_4_60
import Packing.Cert.Cells.C_10_5_56
import Packing.Cert.Cells.C_10_5_88
import Packing.Cert.Cells.C_11_4_69
import Packing.Cert.Cells.C_12_3_79
import Packing.Cert.Cells.C_13_5_92

namespace Packing.Cert

/-- 60 subspaces of dimension 4 in `ℝ^10`: the best squared chordal distance lies in
`[23999999999 / 10^10, 12/5]`. Since `60 > 55 = 10·11/2`, the orthoplex bound applies. -/
theorem bracket_10_4_60 : GrassBracket 10 4 60 (23999999999 / 10 ^ 10) (12 / 5) := by
  have h := grassBracket_orthoplex (m := 10) (n := 4) (N := 60) (by norm_num) (by decide)
    (by simpa only [Nat.cast_ofNat] using hasPacking_of_check Cells.ok_10_4_60)
  norm_num at h ⊢
  exact h

/-- 56 subspaces of dimension 5 in `ℝ^10`: the best squared chordal distance lies in
`[24999999999 / 10^10, 5/2]`. Since `56 > 55 = 10·11/2`, the orthoplex bound applies. -/
theorem bracket_10_5_56 : GrassBracket 10 5 56 (24999999999 / 10 ^ 10) (5 / 2) := by
  have h := grassBracket_orthoplex (m := 10) (n := 5) (N := 56) (by norm_num) (by decide)
    (by simpa only [Nat.cast_ofNat] using hasPacking_of_check Cells.ok_10_5_56)
  norm_num at h ⊢
  exact h

/-- 88 subspaces of dimension 5 in `ℝ^10`: the best squared chordal distance lies in
`[24999999999 / 10^10, 5/2]`. Since `88 > 55 = 10·11/2`, the orthoplex bound applies. -/
theorem bracket_10_5_88 : GrassBracket 10 5 88 (24999999999 / 10 ^ 10) (5 / 2) := by
  have h := grassBracket_orthoplex (m := 10) (n := 5) (N := 88) (by norm_num) (by decide)
    (by simpa only [Nat.cast_ofNat] using hasPacking_of_check Cells.ok_10_5_88)
  norm_num at h ⊢
  exact h

/-- 69 subspaces of dimension 4 in `ℝ^11`: the best squared chordal distance lies in
`[25454545454 / 10^10, 28/11]`. Since `69 > 66 = 11·12/2`, the orthoplex bound applies. -/
theorem bracket_11_4_69 : GrassBracket 11 4 69 (25454545454 / 10 ^ 10) (28 / 11) := by
  have h := grassBracket_orthoplex (m := 11) (n := 4) (N := 69) (by norm_num) (by decide)
    (by simpa only [Nat.cast_ofNat] using hasPacking_of_check Cells.ok_11_4_69)
  norm_num at h ⊢
  exact h

/-- 79 subspaces of dimension 3 in `ℝ^12`: the best squared chordal distance lies in
`[22499999999 / 10^10, 9/4]`. Since `79 > 78 = 12·13/2`, the orthoplex bound applies. -/
theorem bracket_12_3_79 : GrassBracket 12 3 79 (22499999999 / 10 ^ 10) (9 / 4) := by
  have h := grassBracket_orthoplex (m := 12) (n := 3) (N := 79) (by norm_num) (by decide)
    (by simpa only [Nat.cast_ofNat] using hasPacking_of_check Cells.ok_12_3_79)
  norm_num at h ⊢
  exact h

/-- 92 subspaces of dimension 5 in `ℝ^13`: the best squared chordal distance lies in
`[30769230769 / 10^10, 40/13]`. Since `92 > 91 = 13·14/2`, the orthoplex bound applies. -/
theorem bracket_13_5_92 : GrassBracket 13 5 92 (30769230769 / 10 ^ 10) (40 / 13) := by
  have h := grassBracket_orthoplex (m := 13) (n := 5) (N := 92) (by norm_num) (by decide)
    (by simpa only [Nat.cast_ofNat] using hasPacking_of_check Cells.ok_13_5_92)
  norm_num at h ⊢
  exact h

/-- The best value for 60 four-dimensional subspaces of `ℝ^10` is within `10^-10` of `12/5`. -/
theorem grassOpt_10_4_60 :
    12 / 5 - 1 / 10 ^ 10 ≤ grassOpt 10 4 60 ∧ grassOpt 10 4 60 ≤ 12 / 5 := by
  obtain ⟨h1, h2⟩ := grassOpt_mem_of_bracket bracket_10_4_60
  exact ⟨by norm_num at h1 ⊢; linarith, h2⟩

/-- The best value for 56 five-dimensional subspaces of `ℝ^10` is within `10^-10` of `5/2`. -/
theorem grassOpt_10_5_56 :
    5 / 2 - 1 / 10 ^ 10 ≤ grassOpt 10 5 56 ∧ grassOpt 10 5 56 ≤ 5 / 2 := by
  obtain ⟨h1, h2⟩ := grassOpt_mem_of_bracket bracket_10_5_56
  exact ⟨by norm_num at h1 ⊢; linarith, h2⟩

/-- The best value for 88 five-dimensional subspaces of `ℝ^10` is within `10^-10` of `5/2`. -/
theorem grassOpt_10_5_88 :
    5 / 2 - 1 / 10 ^ 10 ≤ grassOpt 10 5 88 ∧ grassOpt 10 5 88 ≤ 5 / 2 := by
  obtain ⟨h1, h2⟩ := grassOpt_mem_of_bracket bracket_10_5_88
  exact ⟨by norm_num at h1 ⊢; linarith, h2⟩

/-- The best value for 69 four-dimensional subspaces of `ℝ^11` is within `6 / (11 · 10^10)` of
`28/11`. -/
theorem grassOpt_11_4_69 :
    28 / 11 - 6 / (11 * 10 ^ 10) ≤ grassOpt 11 4 69 ∧ grassOpt 11 4 69 ≤ 28 / 11 := by
  obtain ⟨h1, h2⟩ := grassOpt_mem_of_bracket bracket_11_4_69
  exact ⟨by norm_num at h1 ⊢; linarith, h2⟩

/-- The best value for 79 three-dimensional subspaces of `ℝ^12` is within `10^-10` of `9/4`. -/
theorem grassOpt_12_3_79 :
    9 / 4 - 1 / 10 ^ 10 ≤ grassOpt 12 3 79 ∧ grassOpt 12 3 79 ≤ 9 / 4 := by
  obtain ⟨h1, h2⟩ := grassOpt_mem_of_bracket bracket_12_3_79
  exact ⟨by norm_num at h1 ⊢; linarith, h2⟩

/-- The best value for 92 five-dimensional subspaces of `ℝ^13` is within `3 / (13 · 10^10)` of
`40/13`. -/
theorem grassOpt_13_5_92 :
    40 / 13 - 3 / (13 * 10 ^ 10) ≤ grassOpt 13 5 92 ∧ grassOpt 13 5 92 ≤ 40 / 13 := by
  obtain ⟨h1, h2⟩ := grassOpt_mem_of_bracket bracket_13_5_92
  exact ⟨by norm_num at h1 ⊢; linarith, h2⟩

end Packing.Cert
