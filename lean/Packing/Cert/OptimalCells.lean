/-
Cells of the Grassmannian table whose certified value meets the orthoplex bound to within
`2 · 10^-10`. For each, the best value is pinned to an interval of that width: the lower end is
the kernel-checked certificate of the record file, the upper end is the orthoplex bound.

Needs the cell files written by gen/gen_cert.py (`python3 gen/gen_cert.py 10-5-56 12-3-79`).
-/
import Packing.Optimal
import Packing.Cert.Cells.C_10_5_56
import Packing.Cert.Cells.C_12_3_79

namespace Packing.Cert

/-- 56 subspaces of dimension 5 in `ℝ^10`: the best squared chordal distance lies in
`[24999999999 / 10^10, 5/2]`. Since `56 > 55 = 10·11/2`, the orthoplex bound applies. -/
theorem bracket_10_5_56 : GrassBracket 10 5 56 (24999999999 / 10 ^ 10) (5 / 2) := by
  have h := grassBracket_orthoplex (m := 10) (n := 5) (N := 56) (by norm_num) (by decide)
    (by simpa only [Nat.cast_ofNat] using hasPacking_of_check Cells.ok_10_5_56)
  norm_num at h ⊢
  exact h

/-- 79 subspaces of dimension 3 in `ℝ^12`: the best squared chordal distance lies in
`[22499999998 / 10^10, 9/4]`. Since `79 > 78 = 12·13/2`, the orthoplex bound applies. -/
theorem bracket_12_3_79 : GrassBracket 12 3 79 (22499999998 / 10 ^ 10) (9 / 4) := by
  have h := grassBracket_orthoplex (m := 12) (n := 3) (N := 79) (by norm_num) (by decide)
    (by simpa only [Nat.cast_ofNat] using hasPacking_of_check Cells.ok_12_3_79)
  norm_num at h ⊢
  exact h

/-- The best value for 56 five-dimensional subspaces of `ℝ^10` is within `10^-10` of `5/2`. -/
theorem grassOpt_10_5_56 :
    5 / 2 - 1 / 10 ^ 10 ≤ grassOpt 10 5 56 ∧ grassOpt 10 5 56 ≤ 5 / 2 := by
  obtain ⟨h1, h2⟩ := grassOpt_mem_of_bracket bracket_10_5_56
  exact ⟨by norm_num at h1 ⊢; linarith, h2⟩

/-- The best value for 79 three-dimensional subspaces of `ℝ^12` is within `2 · 10^-10` of `9/4`.
-/
theorem grassOpt_12_3_79 :
    9 / 4 - 2 / 10 ^ 10 ≤ grassOpt 12 3 79 ∧ grassOpt 12 3 79 ≤ 9 / 4 := by
  obtain ⟨h1, h2⟩ := grassOpt_mem_of_bracket bracket_12_3_79
  exact ⟨by norm_num at h1 ⊢; linarith, h2⟩

end Packing.Cert
