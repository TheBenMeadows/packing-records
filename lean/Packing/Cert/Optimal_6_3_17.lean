/-
A cell of the Grassmannian table whose certified value lies within `2 · 10^-9` of the simplex
bound. The best value is pinned to an interval of that width: the lower end is the kernel-checked
certificate of the record file, the upper end is the simplex bound.

Needs the cell file written by gen/gen_cert.py (`python3 gen/gen_cert.py 6-3-17`).
-/
import Packing.Optimal
import Packing.Cert.Cells.C_6_3_17

namespace Packing.Cert

/-- 17 subspaces of dimension 3 in `ℝ^6`: the best squared chordal distance lies in
`[15937499980 / 10^10, 51/32]`. The top end is the simplex bound `3·3/6 · 17/16`. -/
theorem bracket_6_3_17 : GrassBracket 6 3 17 (15937499980 / 10 ^ 10) (51 / 32) := by
  have h := grassBracket_simplex (m := 6) (n := 3) (N := 17) (by norm_num) (by norm_num)
    (by simpa only [Nat.cast_ofNat] using hasPacking_of_check Cells.ok_6_3_17)
  norm_num at h ⊢
  exact h

/-- The best value for 17 three-dimensional subspaces of `ℝ^6` is within `2 · 10^-9` of `51/32`. -/
theorem grassOpt_6_3_17 :
    51 / 32 - 2 / 10 ^ 9 ≤ grassOpt 6 3 17 ∧ grassOpt 6 3 17 ≤ 51 / 32 := by
  obtain ⟨h1, h2⟩ := grassOpt_mem_of_bracket bracket_6_3_17
  exact ⟨by norm_num at h1 ⊢; linarith, h2⟩

end Packing.Cert
