import Challenge.Obtuse
import Challenge.Cert.Sound
import Challenge.Cert.SoundPoints
open Module
open scoped InnerProductSpace
namespace Packing
theorem le_of_hasSphericalCode_simplex {d N : ℕ} {t : ℝ} (hN : 2 ≤ N)
    (h : HasSphericalCode d N t) : -1 / ((N : ℝ) - 1) ≤ t := by
  sorry

theorem nonneg_of_hasSphericalCode_orthoplex {d N : ℕ} {t : ℝ} (hN : d + 1 < N)
    (h : HasSphericalCode d N t) : 0 ≤ t := by
  sorry

theorem pos_of_hasSphericalCode_orthoplex_strict {d N : ℕ} {t : ℝ} (hN : 2 * d < N)
    (h : HasSphericalCode d N t) : 0 < t := by
  sorry

theorem le_of_hasPacking_simplex {m n N : ℕ} {t : ℝ} (hm : 0 < m) (hN : 2 ≤ N)
    (h : HasPacking m n N t) : t ≤ (n : ℝ) * (m - n) / m * ((N : ℝ) / ((N : ℝ) - 1)) := by
  sorry

theorem le_of_hasPacking_orthoplex {m n N : ℕ} {t : ℝ} (hm : 0 < m)
    (hN : (m + 1).choose 2 < N) (h : HasPacking m n N t) : t ≤ (n : ℝ) * (m - n) / m := by
  sorry

theorem lt_of_hasPacking_orthoplex_strict {m n N : ℕ} {t : ℝ} (hn : 0 < n) (hnm : n < m)
    (hN : 2 * ((m + 1).choose 2 - 1) < N) (h : HasPacking m n N t) :
    t < (n : ℝ) * (m - n) / m := by
  sorry

noncomputable def grassOpt (m n N : ℕ) : ℝ :=
  sSup {t | HasPacking m n N t}

/-- Some packing of `N` subspaces of dimension `n` in `ℝ^m` reaches `vlo`, and none exceeds `vhi`.
-/
def GrassBracket (m n N : ℕ) (vlo vhi : ℝ) : Prop :=
  HasPacking m n N vlo ∧ ∀ t, HasPacking m n N t → t ≤ vhi

/-- Under a bracket, the best value lies between its two ends. -/
theorem grassOpt_mem_of_bracket {m n N : ℕ} {vlo vhi : ℝ} (h : GrassBracket m n N vlo vhi) :
    vlo ≤ grassOpt m n N ∧ grassOpt m n N ≤ vhi := by
  sorry

theorem grassBracket_orthoplex {m n N : ℕ} {vlo : ℝ} (hm : 0 < m) (hN : (m + 1).choose 2 < N)
    (h : HasPacking m n N vlo) : GrassBracket m n N vlo ((n : ℝ) * (m - n) / m) := by
  sorry

theorem grassBracket_simplex {m n N : ℕ} {vlo : ℝ} (hm : 0 < m) (hN : 2 ≤ N)
    (h : HasPacking m n N vlo) :
    GrassBracket m n N vlo ((n : ℝ) * (m - n) / m * ((N : ℝ) / ((N : ℝ) - 1))) := by
  sorry

end Packing
