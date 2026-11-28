/-
Upper limits for the record tables. The simplex and orthoplex bounds, restated for the
predicates the certificates prove (`HasSphericalCode`, `HasPacking`): no configuration does better
than the bound. A cell whose certified value equals the bound, or lies within a stated gap of
it, then has its optimum pinned to that interval (`GrassBracket`, `grassOpt`).

References: R. A. Rankin, "The closest packing of spherical caps in n dimensions",
Proc. Glasgow Math. Assoc. 2 (1955), 139-144; J. H. Conway, R. H. Hardin and N. J. A. Sloane,
"Packing lines, planes, etc.: packings in Grassmannian spaces", Experiment. Math. 5 (1996),
139-159, Corollary 5.2.
-/
import Packing.Obtuse
import Packing.Cert.Sound
import Packing.Cert.SoundPoints

open Module
open scoped InnerProductSpace

namespace Packing

/-! ### Spherical codes -/

/-- For unit vectors, the inner product is `1 - ‖x - y‖² / 2`. -/
theorem inner_eq_one_sub_of_unit {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) : ⟪x, y⟫_ℝ = 1 - ‖x - y‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, hx, hy]; ring

/-- **Simplex bound for spherical codes.** If `N ≥ 2` unit vectors in `ℝ^d` have pairwise inner
products at most `t`, then `t ≥ -1/(N-1)`. -/
theorem le_of_hasSphericalCode_simplex {d N : ℕ} {t : ℝ} (hN : 2 ≤ N)
    (h : HasSphericalCode d N t) : -1 / ((N : ℝ) - 1) ≤ t := by
  obtain ⟨x, hx, hle⟩ := h
  obtain ⟨i, j, hij, hd⟩ := rankin_simplex_unit hN x hx
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have e := inner_eq_one_sub_of_unit (hx i) (hx j)
  have hij' := hle i j hij
  have key : -1 / ((N : ℝ) - 1) = 1 - 2 * (N : ℝ) / ((N : ℝ) - 1) / 2 := by
    field_simp
    ring
  rw [key]
  linarith

/-- **Orthoplex bound for spherical codes.** If more than `d + 1` unit vectors in `ℝ^d` have
pairwise inner products at most `t`, then `t ≥ 0`. -/
theorem nonneg_of_hasSphericalCode_orthoplex {d N : ℕ} {t : ℝ} (hN : d + 1 < N)
    (h : HasSphericalCode d N t) : 0 ≤ t := by
  obtain ⟨x, hx, hle⟩ := h
  obtain ⟨i, j, hij, hd⟩ := rankin_orthoplex_unit hN x hx
  have e := inner_eq_one_sub_of_unit (hx i) (hx j)
  have hij' := hle i j hij
  linarith

/-- **Orthoplex bound for spherical codes, strict part.** If more than `2d` unit vectors in `ℝ^d`
have pairwise inner products at most `t`, then `t > 0`. -/
theorem pos_of_hasSphericalCode_orthoplex_strict {d N : ℕ} {t : ℝ} (hN : 2 * d < N)
    (h : HasSphericalCode d N t) : 0 < t := by
  obtain ⟨x, hx, hle⟩ := h
  obtain ⟨i, j, hij, hd⟩ := rankin_orthoplex_strict x 1 one_pos
    (fun i => by rw [hx i]; norm_num) (by simpa [finrank_euclideanSpace_fin] using hN)
  have e := inner_eq_one_sub_of_unit (hx i) (hx j)
  have hij' := hle i j hij
  linarith

/-! ### Grassmannian packings -/

/-- **Simplex bound for Grassmannian packings.** If `N ≥ 2` subspaces of dimension `n` in `ℝ^m`
are pairwise at squared chordal distance at least `t`, then `t ≤ n(m-n)/m · N/(N-1)`. -/
theorem le_of_hasPacking_simplex {m n N : ℕ} {t : ℝ} (hm : 0 < m) (hN : 2 ≤ N)
    (h : HasPacking m n N t) : t ≤ (n : ℝ) * (m - n) / m * ((N : ℝ) / ((N : ℝ) - 1)) := by
  obtain ⟨U, hU, hle⟩ := h
  obtain ⟨i, j, hij, hb⟩ := chs_simplex_subspace hm n U hU (by simpa using hN)
  simp only [Fintype.card_fin] at hb
  exact (hle i j hij).trans hb

/-- **Orthoplex bound for Grassmannian packings.** If more than `m(m+1)/2` subspaces of
dimension `n` in `ℝ^m` are pairwise at squared chordal distance at least `t`, then
`t ≤ n(m-n)/m`. -/
theorem le_of_hasPacking_orthoplex {m n N : ℕ} {t : ℝ} (hm : 0 < m)
    (hN : (m + 1).choose 2 < N) (h : HasPacking m n N t) : t ≤ (n : ℝ) * (m - n) / m := by
  obtain ⟨U, hU, hle⟩ := h
  obtain ⟨i, j, hij, hb⟩ := chs_orthoplex_subspace hm n U hU (by simpa using hN)
  exact (hle i j hij).trans hb

/-- **Orthoplex bound for Grassmannian packings, strict part.** If more than `(m-1)(m+2)`
subspaces of dimension `n` in `ℝ^m`, with `0 < n < m`, are pairwise at squared chordal distance
at least `t`, then `t < n(m-n)/m`. -/
theorem lt_of_hasPacking_orthoplex_strict {m n N : ℕ} {t : ℝ} (hn : 0 < n) (hnm : n < m)
    (hN : 2 * ((m + 1).choose 2 - 1) < N) (h : HasPacking m n N t) :
    t < (n : ℝ) * (m - n) / m := by
  obtain ⟨U, hU, hle⟩ := h
  obtain ⟨i, j, hij, hb⟩ := chs_orthoplex_strict_subspace n hn hnm U hU (by simpa using hN)
  exact (hle i j hij).trans_lt hb

/-- The best squared chordal distance for `N` subspaces of dimension `n` in `ℝ^m`: the supremum
of the `t` for which `HasPacking m n N t` holds. -/
noncomputable def grassOpt (m n N : ℕ) : ℝ :=
  sSup {t | HasPacking m n N t}

/-- Some packing of `N` subspaces of dimension `n` in `ℝ^m` reaches `vlo`, and none exceeds `vhi`.
-/
def GrassBracket (m n N : ℕ) (vlo vhi : ℝ) : Prop :=
  HasPacking m n N vlo ∧ ∀ t, HasPacking m n N t → t ≤ vhi

/-- Under a bracket, the best value lies between its two ends. -/
theorem grassOpt_mem_of_bracket {m n N : ℕ} {vlo vhi : ℝ} (h : GrassBracket m n N vlo vhi) :
    vlo ≤ grassOpt m n N ∧ grassOpt m n N ≤ vhi :=
  ⟨le_csSup ⟨vhi, fun _ ht => h.2 _ ht⟩ h.1, csSup_le ⟨vlo, h.1⟩ h.2⟩

/-- A certified value above `m(m+1)/2` subspaces, with the orthoplex bound as the top end. -/
theorem grassBracket_orthoplex {m n N : ℕ} {vlo : ℝ} (hm : 0 < m) (hN : (m + 1).choose 2 < N)
    (h : HasPacking m n N vlo) : GrassBracket m n N vlo ((n : ℝ) * (m - n) / m) :=
  ⟨h, fun _ ht => le_of_hasPacking_orthoplex hm hN ht⟩

/-- A certified value for `N ≥ 2` subspaces, with the simplex bound as the top end. -/
theorem grassBracket_simplex {m n N : ℕ} {vlo : ℝ} (hm : 0 < m) (hN : 2 ≤ N)
    (h : HasPacking m n N vlo) :
    GrassBracket m n N vlo ((n : ℝ) * (m - n) / m * ((N : ℝ) / ((N : ℝ) - 1))) :=
  ⟨h, fun _ ht => le_of_hasPacking_simplex hm hN ht⟩

end Packing
