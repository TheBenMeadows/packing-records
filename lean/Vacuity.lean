/-
The hypotheses of the headline statements can be met.

A theorem of the form "every configuration with these properties satisfies ..." says nothing if
no configuration has the properties. For each headline statement of `Heldout.lean` whose
hypotheses are not already met by a theorem of the library, this file exhibits a configuration
that meets them, stated against the held-out definitions.

Already met by the library (the definition states the existence, or another headline theorem
supplies it), so no new theorem is needed:

- `IsMaxMinDist N d`, `IsMaxRadius N r` and `IsUniqueMaxMinDist N d q` contain the existence of
  a configuration, so `isMaxMinDist_*`, `isMaxRadius_*`, `isUniqueMaxMinDist_*` and
  `isMaxMinDist_ten` are not vacuous. The arrangements are `oppositeCorners`, `three`, `four`,
  `five`, `six`, `eight` and `nine`.
- `isUniqueUpToIsometry_five` and `_six` are vacuous exactly when no arrangement is feasible;
  `isUniqueMaxMinDist_five` and `_six` give Schaer's arrangements, restated below as
  `isUniqueUpToIsometry_five_hyps` and `_six_hyps`.
- `maxRadius_of_maxMinDist` assumes `IsMaxMinDist N d` with `0 < d`, which
  `isMaxMinDist_two` gives (`maxRadius_of_maxMinDist_hyps`).
- `chordalSq_eq`, `chs_simplex`, `chs_orthoplex` and `chs_orthoplex_strict` assume projectors of
  rank `n`; `isProjector_projMatrix` gives one for every subspace (`exists_isProjector`).
- `grassOpt_mem_of_bracket` assumes a bracket; `grassBracket_simplex` makes one from a packing
  (`grassBracket_hyps`).
-/
import Heldout

open Module
open scoped InnerProductSpace

namespace Heldout.Vacuity

/-- The first standard basis vector of `ℝ^d`. -/
noncomputable def e1 {d : ℕ} (hd : 0 < d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, hd⟩ 1

theorem norm_e1 {d : ℕ} (hd : 0 < d) : ‖e1 hd‖ = 1 := by
  simp [e1]

theorem inner_e1 {d : ℕ} (hd : 0 < d) : ⟪e1 hd, e1 hd⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e1]
  norm_num

/-! ### Points on a sphere: `rankin_*`, `card_le_two_mul_finrank_of_mem` -/

/-- For `d ≥ 1`, `ρ ≥ 0` and every `N`, there are `N` points of `ℝ^d` with squared norm `ρ`.
With `N` chosen, this meets the hypotheses of `rankin_simplex` (`N ≥ 2`), `rankin_orthoplex`
(`N > d + 1`) and, with `ρ > 0`, `rankin_orthoplex_strict` (`N > 2d`). -/
theorem rankin_hyps {d : ℕ} (hd : 0 < d) {ρ : ℝ} (hρ : 0 ≤ ρ) (N : ℕ) :
    ∃ x : Fin N → EuclideanSpace ℝ (Fin d), (∀ i, ‖x i‖ ^ 2 = ρ) ∧
      Fintype.card (Fin N) = N ∧ finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
  refine ⟨fun _ => Real.sqrt ρ • e1 hd, fun _ => ?_, Fintype.card_fin N, finrank_euclideanSpace_fin⟩
  rw [norm_smul, norm_e1, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hρ]

/-- For `d ≥ 1` and every `N`, there are `N` unit vectors in `ℝ^d`: the hypotheses of
`rankin_simplex_unit` (`N ≥ 2`) and `rankin_orthoplex_unit` (`N > d + 1`). -/
theorem rankin_unit_hyps {d : ℕ} (hd : 0 < d) (N : ℕ) :
    ∃ x : Fin N → EuclideanSpace ℝ (Fin d), ∀ i, ‖x i‖ = 1 :=
  ⟨fun _ => e1 hd, fun _ => norm_e1 hd⟩

/-- The two vectors `1` and `-1` of `ℝ^1` are nonzero, lie in `⊤`, and have a nonpositive inner
product: the hypotheses of `card_le_two_mul_finrank_of_mem`, with equality `2 = 2 * 1` in its
conclusion. -/
theorem card_le_two_mul_finrank_of_mem_hyps :
    ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 1),
      (∀ i, x i ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1)))) ∧ (∀ i, x i ≠ 0) ∧
        (∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 0) ∧
        Fintype.card (Fin 2) = 2 * finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) := by
  have h0 : e1 Nat.one_pos ≠ 0 := fun h => by simpa [h] using norm_e1 Nat.one_pos
  refine ⟨![e1 Nat.one_pos, -e1 Nat.one_pos], fun _ => trivial, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact h0
    · exact neg_ne_zero.mpr h0
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [inner_neg_left, inner_neg_right]
  · simp [finrank_top]

/-! ### Subspaces and projectors: `chs_*`, `chordalSq_eq`, `subspaceChordalSq_span_frames` -/

/-- For `n ≤ m` there is a subspace of `ℝ^m` of dimension `n`: with a constant family, the
hypotheses of `chs_simplex_subspace`, `chs_orthoplex_subspace` and, for `0 < n < m`,
`chs_orthoplex_strict_subspace`. -/
theorem exists_subspace {m n : ℕ} (h : n ≤ m) :
    ∃ U : Submodule ℝ (EuclideanSpace ℝ (Fin m)), finrank ℝ U = n := by
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  refine ⟨Submodule.span ℝ (Set.range (b ∘ Fin.castLE h)), ?_⟩
  rw [finrank_span_eq_card (b.linearIndependent.comp _ (Fin.castLE_injective h))]
  exact Fintype.card_fin n

/-- For `n ≤ m` there is a projector of rank `n` on `ℝ^m`, from `isProjector_projMatrix`: with
a constant family, the hypotheses of `chordalSq_eq`, `chs_simplex`, `chs_orthoplex` and, for
`0 < n < m`, `chs_orthoplex_strict`. -/
theorem exists_isProjector {m n : ℕ} (h : n ≤ m) :
    ∃ P : Matrix (Fin m) (Fin m) ℝ, IsProjector P n := by
  obtain ⟨U, hU⟩ := exists_subspace h
  exact ⟨projMatrix U, hU ▸ isProjector_projMatrix U⟩

/-- The standard basis of `ℝ^m` is a family of pairwise orthogonal vectors with positive
squared norms: the hypotheses of `subspaceChordalSq_span_frames` with `w = w'`. -/
theorem span_frames_hyps (m : ℕ) :
    ∃ w : Fin m → EuclideanSpace ℝ (Fin m),
      (Pairwise fun a b => ⟪w a, w b⟫_ℝ = 0) ∧ ∀ a, 0 < ⟪w a, w a⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  refine ⟨b, b.orthonormal.2, fun a => ?_⟩
  rw [real_inner_self_eq_norm_sq, b.orthonormal.1 a]
  norm_num

/-! ### Codes, packings and brackets: `Optimal.lean` -/

/-- For `d ≥ 1` and every `N`, `HasSphericalCode d N 1` holds: the hypothesis of
`le_of_hasSphericalCode_simplex` (`N ≥ 2`), `nonneg_of_hasSphericalCode_orthoplex` (`N > d + 1`)
and `pos_of_hasSphericalCode_orthoplex_strict` (`N > 2d`). -/
theorem hasSphericalCode_one {d : ℕ} (hd : 0 < d) (N : ℕ) : HasSphericalCode d N 1 :=
  ⟨fun _ => e1 hd, fun _ => norm_e1 hd, fun _ _ _ => (inner_e1 hd).le⟩

/-- Two antipodal unit vectors of `ℝ^1`: `HasSphericalCode 1 2 (-1)`, where the bound
`-1/(N-1)` of `le_of_hasSphericalCode_simplex` is met with equality. -/
theorem hasSphericalCode_antipodal : HasSphericalCode 1 2 (-1) := by
  refine ⟨![e1 Nat.one_pos, -e1 Nat.one_pos], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [norm_e1]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [inner_neg_left, inner_neg_right, norm_e1]

/-- For `n ≤ m` and every `N`, `HasPacking m n N 0` holds (the same subspace `N` times): the
hypothesis of `le_of_hasPacking_simplex`, `le_of_hasPacking_orthoplex`,
`lt_of_hasPacking_orthoplex_strict`, `grassBracket_simplex` and `grassBracket_orthoplex`. -/
theorem hasPacking_zero {m n : ℕ} (h : n ≤ m) (N : ℕ) : HasPacking m n N 0 := by
  obtain ⟨U, hU⟩ := exists_subspace h
  exact ⟨fun _ => U, fun _ => hU, fun _ _ _ => by simp [subspaceChordalSq, chordalSq]⟩

/-- A bracket, from `grassBracket_simplex`: the hypothesis of `grassOpt_mem_of_bracket`. -/
theorem grassBracket_hyps {m n N : ℕ} (hm : 0 < m) (h : n ≤ m) (hN : 2 ≤ N) :
    GrassBracket m n N 0 ((n : ℝ) * (m - n) / m * ((N : ℝ) / ((N : ℝ) - 1))) :=
  grassBracket_simplex hm hN (hasPacking_zero h N)

/-! ### Checkers: every `*_of_check` and `spansPack_of_link`

Each configuration is one of the known-answer tests of `Packing/Cert/Test*.lean` and
`Packing/Code/TestCW.lean`, or as small. -/

/-- The lines through `(1, 0)` and `(1, 1)`: the hypothesis of `spansPack_of_check` and
`hasPacking_of_check`. -/
theorem check_hyps : ∃ c, Cert.check 2 1 2 4999999999 c = true :=
  ⟨[[⟨[11, 10], 10, 21, 1⟩], [⟨[11, 11], 10, 22, 2⟩]], by decide +kernel⟩

/-- The same two lines as frames and as file vectors, each frame vector equal to its file
vector: the hypotheses of `spansPack_of_link`. -/
theorem link_hyps : ∃ R c K, Cert.check 2 1 2 4999999999 c = true ∧
    Cert.checkLink 2 1 R c K = true :=
  ⟨[[⟨[11, 10], 10, 21, 1⟩], [⟨[11, 11], 10, 22, 2⟩]],
    [[⟨[11, 10], 10, 21, 1⟩], [⟨[11, 11], 10, 22, 2⟩]],
    [[⟨1, [(1, 0)]⟩], [⟨1, [(1, 0)]⟩]], by decide +kernel, by decide +kernel⟩

/-- `(1, 0)` and `(1, 1)`, cosine `1/√2`: the hypothesis of `sphericalData_of_check` and
`hasSphericalCode_of_check`. -/
theorem checkSph_hyps : ∃ c, Cert.checkSph 2 2 707106781187 c = true :=
  ⟨[⟨[11, 10], 10, 21, 1⟩, ⟨[11, 11], 10, 22, 2⟩], by decide +kernel⟩

/-- `(1, i)` and `(1, -i)`, coherence 0: the hypothesis of `coherenceData_of_check` and
`hasCoherence_of_check`. -/
theorem checkCoh_hyps : ∃ c, Cert.checkCoh 2 2 0 c = true :=
  ⟨[⟨⟨[11, 10], 10, 21, 1⟩, ⟨[10, 11], 10, 21, 1⟩⟩, ⟨⟨[11, 10], 10, 21, 1⟩, ⟨[10, 9], 10, 19, 1⟩⟩],
    by decide +kernel⟩

/-- Two discs of radius `1/2` in the unit disc: the hypothesis of `ballData_of_check` and
`hasBallPackingInBall_of_check`. -/
theorem checkBall_hyps : ∃ c, Cert.checkBall 2 2 500000000000 2 c = true :=
  ⟨[⟨[11, 10], 10, 21, 1⟩, ⟨[9, 10], 10, 19, 1⟩], by decide +kernel⟩

/-- Eight balls of radius `1/4` in the cube: the hypothesis of `cubeData_of_check` and
`hasBallPackingInCube_of_check`. -/
theorem checkCube_hyps : ∃ c, Cert.checkCube 8 250000000000 4 c = true :=
  ⟨[⟨[11, 11, 11], 10, 33, 3⟩, ⟨[11, 11, 9], 10, 31, 3⟩, ⟨[11, 9, 11], 10, 31, 3⟩,
    ⟨[11, 9, 9], 10, 29, 3⟩, ⟨[9, 11, 11], 10, 31, 3⟩, ⟨[9, 11, 9], 10, 29, 3⟩,
    ⟨[9, 9, 11], 10, 29, 3⟩, ⟨[9, 9, 9], 10, 27, 3⟩], by decide +kernel⟩

/-- `000` and `111`, binary of length 3 at distance 3: the hypotheses of
`hasMixedCode_of_check` (with `a = fun _ => 2`). -/
theorem hasMixedCode_of_check_hyps : ∃ (qs : List ℕ) (c : List (List ℕ)), qs.length = 3 ∧
    (∀ i : Fin 3, qs.getD i 0 = (fun _ => 2) i) ∧ Code.checkCode qs 3 2 c = true :=
  ⟨[2, 2, 2], [[0, 0, 0], [1, 1, 1]], rfl, fun i => by fin_cases i <;> rfl, by decide +kernel⟩

/-- The same code: the hypothesis of `hasCode_of_check` with `q = 2`, `n = 3`, `d = 3`,
`M = 2`. -/
theorem hasCode_of_check_hyps : ∃ c, Code.checkCode (List.replicate 3 2) 3 2 c = true :=
  ⟨[[0, 0, 0], [1, 1, 1]], by decide +kernel⟩

/-- `00` and `12`, one binary and one ternary coordinate: the hypothesis of
`hasBinTerCode_of_check` with `m = n = 1`, `d = 2`, `M = 2`. -/
theorem hasBinTerCode_of_check_hyps :
    ∃ c, Code.checkCode (List.replicate 1 2 ++ List.replicate 1 3) 2 2 c = true :=
  ⟨[[0, 0], [1, 2]], by decide +kernel⟩

/-- The six words of length 4 and weight 2: the hypothesis of `hasCWCode_of_check`. -/
theorem hasCWCode_of_check_hyps : ∃ c, Code.checkCW 3 4 2 2 6 c = true :=
  ⟨[9, 65, 513, 72, 520, 576], by decide +kernel⟩

/-! ### Points in a cube: restated from the library -/

/-- Schaer's five points, from `isUniqueMaxMinDist_five`: the hypothesis of
`isUniqueUpToIsometry_five` is met. -/
theorem isUniqueUpToIsometry_five_hyps : ∃ p : Fin 5 → Cube.Pt, (∀ i, Cube.InCube (p i)) ∧
    ∀ i j, i ≠ j → Real.sqrt 5 / 2 ≤ dist (p i) (p j) :=
  ⟨Cube5.five, Cube5.isUniqueMaxMinDist_five.1, Cube5.isUniqueMaxMinDist_five.2.1⟩

/-- Schaer's six points, from `isUniqueMaxMinDist_six`: the hypothesis of
`isUniqueUpToIsometry_six` is met. -/
theorem isUniqueUpToIsometry_six_hyps : ∃ p : Fin 6 → Cube.Pt, (∀ i, Cube.InCube (p i)) ∧
    ∀ i j, i ≠ j → 3 * Real.sqrt 2 / 4 ≤ dist (p i) (p j) :=
  ⟨Cube6.six, Cube6.isUniqueMaxMinDist_six.1, Cube6.isUniqueMaxMinDist_six.2.1⟩

/-- From `isMaxMinDist_two`: the hypotheses of `maxRadius_of_maxMinDist` are met. -/
theorem maxRadius_of_maxMinDist_hyps :
    0 < Real.sqrt 3 ∧ Cube.IsMaxMinDist 2 (Real.sqrt 3) :=
  ⟨Real.sqrt_pos.2 (by norm_num), Cube.isMaxMinDist_two⟩

end Heldout.Vacuity
