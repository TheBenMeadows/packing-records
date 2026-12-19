/-
A held-out copy of the headline statements and of every definition they mention, checked
against the library.

Each definition of `Packing` that a headline statement mentions is written out again below, as
text, under the namespace `Heldout` in place of `Packing`, and `X_same : @Packing.X = @Heldout.X`
is proved by `rfl`. Three checkers, `checkCoh`, `checkBall` and `checkCube`, are proved equal by
unfolding both sides and rewriting with the `X_same` of their parts, because the kernel took too
long to check `rfl` for them; the two structures of type `Prop`, `IsProjector` and `OkFrame`, are
declared again field by field and proved equal with `propext`. The three data structures `Vec`, `Coef` and
`CVec` cannot be declared again without making the checkers take a different type, so `Heldout`
uses the library's types (`export`) and `X_mk_same` fixes the names, order and types of their
fields; the source text of each is kept in a comment above it.

Each headline theorem, the 59 of `Audit.lean`, is then stated again against the held-out
definitions, as it reads in the library, and proved by applying the library's theorem, after
rewriting with `X_same` the hypotheses that are checker runs or projectors. Statements
and definitions were copied from the library at commit 0c64fba. If a definition of the library
changes, its `X_same` fails; if a theorem is weakened (a weaker conclusion or a stronger or extra
hypothesis), the `apply` or `exact` that proves its copy fails. Either way this file stops compiling.

Do not regenerate this file from the library: it is the copy the library is checked against.
When a statement or definition is changed on purpose, change it here by hand in the same commit.
`HeldoutCube10.lean` does the same for the ten-point theorem, and `Vacuity.lean` shows that the
hypotheses of the statements can be met.
-/
import Packing

/-! ### From `Packing/Rankin.lean` -/
section
open Finset Module
open scoped InnerProductSpace
namespace Heldout
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]
theorem rankin_simplex (x : ι → E) (ρ : ℝ) (hx : ∀ i, ‖x i‖ ^ 2 = ρ)
    (hN : 2 ≤ Fintype.card ι) :
    ∃ i j, i ≠ j ∧
      ‖x i - x j‖ ^ 2 ≤ 2 * ρ * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) := by
  apply Packing.rankin_simplex <;> assumption

theorem rankin_orthoplex [FiniteDimensional ℝ E] (x : ι → E) (ρ : ℝ)
    (hx : ∀ i, ‖x i‖ ^ 2 = ρ) (hN : finrank ℝ E + 1 < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ ‖x i - x j‖ ^ 2 ≤ 2 * ρ := by
  apply Packing.rankin_orthoplex <;> assumption

theorem rankin_simplex_unit {d N : ℕ} (hN : 2 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (hx : ∀ i, ‖x i‖ = 1) :
    ∃ i j, i ≠ j ∧ ‖x i - x j‖ ^ 2 ≤ 2 * (N : ℝ) / ((N : ℝ) - 1) := by
  apply Packing.rankin_simplex_unit <;> assumption

theorem rankin_orthoplex_unit {d N : ℕ} (hN : d + 1 < N) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (hx : ∀ i, ‖x i‖ = 1) :
    ∃ i j, i ≠ j ∧ ‖x i - x j‖ ^ 2 ≤ 2 := by
  apply Packing.rankin_orthoplex_unit <;> assumption

end Heldout
end

/-! ### From `Packing/Grassmannian.lean` -/
section
open Finset Module Matrix
open scoped InnerProductSpace
namespace Heldout
variable {m : ℕ}
structure IsProjector (P : Matrix (Fin m) (Fin m) ℝ) (n : ℕ) : Prop where
  symm : Pᵀ = P
  idem : P * P = P
  trace_eq : P.trace = n

theorem IsProjector_same : @Packing.IsProjector = @Heldout.IsProjector := by
  funext
  exact propext ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- The squared chordal distance between two subspaces given by their projectors:
half the squared Frobenius norm of `P - Q`. -/
noncomputable def chordalSq (P Q : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ((P - Q)ᵀ * (P - Q)).trace / 2

theorem chordalSq_same : @Packing.chordalSq = @Heldout.chordalSq := rfl

/-- For projectors of the same rank `n`, the squared chordal distance is `n - tr(PQ)`. -/
theorem chordalSq_eq {P Q : Matrix (Fin m) (Fin m) ℝ} {n : ℕ}
    (hP : IsProjector P n) (hQ : IsProjector Q n) :
    chordalSq P Q = n - (P * Q).trace := by
  rw [← IsProjector_same] at hP hQ
  apply Packing.chordalSq_eq <;> assumption

variable {ι : Type*} [Fintype ι]
theorem chs_simplex (hm : 0 < m) (n : ℕ) (P : ι → Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ i, IsProjector (P i) n) (hN : 2 ≤ Fintype.card ι) :
    ∃ i j, i ≠ j ∧ chordalSq (P i) (P j)
      ≤ (n : ℝ) * (m - n) / m * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) := by
  rw [← IsProjector_same] at hP
  apply Packing.chs_simplex <;> assumption

theorem chs_orthoplex (hm : 0 < m) (n : ℕ) (P : ι → Matrix (Fin m) (Fin m) ℝ)
    (hP : ∀ i, IsProjector (P i) n) (hN : (m + 1).choose 2 < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ chordalSq (P i) (P j) ≤ (n : ℝ) * (m - n) / m := by
  rw [← IsProjector_same] at hP
  apply Packing.chs_orthoplex <;> assumption

end Heldout
end

/-! ### From `Packing/Subspace.lean` -/
section
open Module Matrix
namespace Heldout
variable {m : ℕ}
noncomputable def projMatrix (U : Submodule ℝ (EuclideanSpace ℝ (Fin m))) :
    Matrix (Fin m) (Fin m) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm U.starProjection

theorem projMatrix_same : @Packing.projMatrix = @Heldout.projMatrix := rfl

theorem isProjector_projMatrix (U : Submodule ℝ (EuclideanSpace ℝ (Fin m))) :
    IsProjector (projMatrix U) (finrank ℝ U) := by
  rw [← IsProjector_same]
  exact Packing.isProjector_projMatrix U

noncomputable def subspaceChordalSq (U V : Submodule ℝ (EuclideanSpace ℝ (Fin m))) : ℝ :=
  chordalSq (projMatrix U) (projMatrix V)

theorem subspaceChordalSq_same : @Packing.subspaceChordalSq = @Heldout.subspaceChordalSq := rfl

variable {ι : Type*} [Fintype ι]
theorem chs_simplex_subspace (hm : 0 < m) (n : ℕ)
    (U : ι → Submodule ℝ (EuclideanSpace ℝ (Fin m))) (hU : ∀ i, finrank ℝ (U i) = n)
    (hN : 2 ≤ Fintype.card ι) :
    ∃ i j, i ≠ j ∧ subspaceChordalSq (U i) (U j)
      ≤ (n : ℝ) * (m - n) / m * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) := by
  apply Packing.chs_simplex_subspace <;> assumption

theorem chs_orthoplex_subspace (hm : 0 < m) (n : ℕ)
    (U : ι → Submodule ℝ (EuclideanSpace ℝ (Fin m))) (hU : ∀ i, finrank ℝ (U i) = n)
    (hN : (m + 1).choose 2 < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ subspaceChordalSq (U i) (U j) ≤ (n : ℝ) * (m - n) / m := by
  apply Packing.chs_orthoplex_subspace <;> assumption

end Heldout
end

/-! ### From `Packing/Obtuse.lean` -/
section
open Finset Module Matrix
open scoped InnerProductSpace
namespace Heldout
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]
theorem card_le_two_mul_finrank_of_mem (W : Submodule ℝ E) [FiniteDimensional ℝ W] (x : ι → E)
    (hW : ∀ i, x i ∈ W) (h0 : ∀ i, x i ≠ 0) (h : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 0) :
    Fintype.card ι ≤ 2 * finrank ℝ W := by
  apply Packing.card_le_two_mul_finrank_of_mem <;> assumption

theorem rankin_orthoplex_strict [FiniteDimensional ℝ E] (x : ι → E) (ρ : ℝ) (hρ : 0 < ρ)
    (hx : ∀ i, ‖x i‖ ^ 2 = ρ) (hN : 2 * finrank ℝ E < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ ‖x i - x j‖ ^ 2 < 2 * ρ := by
  apply Packing.rankin_orthoplex_strict <;> assumption

theorem chs_orthoplex_strict {m : ℕ} (n : ℕ) (hn : 0 < n) (hnm : n < m)
    (P : ι → Matrix (Fin m) (Fin m) ℝ) (hP : ∀ i, IsProjector (P i) n)
    (hN : 2 * ((m + 1).choose 2 - 1) < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ chordalSq (P i) (P j) < (n : ℝ) * (m - n) / m := by
  rw [← IsProjector_same] at hP
  apply Packing.chs_orthoplex_strict <;> assumption

theorem chs_orthoplex_strict_subspace {m : ℕ} (n : ℕ) (hn : 0 < n) (hnm : n < m)
    (U : ι → Submodule ℝ (EuclideanSpace ℝ (Fin m))) (hU : ∀ i, finrank ℝ (U i) = n)
    (hN : 2 * ((m + 1).choose 2 - 1) < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ subspaceChordalSq (U i) (U j) < (n : ℝ) * (m - n) / m := by
  apply Packing.chs_orthoplex_strict_subspace <;> assumption

end Heldout
end

/-! ### From `Packing/Frame.lean` -/
section
open Module Matrix
open scoped InnerProductSpace
namespace Heldout
variable {m : ℕ}
variable {p q : ℕ}
theorem subspaceChordalSq_span_frames (w : Fin p → EuclideanSpace ℝ (Fin m))
    (w' : Fin q → EuclideanSpace ℝ (Fin m))
    (horth : Pairwise fun a b => ⟪w a, w b⟫_ℝ = 0) (hpos : ∀ a, 0 < ⟪w a, w a⟫_ℝ)
    (horth' : Pairwise fun a b => ⟪w' a, w' b⟫_ℝ = 0) (hpos' : ∀ a, 0 < ⟪w' a, w' a⟫_ℝ) :
    subspaceChordalSq (Submodule.span ℝ (Set.range w)) (Submodule.span ℝ (Set.range w'))
      = ((p : ℝ) + q) / 2
        - ∑ a, ∑ b, ⟪w a, w' b⟫_ℝ ^ 2 / (⟪w a, w a⟫_ℝ * ⟪w' b, w' b⟫_ℝ) := by
  apply Packing.subspaceChordalSq_span_frames <;> assumption

end Heldout
end

/-! ### From `Packing/Cube.lean` -/
section
namespace Heldout.Cube
abbrev Pt := EuclideanSpace ℝ (Fin 3)

theorem Pt_same : @Packing.Cube.Pt = @Heldout.Cube.Pt := rfl

/-- `x` lies in the unit cube `[0,1]^3`. -/
def InCube (x : Pt) : Prop := ∀ c, 0 ≤ x c ∧ x c ≤ 1

theorem InCube_same : @Packing.Cube.InCube = @Heldout.Cube.InCube := rfl

/-- `d` is the largest minimum distance among `N` points of the unit cube: some `N` points are
pairwise at distance at least `d`, and any `N` points include two at distance at most `d`. -/
def IsMaxMinDist (N : ℕ) (d : ℝ) : Prop :=
  (∃ p : Fin N → Pt, (∀ i, InCube (p i)) ∧ ∀ i j, i ≠ j → d ≤ dist (p i) (p j)) ∧
    ∀ p : Fin N → Pt, (∀ i, InCube (p i)) → ∃ i j, i ≠ j ∧ dist (p i) (p j) ≤ d

theorem IsMaxMinDist_same : @Packing.Cube.IsMaxMinDist = @Heldout.Cube.IsMaxMinDist := rfl

/-! ### Distances -/

noncomputable def corner (v : Fin 3 → Bool) : Pt :=
  WithLp.toLp 2 fun c => if v c then 1 else 0

theorem corner_same : @Packing.Cube.corner = @Heldout.Cube.corner := rfl

noncomputable def centre : Pt := WithLp.toLp 2 fun _ => 1 / 2

theorem centre_same : @Packing.Cube.centre = @Heldout.Cube.centre := rfl

theorem isMaxMinDist_two : IsMaxMinDist 2 (Real.sqrt 3) := by
  exact Packing.Cube.isMaxMinDist_two

def evenCorner : Fin 4 → Fin 3 → Bool :=
  ![![false, false, false], ![true, true, false], ![true, false, true], ![false, true, true]]

theorem evenCorner_same : @Packing.Cube.evenCorner = @Heldout.Cube.evenCorner := rfl

theorem isMaxMinDist_four : IsMaxMinDist 4 (Real.sqrt 2) := by
  exact Packing.Cube.isMaxMinDist_four

theorem isMaxMinDist_three : IsMaxMinDist 3 (Real.sqrt 2) := by
  exact Packing.Cube.isMaxMinDist_three

theorem isMaxMinDist_nine : IsMaxMinDist 9 (Real.sqrt 3 / 2) := by
  exact Packing.Cube.isMaxMinDist_nine

theorem isMaxMinDist_eight : IsMaxMinDist 8 1 := by
  exact Packing.Cube.isMaxMinDist_eight

end Heldout.Cube
end

/-! ### From `Packing/CubeBalls.lean` -/
section
namespace Heldout.Cube
def IsBallPacking (N : ℕ) (r : ℝ) (c : Fin N → Pt) : Prop :=
  0 ≤ r ∧ (∀ i k, r ≤ c i k ∧ c i k ≤ 1 - r) ∧ ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)

theorem IsBallPacking_same : @Packing.Cube.IsBallPacking = @Heldout.Cube.IsBallPacking := rfl

/-- `r` is the largest radius of `N` equal balls packed in the unit cube. -/
def IsMaxRadius (N : ℕ) (r : ℝ) : Prop :=
  (∃ c, IsBallPacking N r c) ∧ ∀ r' c, IsBallPacking N r' c → r' ≤ r

theorem IsMaxRadius_same : @Packing.Cube.IsMaxRadius = @Heldout.Cube.IsMaxRadius := rfl

/-- The map `x ↦ a x + b` in each coordinate. -/
noncomputable def affine (a b : ℝ) (x : Pt) : Pt := WithLp.toLp 2 fun k => a * x k + b

theorem affine_same : @Packing.Cube.affine = @Heldout.Cube.affine := rfl

theorem maxRadius_of_maxMinDist {N : ℕ} {d : ℝ} (hd : 0 < d) (h : IsMaxMinDist N d) :
    IsMaxRadius N (d / (2 * (1 + d))) := by
  apply Packing.Cube.maxRadius_of_maxMinDist <;> assumption

theorem isMaxRadius_eight : IsMaxRadius 8 (1 / 4) := by
  exact Packing.Cube.isMaxRadius_eight

end Heldout.Cube
end

/-! ### From `Packing/CubeUnique.lean` -/
section
namespace Heldout.Cube
noncomputable def cubeSymm (v : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) (x : Pt) : Pt :=
  WithLp.toLp 2 fun c => if v c then 1 - x (σ c) else x (σ c)

theorem cubeSymm_same : @Packing.Cube.cubeSymm = @Heldout.Cube.cubeSymm := rfl

def IsUniqueUpToCubeSymm (N : ℕ) (d : ℝ) (q : Fin N → Pt) : Prop :=
  ∀ p : Fin N → Pt, (∀ i, InCube (p i)) → (∀ i j, i ≠ j → d ≤ dist (p i) (p j)) →
    ∃ (v : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) (e : Equiv.Perm (Fin N)),
      ∀ i, p i = cubeSymm v σ (q (e i))

theorem IsUniqueUpToCubeSymm_same :
    @Packing.Cube.IsUniqueUpToCubeSymm = @Heldout.Cube.IsUniqueUpToCubeSymm := rfl

/-- Every arrangement of `N` points of the unit cube with pairwise distances at least `d` is
the image of `q`, in some order, under an isometry of space. -/
def IsUniqueUpToIsometry (N : ℕ) (d : ℝ) (q : Fin N → Pt) : Prop :=
  ∀ p : Fin N → Pt, (∀ i, InCube (p i)) → (∀ i j, i ≠ j → d ≤ dist (p i) (p j)) →
    ∃ (f : Pt → Pt) (e : Equiv.Perm (Fin N)), Isometry f ∧ ∀ i, p i = f (q (e i))

theorem IsUniqueUpToIsometry_same :
    @Packing.Cube.IsUniqueUpToIsometry = @Heldout.Cube.IsUniqueUpToIsometry := rfl

def IsUniqueMaxMinDist (N : ℕ) (d : ℝ) (q : Fin N → Pt) : Prop :=
  (∀ i, InCube (q i)) ∧ (∀ i j, i ≠ j → d ≤ dist (q i) (q j)) ∧
    (∀ p : Fin N → Pt, (∀ i, InCube (p i)) → ∃ i j, i ≠ j ∧ dist (p i) (p j) ≤ d) ∧
    IsUniqueUpToCubeSymm N d q

theorem IsUniqueMaxMinDist_same :
    @Packing.Cube.IsUniqueMaxMinDist = @Heldout.Cube.IsUniqueMaxMinDist := rfl

noncomputable def oppositeCorners : Fin 2 → Pt := fun i => corner fun _ => decide (i = 1)

theorem oppositeCorners_same : @Packing.Cube.oppositeCorners = @Heldout.Cube.oppositeCorners := rfl

/-- The definitions are not vacuous: at `d = 0` two points of the cube can coincide, and then
they are not an image of two opposite corners. -/
theorem isUniqueMaxMinDist_two : IsUniqueMaxMinDist 2 (Real.sqrt 3) oppositeCorners := by
  exact Packing.Cube.isUniqueMaxMinDist_two

end Heldout.Cube
end

/-! ### From `Packing/CubeUniqueSmall.lean` -/
section
namespace Heldout.Cube
noncomputable def four : Fin 4 → Pt := fun i => corner (evenCorner i)

theorem four_same : @Packing.Cube.four = @Heldout.Cube.four := rfl

theorem isUniqueMaxMinDist_four : IsUniqueMaxMinDist 4 (Real.sqrt 2) four := by
  exact Packing.Cube.isUniqueMaxMinDist_four

noncomputable def three : Fin 3 → Pt := fun i => corner (evenCorner (Fin.castSucc i))

theorem three_same : @Packing.Cube.three = @Heldout.Cube.three := rfl

theorem isUniqueMaxMinDist_three : IsUniqueMaxMinDist 3 (Real.sqrt 2) three := by
  exact Packing.Cube.isUniqueMaxMinDist_three

end Heldout.Cube
end

/-! ### From `Packing/Cube8Unique.lean` -/
section
namespace Heldout.Cube8
open Heldout.Cube
noncomputable def eight : Fin 8 → Pt :=
  fun i => corner ((Fintype.equivOfCardEq (by simp) : Fin 8 ≃ (Fin 3 → Bool)) i)

theorem eight_same : @Packing.Cube8.eight = @Heldout.Cube8.eight := rfl

theorem isUniqueMaxMinDist_eight : IsUniqueMaxMinDist 8 1 eight := by
  exact Packing.Cube8.isUniqueMaxMinDist_eight

end Heldout.Cube8
end

/-! ### From `Packing/Cube9Unique.lean` -/
section
namespace Heldout.Cube9
open Heldout.Cube
noncomputable def idx : Fin 8 ≃ (Fin 3 → Bool) := Fintype.equivOfCardEq (by simp)

theorem idx_same : @Packing.Cube9.idx = @Heldout.Cube9.idx := rfl

/-- The centre and the eight corners of the cube. -/
noncomputable def nine : Fin 9 → Pt := Fin.cases centre fun i => corner (idx i)

theorem nine_same : @Packing.Cube9.nine = @Heldout.Cube9.nine := rfl

theorem isUniqueMaxMinDist_nine : IsUniqueMaxMinDist 9 (Real.sqrt 3 / 2) nine := by
  exact Packing.Cube9.isUniqueMaxMinDist_nine

end Heldout.Cube9
end

/-! ### From `Packing/Cube5.lean` -/
section
namespace Heldout.Cube5
open Heldout.Cube
noncomputable def five : Fin 5 → Pt := fun i =>
  WithLp.toLp 2 (![![0, 0, 0], ![1, 1, 1], ![0, 1 / 2, 1], ![1 / 2, 1, 0], ![1, 0, 1 / 2]] i)

theorem five_same : @Packing.Cube5.five = @Heldout.Cube5.five := rfl

theorem isMaxMinDist_five : IsMaxMinDist 5 (Real.sqrt 5 / 2) := by
  exact Packing.Cube5.isMaxMinDist_five

theorem isMaxRadius_five : IsMaxRadius 5 ((5 - 2 * Real.sqrt 5) / 2) := by
  exact Packing.Cube5.isMaxRadius_five

end Heldout.Cube5
end

/-! ### From `Packing/Cube5Unique.lean` -/
section
namespace Heldout.Cube5
open Heldout.Cube
theorem isUniqueMaxMinDist_five : IsUniqueMaxMinDist 5 (Real.sqrt 5 / 2) five := by
  exact Packing.Cube5.isUniqueMaxMinDist_five

theorem isUniqueUpToIsometry_five : IsUniqueUpToIsometry 5 (Real.sqrt 5 / 2) five := by
  exact Packing.Cube5.isUniqueUpToIsometry_five

end Heldout.Cube5
end

/-! ### From `Packing/Cube6.lean` -/
section
namespace Heldout.Cube6
open Heldout.Cube
noncomputable def six : Fin 6 → Pt := fun i =>
  WithLp.toLp 2 (![![3 / 4, 0, 0], ![0, 3 / 4, 0], ![0, 0, 3 / 4], ![1 / 4, 1, 1], ![1, 1 / 4, 1],
    ![1, 1, 1 / 4]] i)

theorem six_same : @Packing.Cube6.six = @Heldout.Cube6.six := rfl

theorem isMaxMinDist_six : IsMaxMinDist 6 (3 * Real.sqrt 2 / 4) := by
  exact Packing.Cube6.isMaxMinDist_six

theorem isMaxRadius_six : IsMaxRadius 6 ((9 - 6 * Real.sqrt 2) / 2) := by
  exact Packing.Cube6.isMaxRadius_six

end Heldout.Cube6
end

/-! ### From `Packing/Cube6Unique.lean` -/
section
namespace Heldout.Cube6
open Heldout.Cube
theorem isUniqueMaxMinDist_six : IsUniqueMaxMinDist 6 (3 * Real.sqrt 2 / 4) six := by
  exact Packing.Cube6.isUniqueMaxMinDist_six

theorem isUniqueUpToIsometry_six : IsUniqueUpToIsometry 6 (3 * Real.sqrt 2 / 4) six := by
  exact Packing.Cube6.isUniqueUpToIsometry_six

end Heldout.Cube6
end

/-! ### From `Packing/Cert/Check.lean` -/
section
namespace Heldout.Cert
/- Verbatim in the source:
structure Vec where
  e : List Nat
  off : Nat
  sum : Nat
  nsq : Nat
-/
export Packing.Cert (Vec)

/-- The fields of `Packing.Cert.Vec`: names, order and types. -/
theorem Vec_mk_same :
    @Packing.Cert.Vec.mk = fun (e : List Nat) (off : Nat) (sum : Nat) (nsq : Nat) =>
      ({ e := e, off := off, sum := sum, nsq := nsq } : Packing.Cert.Vec) := rfl

/-- A frame: the vectors spanning one subspace. -/
abbrev Frame := List Vec

theorem Frame_same : @Packing.Cert.Frame = @Heldout.Cert.Frame := rfl

/-- `∑ i, xs i * ys i`. -/
noncomputable def dotN (xs : List Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun a _ ih ys =>
      List.rec (motive := fun _ => Nat) 0 (fun b bs _ => Nat.add (Nat.mul a b) (ih bs)) ys) xs

theorem dotN_same : @Packing.Cert.dotN = @Heldout.Cert.dotN := rfl

/-- `∑ a ∈ l, f a`. -/
noncomputable def sumMap {α : Type} (f : α → Nat) (l : List α) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (f a) ih) l

theorem sumMap_same : @Packing.Cert.sumMap = @Heldout.Cert.sumMap := rfl

/-- Boolean conjunction that does not look at `b` when `a` is `false`. -/
noncomputable def andB (a b : Bool) : Bool := Bool.rec false b a

theorem andB_same : @Packing.Cert.andB = @Heldout.Cert.andB := rfl

/-- `f` holds for every member of `l`. -/
noncomputable def allB {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => andB (f a) ih) l

theorem allB_same : @Packing.Cert.allB = @Heldout.Cert.allB := rfl

/-- `r a b` holds whenever `a` comes before `b` in `l`. -/
noncomputable def pairwiseB {α : Type} (r : α → α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a rest ih => andB (allB (r a) rest) ih) l

theorem pairwiseB_same : @Packing.Cert.pairwiseB = @Heldout.Cert.pairwiseB := rfl

/-- With `dotY`, the dot product of the vectors meant by `u` and `v` is `dotX - dotY`. -/
noncomputable def dotX (m : Nat) (u v : Vec) : Nat :=
  Nat.add (dotN u.e v.e) (Nat.mul m (Nat.mul u.off v.off))

theorem dotX_same : @Packing.Cert.dotX = @Heldout.Cert.dotX := rfl

noncomputable def dotY (u v : Vec) : Nat :=
  Nat.add (Nat.mul v.off u.sum) (Nat.mul u.off v.sum)

theorem dotY_same : @Packing.Cert.dotY = @Heldout.Cert.dotY := rfl

/-- The absolute value of the dot product of the vectors meant by `u` and `v`. -/
noncomputable def absDot (m : Nat) (u v : Vec) : Nat :=
  Nat.add (Nat.sub (dotX m u v) (dotY u v)) (Nat.sub (dotY u v) (dotX m u v))

theorem absDot_same : @Packing.Cert.absDot = @Heldout.Cert.absDot := rfl

/-- `v` has `m` entries, its stored sum and squared norm are correct, and it is not zero. -/
noncomputable def okVec (m : Nat) (v : Vec) : Bool :=
  andB (Nat.beq (sumMap (fun _ => 1) v.e) m)
    (andB (Nat.beq (sumMap (fun x => x) v.e) v.sum)
      (andB (Nat.beq (Nat.add v.nsq (dotY v v)) (dotX m v v)) (Nat.ble 1 v.nsq)))

theorem okVec_same : @Packing.Cert.okVec = @Heldout.Cert.okVec := rfl

/-- `F` holds `n` pairwise orthogonal nonzero vectors of `ℤ^m`. -/
noncomputable def okFrame (m n : Nat) (F : Frame) : Bool :=
  andB (Nat.beq (sumMap (fun _ => 1) F) n)
    (andB (allB (okVec m) F) (pairwiseB (fun u v => Nat.beq (dotX m u v) (dotY u v)) F))

theorem okFrame_same : @Packing.Cert.okFrame = @Heldout.Cert.okFrame := rfl

/-- An integer upper bound for `D · (u·v)² / (|u|² |v|²)`. -/
noncomputable def term (m D : Nat) (u v : Vec) : Nat :=
  Nat.add (Nat.div (Nat.mul (Nat.mul (absDot m u v) (absDot m u v)) D) (Nat.mul u.nsq v.nsq)) 1

theorem term_same : @Packing.Cert.term = @Heldout.Cert.term := rfl

/-- An integer upper bound for `D · tr(P_F P_G)`, where `P_F` and `P_G` are the orthogonal
projectors onto the spans of `F` and `G`. -/
noncomputable def pairSum (m D : Nat) (F G : Frame) : Nat :=
  sumMap (fun u => sumMap (fun v => term m D u v) G) F

theorem pairSum_same : @Packing.Cert.pairSum = @Heldout.Cert.pairSum := rfl

/-- `c` holds `N` frames of `n` pairwise orthogonal nonzero vectors of `ℤ^m`, and the spans of
every two frames are at squared chordal distance at least `k / 10^10`. -/
noncomputable def check (m n N k : Nat) (c : List Frame) : Bool :=
  andB (Nat.beq (sumMap (fun _ => 1) c) N)
    (andB (Nat.ble k (Nat.mul n (Nat.pow 10 10)))
      (andB (allB (okFrame m n) c)
        (pairwiseB (fun F G => Nat.ble (pairSum m (Nat.pow 10 40) F G)
          (Nat.mul (Nat.sub (Nat.mul n (Nat.pow 10 10)) k) (Nat.pow 10 30))) c)))

theorem check_same : @Packing.Cert.check = @Heldout.Cert.check := rfl

end Heldout.Cert
end

/-! ### From `Packing/Cert/CheckPoints.lean` -/
section
namespace Heldout.Cert
noncomputable def orB (a b : Bool) : Bool := Bool.rec b true a

theorem orB_same : @Packing.Cert.orB = @Heldout.Cert.orB := rfl

/-- `|a - b|` for natural numbers. -/
noncomputable def absSub (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)

theorem absSub_same : @Packing.Cert.absSub = @Heldout.Cert.absSub := rfl

/-- `v` has `m` entries and its stored sum and squared norm are correct. The vector may be
zero. -/
noncomputable def okVec0 (m : Nat) (v : Vec) : Bool :=
  andB (Nat.beq (sumMap (fun _ => 1) v.e) m)
    (andB (Nat.beq (sumMap (fun x => x) v.e) v.sum)
      (Nat.beq (Nat.add v.nsq (dotY v v)) (dotX m v v)))

theorem okVec0_same : @Packing.Cert.okVec0 = @Heldout.Cert.okVec0 := rfl

/-! ### Spherical codes -/

/-- The cosine of the angle between the vectors meant by `u` and `v` is at most `t / q`, given
as `t2 = t^2` and `q2 = q^2`: the dot product is not positive, or its square times `q2` is at
most `t2 |u|² |v|²`. -/
noncomputable def cosB (m t2 q2 : Nat) (u v : Vec) : Bool :=
  orB (Nat.ble (dotX m u v) (dotY u v))
    (Nat.ble (Nat.mul (Nat.mul (absDot m u v) (absDot m u v)) q2)
      (Nat.mul t2 (Nat.mul u.nsq v.nsq)))

theorem cosB_same : @Packing.Cert.cosB = @Heldout.Cert.cosB := rfl

/-- `c` holds `N` nonzero vectors of `ℤ^m` whose pairwise cosines are at most `t / 10^12`. -/
noncomputable def checkSph (m N t : Nat) (c : List Vec) : Bool :=
  andB (Nat.beq (sumMap (fun _ => 1) c) N)
    (andB (allB (okVec m) c)
      (pairwiseB (cosB m (Nat.mul t t) (Nat.pow 10 24)) c))

theorem checkSph_same : @Packing.Cert.checkSph = @Heldout.Cert.checkSph := rfl

/-! ### Complex line packings -/

/- Verbatim in the source:
/-- A vector of `ℤ[i]^m`: real parts and imaginary parts. -/
structure CVec where
  re : Vec
  im : Vec
-/
export Packing.Cert (CVec)

/-- The fields of `Packing.Cert.CVec`: names, order and types. -/
theorem CVec_mk_same :
    @Packing.Cert.CVec.mk = fun (re : Vec) (im : Vec) =>
      ({ re := re, im := im } : Packing.Cert.CVec) := rfl

/-- The squared norm of a complex vector. -/
noncomputable def cnsq (u : CVec) : Nat := Nat.add u.re.nsq u.im.nsq

theorem cnsq_same : @Packing.Cert.cnsq = @Heldout.Cert.cnsq := rfl

/-- Both parts have `m` entries with correct stored sums and norms, and the vector is not zero. -/
noncomputable def okCVec (m : Nat) (u : CVec) : Bool :=
  andB (okVec0 m u.re) (andB (okVec0 m u.im) (Nat.ble 1 (cnsq u)))

theorem okCVec_same : @Packing.Cert.okCVec = @Heldout.Cert.okCVec := rfl

/-- The absolute value of the real part of the Hermitian product of `u` and `v`. -/
noncomputable def absRe (m : Nat) (u v : CVec) : Nat :=
  absSub (Nat.add (dotX m u.re v.re) (dotX m u.im v.im))
    (Nat.add (dotY u.re v.re) (dotY u.im v.im))

theorem absRe_same : @Packing.Cert.absRe = @Heldout.Cert.absRe := rfl

/-- The absolute value of the imaginary part of the Hermitian product of `u` and `v`. -/
noncomputable def absIm (m : Nat) (u v : CVec) : Nat :=
  absSub (Nat.add (dotX m u.re v.im) (dotY u.im v.re))
    (Nat.add (dotY u.re v.im) (dotX m u.im v.re))

theorem absIm_same : @Packing.Cert.absIm = @Heldout.Cert.absIm := rfl

/-- `|<u, v>|² q2 ≤ t2 |u|² |v|²`. -/
noncomputable def cohB (m t2 q2 : Nat) (u v : CVec) : Bool :=
  Nat.ble
    (Nat.mul (Nat.add (Nat.mul (absRe m u v) (absRe m u v)) (Nat.mul (absIm m u v) (absIm m u v)))
      q2)
    (Nat.mul t2 (Nat.mul (cnsq u) (cnsq v)))

theorem cohB_same : @Packing.Cert.cohB = @Heldout.Cert.cohB := rfl

/-- `c` holds `N` nonzero vectors of `ℤ[i]^m` whose pairwise normalized Hermitian products have
absolute value at most `t / 10^12`. -/
noncomputable def checkCoh (m N t : Nat) (c : List CVec) : Bool :=
  andB (Nat.beq (sumMap (fun _ => 1) c) N)
    (andB (allB (okCVec m) c)
      (pairwiseB (cohB m (Nat.mul t t) (Nat.pow 10 24)) c))

theorem checkCoh_same : @Packing.Cert.checkCoh = @Heldout.Cert.checkCoh := by
  funext
  rw [Packing.Cert.checkCoh, Heldout.Cert.checkCoh, andB_same, sumMap_same, allB_same, okCVec_same,
    pairwiseB_same, cohB_same]

/-! ### Balls in the unit ball and in the unit cube -/

/-- `|u - v|² q2 ≥ c`, written without subtraction:
`(|u|² + |v|² + 2 dotY) q2 ≥ c + 2 dotX q2`. -/
noncomputable def farB (m q2 c : Nat) (u v : Vec) : Bool :=
  Nat.ble (Nat.add c (Nat.mul (Nat.mul 2 (dotX m u v)) q2))
    (Nat.mul (Nat.add (Nat.add u.nsq v.nsq) (Nat.mul 2 (dotY u v))) q2)

theorem farB_same : @Packing.Cert.farB = @Heldout.Cert.farB := rfl

/-- `c` holds `N` points of `ℤ^m` which, divided by `S`, are the centres of balls of radius
`t / 10^12` inside the unit ball with pairwise disjoint interiors: every norm is at most
`(1 - t/10^12) S` and every two points are at distance at least `2 (t/10^12) S`. -/
noncomputable def checkBall (m N t S : Nat) (c : List Vec) : Bool :=
  andB (Nat.beq (sumMap (fun _ => 1) c) N)
    (andB (Nat.ble 1 S)
      (andB (Nat.ble t (Nat.pow 10 12))
        (andB (allB (okVec0 m) c)
          (andB
            (allB (fun v => Nat.ble (Nat.mul v.nsq (Nat.pow 10 24))
              (Nat.mul (Nat.mul (Nat.sub (Nat.pow 10 12) t) (Nat.sub (Nat.pow 10 12) t))
                (Nat.mul S S))) c)
            (pairwiseB (farB m (Nat.pow 10 24) (Nat.mul (Nat.mul 4 (Nat.mul t t)) (Nat.mul S S)))
              c)))))

theorem checkBall_same : @Packing.Cert.checkBall = @Heldout.Cert.checkBall := by
  funext
  rw [Packing.Cert.checkBall, Heldout.Cert.checkBall, andB_same, sumMap_same, allB_same,
    okVec0_same, pairwiseB_same, farB_same]

/-- Every entry of `v` is within `w / (2 · 10^12)` of zero:
`2 · 10^12 · |e - off| ≤ w`, written without subtraction. -/
noncomputable def boxB (w : Nat) (v : Vec) : Bool :=
  allB (fun x =>
    andB (Nat.ble (Nat.mul (Nat.mul 2 (Nat.pow 10 12)) x)
        (Nat.add (Nat.mul (Nat.mul 2 (Nat.pow 10 12)) v.off) w))
      (Nat.ble (Nat.mul (Nat.mul 2 (Nat.pow 10 12)) v.off)
        (Nat.add (Nat.mul (Nat.mul 2 (Nat.pow 10 12)) x) w))) v.e

theorem boxB_same : @Packing.Cert.boxB = @Heldout.Cert.boxB := rfl

/-- `c` holds `N` points of `ℤ^3` which, divided by `S`, are the centres of balls of radius
`t / 10^12` inside the cube `[-1/2, 1/2]^3` with pairwise disjoint interiors: every coordinate is
at most `(1/2 - t/10^12) S` in absolute value and every two points are at distance at least
`2 (t/10^12) S`. -/
noncomputable def checkCube (N t S : Nat) (c : List Vec) : Bool :=
  andB (Nat.beq (sumMap (fun _ => 1) c) N)
    (andB (Nat.ble 1 S)
      (andB (Nat.ble (Nat.mul 2 t) (Nat.pow 10 12))
        (andB (allB (okVec0 3) c)
          (andB (allB (boxB (Nat.mul (Nat.sub (Nat.pow 10 12) (Nat.mul 2 t)) S)) c)
            (pairwiseB (farB 3 (Nat.pow 10 24) (Nat.mul (Nat.mul 4 (Nat.mul t t)) (Nat.mul S S)))
              c)))))

theorem checkCube_same : @Packing.Cert.checkCube = @Heldout.Cert.checkCube := by
  funext
  rw [Packing.Cert.checkCube, Heldout.Cert.checkCube, andB_same, sumMap_same, allB_same,
    okVec0_same, boxB_same, pairwiseB_same, farB_same]

end Heldout.Cert
end

/-! ### From `Packing/Cert/CheckLink.lean` -/
section
namespace Heldout.Cert
/- Verbatim in the source:
structure Coef where
  g : Nat
  pq : List (Nat × Nat)
-/
export Packing.Cert (Coef)

/-- The fields of `Packing.Cert.Coef`: names, order and types. -/
theorem Coef_mk_same :
    @Packing.Cert.Coef.mk = fun (g : Nat) (pq : List (Nat × Nat)) =>
      ({ g := g, pq := pq } : Packing.Cert.Coef) := rfl

/-- `∑ₖ sel(pqₖ) · (entry c of the stored list of bₖ)`. -/
noncomputable def colSum (c : Nat) (sel : Nat × Nat → Nat) (pq : List (Nat × Nat)) :
    List Vec → Nat :=
  List.rec (motive := fun _ => List Vec → Nat) (fun _ => 0)
    (fun x _ ih rows =>
      List.rec (motive := fun _ => Nat) 0
        (fun b bs _ => Nat.add (Nat.mul (sel x) (List.getD b.e c 0)) (ih bs)) rows) pq

theorem colSum_same : @Packing.Cert.colSum = @Heldout.Cert.colSum := rfl

/-- `∑ₖ sel(pqₖ) · (offset of bₖ)`. -/
noncomputable def offSum (sel : Nat × Nat → Nat) (pq : List (Nat × Nat)) : List Vec → Nat :=
  List.rec (motive := fun _ => List Vec → Nat) (fun _ => 0)
    (fun x _ ih rows =>
      List.rec (motive := fun _ => Nat) 0
        (fun b bs _ => Nat.add (Nat.mul (sel x) b.off) (ih bs)) rows) pq

theorem offSum_same : @Packing.Cert.offSum = @Heldout.Cert.offSum := rfl

/-- `g · w = ∑ (pₖ - qₖ) · bₖ` in every one of the `m` coordinates, with `g ≥ 1`. Written
without subtraction: the entries stand for `e - off`, so the equation is
`g e_w + ∑ q e_b + ∑ p off_b = g off_w + ∑ p e_b + ∑ q off_b`. -/
noncomputable def linkVec (m : Nat) (rows : List Vec) (w : Vec) (k : Coef) : Bool :=
  andB (Nat.ble 1 k.g)
    (allB (fun c =>
        Nat.beq
          (Nat.add (Nat.add (Nat.mul k.g (List.getD w.e c 0)) (colSum c Prod.snd k.pq rows))
            (offSum Prod.fst k.pq rows))
          (Nat.add (Nat.add (Nat.mul k.g w.off) (colSum c Prod.fst k.pq rows))
            (offSum Prod.snd k.pq rows)))
      (List.range m))

theorem linkVec_same : @Packing.Cert.linkVec = @Heldout.Cert.linkVec := rfl

/-- `f` holds for the members of two lists of the same length, taken in step. -/
noncomputable def all2 {α β : Type} (f : α → β → Bool) (xs : List α) : List β → Bool :=
  List.rec (motive := fun _ => List β → Bool)
    (fun ys => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) ys)
    (fun a _ ih ys =>
      List.rec (motive := fun _ => Bool) false (fun b bs _ => andB (f a b) (ih bs)) ys) xs

theorem all2_same : @Packing.Cert.all2 = @Heldout.Cert.all2 := rfl

/-- `f` holds for the members of three lists of the same length, taken in step. -/
noncomputable def all3 {α β γ : Type} (f : α → β → γ → Bool) (xs : List α) :
    List β → List γ → Bool :=
  List.rec (motive := fun _ => List β → List γ → Bool)
    (fun ys zs =>
      List.rec (motive := fun _ => Bool)
        (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) zs) (fun _ _ _ => false) ys)
    (fun a _ ih ys zs =>
      List.rec (motive := fun _ => Bool) false
        (fun b bs _ =>
          List.rec (motive := fun _ => Bool) false (fun c cs _ => andB (f a b c) (ih bs cs)) zs)
        ys) xs

theorem all3_same : @Packing.Cert.all3 = @Heldout.Cert.all3 := rfl

/-- The `n` file vectors `rows` of one subspace have `m` entries each with correct stored sums
and norms, and every vector of `frame` is linked to them by its entry of `ks`. -/
noncomputable def linkFrame (m n : Nat) (rows frame : List Vec) (ks : List Coef) : Bool :=
  andB (Nat.beq (sumMap (fun _ => 1) rows) n)
    (andB (allB (okVec0 m) rows) (all2 (linkVec m rows) frame ks))

theorem linkFrame_same : @Packing.Cert.linkFrame = @Heldout.Cert.linkFrame := rfl

/-- Every frame of `c` is linked to the file vectors of the same position in `R`. -/
noncomputable def checkLink (m n : Nat) (R c : List Frame) (K : List (List Coef)) : Bool :=
  all3 (linkFrame m n) R c K

theorem checkLink_same : @Packing.Cert.checkLink = @Heldout.Cert.checkLink := rfl

end Heldout.Cert
end

/-! ### From `Packing/Cert/Sound.lean` -/
section
open Module Matrix
open scoped InnerProductSpace
namespace Heldout
def HasPacking (m n N : ℕ) (t : ℝ) : Prop :=
  ∃ U : Fin N → Submodule ℝ (EuclideanSpace ℝ (Fin m)),
    (∀ i, finrank ℝ (U i) = n) ∧ ∀ i j, i ≠ j → t ≤ subspaceChordalSq (U i) (U j)

theorem HasPacking_same : @Packing.HasPacking = @Heldout.HasPacking := rfl

namespace Cert
noncomputable def toVec (m : ℕ) (v : Vec) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => ((v.e.getD i 0 : ℕ) : ℝ) - v.off

theorem toVec_same : @Packing.Cert.toVec = @Heldout.Cert.toVec := rfl

structure OkFrame (m : ℕ) (F : Frame) : Prop where
  len : ∀ v ∈ F, v.e.length = m
  sum : ∀ v ∈ F, sumMap (fun x => x) v.e = v.sum
  nsq : ∀ v ∈ F, v.nsq + dotY v v = dotX m v v
  pos : ∀ v ∈ F, 1 ≤ v.nsq
  orth : F.Pairwise fun u v => dotX m u v = dotY u v

theorem OkFrame_same : @Packing.Cert.OkFrame = @Heldout.Cert.OkFrame := by
  funext
  exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

noncomputable def fam (m : ℕ) (F : Frame) : Fin F.length → EuclideanSpace ℝ (Fin m) :=
  fun a => toVec m (F.get a)

theorem fam_same : @Packing.Cert.fam = @Heldout.Cert.fam := rfl

/-- The subspace of `ℝ^m` spanned by a frame. -/
noncomputable def frameSpan (m : ℕ) (F : Frame) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℝ (Set.range (fam m F))

theorem frameSpan_same : @Packing.Cert.frameSpan = @Heldout.Cert.frameSpan := rfl

def SpansPack (m n N : ℕ) (t : ℝ) (R : List Frame) : Prop :=
  R.length = N ∧
    (∀ i : Fin R.length, (R.get i).length = n ∧ ∀ v ∈ R.get i, v.e.length = m) ∧
    (∀ i : Fin R.length, finrank ℝ (frameSpan m (R.get i)) = n) ∧
    ∀ i j : Fin R.length, i ≠ j →
      t ≤ subspaceChordalSq (frameSpan m (R.get i)) (frameSpan m (R.get j))

theorem SpansPack_same : @Packing.Cert.SpansPack = @Heldout.Cert.SpansPack := rfl

/-- What a passing check says about the data: `N` frames of `n` pairwise orthogonal nonzero
vectors whose spans have dimension `n` and are pairwise at squared chordal distance at least
`k / 10^10`. -/
theorem spansPack_of_check {m n N k : ℕ} {c : List Frame} (h : check m n N k c = true) :
    (∀ i : Fin c.length, (c.get i).length = n ∧ OkFrame m (c.get i)) ∧
      SpansPack m n N ((k : ℝ) / 10 ^ 10) c := by
  rw [← OkFrame_same]
  rw [← check_same] at h
  exact Packing.Cert.spansPack_of_check h

theorem hasPacking_of_check {m n N k : ℕ} {c : List Frame} (h : check m n N k c = true) :
    HasPacking m n N ((k : ℝ) / 10 ^ 10) := by
  rw [← check_same] at h
  apply Packing.Cert.hasPacking_of_check <;> assumption

end Cert
end Heldout
end

/-! ### From `Packing/Cert/SoundPoints.lean` -/
section
open Module
open scoped InnerProductSpace
namespace Heldout
def HasSphericalCode (d N : ℕ) (t : ℝ) : Prop :=
  ∃ x : Fin N → EuclideanSpace ℝ (Fin d),
    (∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ t

theorem HasSphericalCode_same : @Packing.HasSphericalCode = @Heldout.HasSphericalCode := rfl

/-- There are `N` balls of radius `r ≥ 0` inside the unit ball of `ℝ^d` with pairwise disjoint
interiors, described by their centres: every centre has norm at most `1 - r` and every two
centres are at distance at least `2r`. -/
def HasBallPackingInBall (d N : ℕ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ c : Fin N → EuclideanSpace ℝ (Fin d),
    (∀ i, ‖c i‖ ≤ 1 - r) ∧ ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)

theorem HasBallPackingInBall_same :
    @Packing.HasBallPackingInBall = @Heldout.HasBallPackingInBall := rfl

/-- There are `N` balls of radius `r` inside the unit cube with pairwise disjoint interiors,
described by their centres as in `Cube.IsBallPacking`. -/
def HasBallPackingInCube (N : ℕ) (r : ℝ) : Prop :=
  ∃ c, Cube.IsBallPacking N r c

theorem HasBallPackingInCube_same :
    @Packing.HasBallPackingInCube = @Heldout.HasBallPackingInCube := rfl

namespace Cert
def SphericalData (m N : ℕ) (t : ℝ) (c : List Vec) : Prop :=
  c.length = N ∧ (∀ v ∈ c, v.e.length = m) ∧
    (∀ i : Fin c.length, toVec m (c.get i) ≠ 0) ∧
    ∀ i j : Fin c.length, i ≠ j →
      ⟪toVec m (c.get i), toVec m (c.get j)⟫_ℝ
        ≤ t * (‖toVec m (c.get i)‖ * ‖toVec m (c.get j)‖)

theorem SphericalData_same : @Packing.Cert.SphericalData = @Heldout.Cert.SphericalData := rfl

theorem sphericalData_of_check {m N t : ℕ} {c : List Vec} (h : checkSph m N t c = true) :
    SphericalData m N ((t : ℝ) / 10 ^ 12) c := by
  rw [← checkSph_same] at h
  exact Packing.Cert.sphericalData_of_check h

theorem hasSphericalCode_of_check {m N t : ℕ} {c : List Vec} (h : checkSph m N t c = true) :
    HasSphericalCode m N ((t : ℝ) / 10 ^ 12) := by
  rw [← checkSph_same] at h
  apply Packing.Cert.hasSphericalCode_of_check <;> assumption

noncomputable def toPt (m S : ℕ) (v : Vec) : EuclideanSpace ℝ (Fin m) :=
  ((S : ℝ)⁻¹) • toVec m v

theorem toPt_same : @Packing.Cert.toPt = @Heldout.Cert.toPt := rfl

/-- `c` holds `N` vectors with `m` entries each and the scale `S` is positive; divided by `S`,
they are centres of balls of radius `r ≥ 0` inside the unit ball with pairwise disjoint
interiors. -/
def BallData (m N S : ℕ) (r : ℝ) (c : List Vec) : Prop :=
  c.length = N ∧ 0 < S ∧ 0 ≤ r ∧ (∀ v ∈ c, v.e.length = m) ∧
    (∀ i : Fin c.length, ‖toPt m S (c.get i)‖ ≤ 1 - r) ∧
    ∀ i j : Fin c.length, i ≠ j → 2 * r ≤ dist (toPt m S (c.get i)) (toPt m S (c.get j))

theorem BallData_same : @Packing.Cert.BallData = @Heldout.Cert.BallData := rfl

theorem ballData_of_check {m N t S : ℕ} {c : List Vec} (h : checkBall m N t S c = true) :
    BallData m N S ((t : ℝ) / 10 ^ 12) c := by
  rw [← checkBall_same] at h
  exact Packing.Cert.ballData_of_check h

theorem hasBallPackingInBall_of_check {m N t S : ℕ} {c : List Vec}
    (h : checkBall m N t S c = true) : HasBallPackingInBall m N ((t : ℝ) / 10 ^ 12) := by
  rw [← checkBall_same] at h
  apply Packing.Cert.hasBallPackingInBall_of_check <;> assumption

noncomputable def toCubePt (S : ℕ) (v : Vec) : Cube.Pt :=
  Cube.affine (1 / (S : ℝ)) (1 / 2) (toVec 3 v)

theorem toCubePt_same : @Packing.Cert.toCubePt = @Heldout.Cert.toCubePt := rfl

/-- `c` holds `N` vectors with 3 entries each and the scale `S` is positive; divided by `S` and
moved to the unit cube, they are centres of balls of radius `r ≥ 0` inside the unit cube with
pairwise disjoint interiors. -/
def CubeData (N S : ℕ) (r : ℝ) (c : List Vec) : Prop :=
  c.length = N ∧ 0 < S ∧ (∀ v ∈ c, v.e.length = 3) ∧
    Cube.IsBallPacking c.length r (fun i => toCubePt S (c.get i))

theorem CubeData_same : @Packing.Cert.CubeData = @Heldout.Cert.CubeData := rfl

theorem cubeData_of_check {N t S : ℕ} {c : List Vec} (h : checkCube N t S c = true) :
    CubeData N S ((t : ℝ) / 10 ^ 12) c := by
  rw [← checkCube_same] at h
  exact Packing.Cert.cubeData_of_check h

theorem hasBallPackingInCube_of_check {N t S : ℕ} {c : List Vec}
    (h : checkCube N t S c = true) : HasBallPackingInCube N ((t : ℝ) / 10 ^ 12) := by
  rw [← checkCube_same] at h
  apply Packing.Cert.hasBallPackingInCube_of_check <;> assumption

end Cert
end Heldout
end

/-! ### From `Packing/Cert/SoundCoh.lean` -/
section
open Module
open scoped InnerProductSpace
namespace Heldout
def HasCoherence (d N : ℕ) (t : ℝ) : Prop :=
  ∃ x : Fin N → EuclideanSpace ℂ (Fin d),
    (∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → ‖⟪x i, x j⟫_ℂ‖ ≤ t

theorem HasCoherence_same : @Packing.HasCoherence = @Heldout.HasCoherence := rfl

namespace Cert
noncomputable def toCVec (m : ℕ) (u : CVec) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun k => ((toVec m u.re k : ℝ) : ℂ) + ((toVec m u.im k : ℝ) : ℂ) * Complex.I

theorem toCVec_same : @Packing.Cert.toCVec = @Heldout.Cert.toCVec := rfl

def CoherenceData (m N : ℕ) (t : ℝ) (c : List CVec) : Prop :=
  c.length = N ∧ (∀ u ∈ c, u.re.e.length = m ∧ u.im.e.length = m) ∧
    (∀ i : Fin c.length, toCVec m (c.get i) ≠ 0) ∧
    ∀ i j : Fin c.length, i ≠ j →
      ‖⟪toCVec m (c.get i), toCVec m (c.get j)⟫_ℂ‖
        ≤ t * (‖toCVec m (c.get i)‖ * ‖toCVec m (c.get j)‖)

theorem CoherenceData_same : @Packing.Cert.CoherenceData = @Heldout.Cert.CoherenceData := rfl

theorem coherenceData_of_check {m N t : ℕ} {c : List CVec} (h : checkCoh m N t c = true) :
    CoherenceData m N ((t : ℝ) / 10 ^ 12) c := by
  rw [← checkCoh_same] at h
  exact Packing.Cert.coherenceData_of_check h

theorem hasCoherence_of_check {m N t : ℕ} {c : List CVec} (h : checkCoh m N t c = true) :
    HasCoherence m N ((t : ℝ) / 10 ^ 12) := by
  rw [← checkCoh_same] at h
  apply Packing.Cert.hasCoherence_of_check <;> assumption

end Cert
end Heldout
end

/-! ### From `Packing/Cert/SoundLink.lean` -/
section
open Module
open scoped InnerProductSpace
namespace Heldout.Cert
theorem spansPack_of_link {m n N k : ℕ} {R c : List Frame} {K : List (List Coef)}
    (hc : check m n N k c = true) (hl : checkLink m n R c K = true) :
    SpansPack m n N ((k : ℝ) / 10 ^ 10) R := by
  rw [← check_same] at hc
  rw [← checkLink_same] at hl
  apply Packing.Cert.spansPack_of_link <;> assumption

end Heldout.Cert
end

/-! ### From `Packing/Optimal.lean` -/
section
open Module
open scoped InnerProductSpace
namespace Heldout
theorem le_of_hasSphericalCode_simplex {d N : ℕ} {t : ℝ} (hN : 2 ≤ N)
    (h : HasSphericalCode d N t) : -1 / ((N : ℝ) - 1) ≤ t := by
  apply Packing.le_of_hasSphericalCode_simplex <;> assumption

theorem nonneg_of_hasSphericalCode_orthoplex {d N : ℕ} {t : ℝ} (hN : d + 1 < N)
    (h : HasSphericalCode d N t) : 0 ≤ t := by
  apply Packing.nonneg_of_hasSphericalCode_orthoplex <;> assumption

theorem pos_of_hasSphericalCode_orthoplex_strict {d N : ℕ} {t : ℝ} (hN : 2 * d < N)
    (h : HasSphericalCode d N t) : 0 < t := by
  apply Packing.pos_of_hasSphericalCode_orthoplex_strict <;> assumption

theorem le_of_hasPacking_simplex {m n N : ℕ} {t : ℝ} (hm : 0 < m) (hN : 2 ≤ N)
    (h : HasPacking m n N t) : t ≤ (n : ℝ) * (m - n) / m * ((N : ℝ) / ((N : ℝ) - 1)) := by
  apply Packing.le_of_hasPacking_simplex <;> assumption

theorem le_of_hasPacking_orthoplex {m n N : ℕ} {t : ℝ} (hm : 0 < m)
    (hN : (m + 1).choose 2 < N) (h : HasPacking m n N t) : t ≤ (n : ℝ) * (m - n) / m := by
  apply Packing.le_of_hasPacking_orthoplex <;> assumption

theorem lt_of_hasPacking_orthoplex_strict {m n N : ℕ} {t : ℝ} (hn : 0 < n) (hnm : n < m)
    (hN : 2 * ((m + 1).choose 2 - 1) < N) (h : HasPacking m n N t) :
    t < (n : ℝ) * (m - n) / m := by
  apply Packing.lt_of_hasPacking_orthoplex_strict <;> assumption

noncomputable def grassOpt (m n N : ℕ) : ℝ :=
  sSup {t | HasPacking m n N t}

theorem grassOpt_same : @Packing.grassOpt = @Heldout.grassOpt := rfl

/-- Some packing of `N` subspaces of dimension `n` in `ℝ^m` reaches `vlo`, and none exceeds `vhi`.
-/
def GrassBracket (m n N : ℕ) (vlo vhi : ℝ) : Prop :=
  HasPacking m n N vlo ∧ ∀ t, HasPacking m n N t → t ≤ vhi

theorem GrassBracket_same : @Packing.GrassBracket = @Heldout.GrassBracket := rfl

/-- Under a bracket, the best value lies between its two ends. -/
theorem grassOpt_mem_of_bracket {m n N : ℕ} {vlo vhi : ℝ} (h : GrassBracket m n N vlo vhi) :
    vlo ≤ grassOpt m n N ∧ grassOpt m n N ≤ vhi := by
  exact Packing.grassOpt_mem_of_bracket h

theorem grassBracket_orthoplex {m n N : ℕ} {vlo : ℝ} (hm : 0 < m) (hN : (m + 1).choose 2 < N)
    (h : HasPacking m n N vlo) : GrassBracket m n N vlo ((n : ℝ) * (m - n) / m) := by
  apply Packing.grassBracket_orthoplex <;> assumption

theorem grassBracket_simplex {m n N : ℕ} {vlo : ℝ} (hm : 0 < m) (hN : 2 ≤ N)
    (h : HasPacking m n N vlo) :
    GrassBracket m n N vlo ((n : ℝ) * (m - n) / m * ((N : ℝ) / ((N : ℝ) - 1))) := by
  apply Packing.grassBracket_simplex <;> assumption

end Heldout
end

/-! ### From `Packing/Code/Check.lean` -/
section
namespace Heldout.Code
open Heldout.Cert (andB allB pairwiseB sumMap)
noncomputable def diffN (xs : List Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun a _ ih ys =>
      List.rec (motive := fun _ => Nat) 0
        (fun b bs _ => Nat.add (Bool.rec (motive := fun _ => Nat) 1 0 (Nat.beq a b)) (ih bs)) ys) xs

theorem diffN_same : @Packing.Code.diffN = @Heldout.Code.diffN := rfl

/-- `w` has as many entries as `qs`, and each entry is below the matching entry of `qs`. -/
noncomputable def okWord (qs : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun ys => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) ys)
    (fun q _ ih ys =>
      List.rec (motive := fun _ => Bool) false
        (fun b bs _ => andB (Nat.ble (Nat.succ b) q) (ih bs)) ys) qs

theorem okWord_same : @Packing.Code.okWord = @Heldout.Code.okWord := rfl

/-- `c` holds `M` words over the alphabets `qs`, and every two of them differ in at least
`d ≥ 1` coordinates. -/
noncomputable def checkCode (qs : List Nat) (d M : Nat) (c : List (List Nat)) : Bool :=
  andB (Nat.beq (sumMap (fun _ => 1) c) M)
    (andB (Nat.ble 1 d)
      (andB (allB (okWord qs) c) (pairwiseB (fun u v => Nat.ble d (diffN u v)) c)))

theorem checkCode_same : @Packing.Code.checkCode = @Heldout.Code.checkCode := rfl

end Heldout.Code
end

/-! ### From `Packing/Code/Sound.lean` -/
section
open Finset
namespace Heldout.Code
open Heldout.Cert (andB allB pairwiseB sumMap)
def HasMixedCode {n : ℕ} (a : Fin n → ℕ) (d M : ℕ) : Prop :=
  ∃ C : Fin M → ((i : Fin n) → Fin (a i)),
    Function.Injective C ∧ ∀ i j, i ≠ j → d ≤ hammingDist (C i) (C j)

theorem HasMixedCode_same : @Packing.Code.HasMixedCode = @Heldout.Code.HasMixedCode := rfl

/-- `A_q(n,d) ≥ M`: there are `M` distinct words of length `n` over an alphabet of size `q`,
every two of which are at Hamming distance at least `d`. -/
def HasCode (q n d M : ℕ) : Prop :=
  HasMixedCode (fun _ : Fin n => q) d M

theorem HasCode_same : @Packing.Code.HasCode = @Heldout.Code.HasCode := rfl

/-- `N(m,n,d) ≥ M`: there are `M` distinct words of length `m + n`, binary at the first `m`
coordinates and ternary at the last `n`, every two of which are at Hamming distance at least `d`.
-/
def HasBinTerCode (m n d M : ℕ) : Prop :=
  HasMixedCode (fun i : Fin (m + n) => if (i : ℕ) < m then 2 else 3) d M

theorem HasBinTerCode_same : @Packing.Code.HasBinTerCode = @Heldout.Code.HasBinTerCode := rfl

/-! ### The checks in ordinary notation -/

theorem hasMixedCode_of_check {n d M : ℕ} (a : Fin n → ℕ) {qs : List ℕ} (hq : qs.length = n)
    (ha : ∀ i : Fin n, qs.getD i 0 = a i) {c : List (List ℕ)} (h : checkCode qs d M c = true) :
    HasMixedCode a d M := by
  rw [← checkCode_same] at h
  apply Packing.Code.hasMixedCode_of_check <;> assumption

theorem hasCode_of_check {q n d M : ℕ} {c : List (List ℕ)}
    (h : checkCode (List.replicate n q) d M c = true) : HasCode q n d M := by
  rw [← checkCode_same] at h
  apply Packing.Code.hasCode_of_check <;> assumption

theorem hasBinTerCode_of_check {m n d M : ℕ} {c : List (List ℕ)}
    (h : checkCode (List.replicate m 2 ++ List.replicate n 3) d M c = true) :
    HasBinTerCode m n d M := by
  rw [← checkCode_same] at h
  apply Packing.Code.hasBinTerCode_of_check <;> assumption

end Heldout.Code
end

/-! ### From `Packing/Code/CheckCW.lean` -/
section
namespace Heldout.Code
open Heldout.Cert (andB allB pairwiseB sumMap)
noncomputable def okDigits (b n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun x => Nat.beq x 0)
    (fun _ ih x => andB (Nat.ble (Nat.mod x b) 1) (ih (Nat.div x b))) n

theorem okDigits_same : @Packing.Code.okDigits = @Heldout.Code.okDigits := rfl

/-- `x` stores a word of length `n` with `w` ones. -/
noncomputable def okCW (s n w x : Nat) : Bool :=
  andB (okDigits (Nat.pow 2 s) n x) (Nat.beq (Nat.mod x (Nat.sub (Nat.pow 2 s) 1)) w)

theorem okCW_same : @Packing.Code.okCW = @Heldout.Code.okCW := rfl

/-- The words stored as `x` and `y` differ in at least `d` coordinates. -/
noncomputable def farCW (s d x y : Nat) : Bool :=
  Nat.ble d (Nat.mod (Nat.xor x y) (Nat.sub (Nat.pow 2 s) 1))

theorem farCW_same : @Packing.Code.farCW = @Heldout.Code.farCW := rfl

/-- Every condition of `checkCW` except the distances: the count, `1 ≤ d`, `n + 2 ≤ 2^s`, and
the length and weight of each word. -/
noncomputable def headCW (s n d w M : Nat) (c : List Nat) : Bool :=
  andB (Nat.beq (sumMap (fun _ => 1) c) M)
    (andB (Nat.ble 1 d) (andB (Nat.ble (Nat.add n 2) (Nat.pow 2 s)) (allB (okCW s n w) c)))

theorem headCW_same : @Packing.Code.headCW = @Heldout.Code.headCW := rfl

/-- `c` holds `M` binary words of length `n`, each with `w` ones, and every two of them differ in
at least `d ≥ 1` coordinates. -/
noncomputable def checkCW (s n d w M : Nat) (c : List Nat) : Bool :=
  andB (headCW s n d w M c) (pairwiseB (farCW s d) c)

theorem checkCW_same : @Packing.Code.checkCW = @Heldout.Code.checkCW := rfl

end Heldout.Code
end

/-! ### From `Packing/Code/SoundCW.lean` -/
section
open Finset
namespace Heldout.Code
open Heldout.Cert (andB allB pairwiseB sumMap)
def HasCWCode (n d w M : ℕ) : Prop :=
  ∃ C : Fin M → (Fin n → Fin 2),
    Function.Injective C ∧ (∀ i, hammingNorm (C i) = w) ∧
      ∀ i j, i ≠ j → d ≤ hammingDist (C i) (C j)

theorem HasCWCode_same : @Packing.Code.HasCWCode = @Heldout.Code.HasCWCode := rfl

/-! ### The checks in ordinary notation -/

theorem hasCWCode_of_check {s n d w M : ℕ} {c : List ℕ} (h : checkCW s n d w M c = true) :
    HasCWCode n d w M := by
  rw [← checkCW_same] at h
  apply Packing.Code.hasCWCode_of_check <;> assumption

end Heldout.Code
end

