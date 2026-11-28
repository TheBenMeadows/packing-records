import Challenge.Cert.Sound
import Challenge.Code.Check
open Finset
namespace Packing.Code
open Packing.Cert (andB allB pairwiseB sumMap)
def HasMixedCode {n : ℕ} (a : Fin n → ℕ) (d M : ℕ) : Prop :=
  ∃ C : Fin M → ((i : Fin n) → Fin (a i)),
    Function.Injective C ∧ ∀ i j, i ≠ j → d ≤ hammingDist (C i) (C j)

/-- `A_q(n,d) ≥ M`: there are `M` distinct words of length `n` over an alphabet of size `q`,
every two of which are at Hamming distance at least `d`. -/
def HasCode (q n d M : ℕ) : Prop :=
  HasMixedCode (fun _ : Fin n => q) d M

/-- `N(m,n,d) ≥ M`: there are `M` distinct words of length `m + n`, binary at the first `m`
coordinates and ternary at the last `n`, every two of which are at Hamming distance at least `d`.
-/
def HasBinTerCode (m n d M : ℕ) : Prop :=
  HasMixedCode (fun i : Fin (m + n) => if (i : ℕ) < m then 2 else 3) d M

/-! ### The checks in ordinary notation -/

theorem hasMixedCode_of_check {n d M : ℕ} (a : Fin n → ℕ) {qs : List ℕ} (hq : qs.length = n)
    (ha : ∀ i : Fin n, qs.getD i 0 = a i) {c : List (List ℕ)} (h : checkCode qs d M c = true) :
    HasMixedCode a d M := by
  sorry

theorem hasCode_of_check {q n d M : ℕ} {c : List (List ℕ)}
    (h : checkCode (List.replicate n q) d M c = true) : HasCode q n d M := by
  sorry

theorem hasBinTerCode_of_check {m n d M : ℕ} {c : List (List ℕ)}
    (h : checkCode (List.replicate m 2 ++ List.replicate n 3) d M c = true) :
    HasBinTerCode m n d M := by
  sorry

end Packing.Code
