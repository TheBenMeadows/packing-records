import Challenge.Cert.Sound
import Challenge.Code.CheckCW
open Finset
namespace Packing.Code
open Packing.Cert (andB allB pairwiseB sumMap)
def HasCWCode (n d w M : ℕ) : Prop :=
  ∃ C : Fin M → (Fin n → Fin 2),
    Function.Injective C ∧ (∀ i, hammingNorm (C i) = w) ∧
      ∀ i j, i ≠ j → d ≤ hammingDist (C i) (C j)

/-! ### The checks in ordinary notation -/

theorem hasCWCode_of_check {s n d w M : ℕ} {c : List ℕ} (h : checkCW s n d w M c = true) :
    HasCWCode n d w M := by
  sorry

end Packing.Code
