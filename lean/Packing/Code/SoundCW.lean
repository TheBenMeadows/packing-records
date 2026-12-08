/-
Soundness of the constant-weight code checker `Packing.Code.checkCW`, and the statement it proves:
`HasCWCode n d w M` is `A(n,d,w) ≥ M`, the lower bound that A. E. Brouwer's table of binary
constant-weight codes lists (https://aeb.win.tue.nl/codes/Andw.html).
-/
import Packing.Cert.Sound
import Packing.Code.CheckCW

open Finset

namespace Packing.Code

open Packing.Cert (andB allB pairwiseB sumMap)

/-- `A(n,d,w) ≥ M`: there are `M` distinct binary words of length `n`, each with exactly `w`
ones, every two of which are at Hamming distance at least `d`. -/
def HasCWCode (n d w M : ℕ) : Prop :=
  ∃ C : Fin M → (Fin n → Fin 2),
    Function.Injective C ∧ (∀ i, hammingNorm (C i) = w) ∧
      ∀ i j, i ≠ j → d ≤ hammingDist (C i) (C j)

/-! ### The checks in ordinary notation -/

theorem checkCW_iff {s n d w M : ℕ} {c : List ℕ} :
    checkCW s n d w M c = true ↔ (c.length = M ∧ 1 ≤ d ∧ n + 2 ≤ 2 ^ s ∧
      ∀ x ∈ c, okDigits (2 ^ s) n x = true ∧ x % (2 ^ s - 1) = w) ∧
      c.Pairwise (fun x y => d ≤ (x ^^^ y) % (2 ^ s - 1)) := by
  unfold checkCW headCW okCW farCW
  simp only [Packing.Cert.andB_eq_true, Packing.Cert.beq_iff, Packing.Cert.sumMap_one,
    Packing.Cert.allB_eq_true, Packing.Cert.pairwiseB_eq_true, Nat.ble_eq]
  exact Iff.rfl

/-- What `okDigits` checks: `x < b^n`, and the first `n` digits of `x` in base `b` are at most 1. -/
theorem okDigits_spec {b : ℕ} (hb : 0 < b) : ∀ (n x : ℕ), okDigits b n x = true →
    x < b ^ n ∧ ∀ k < n, x / b ^ k % b ≤ 1
  | 0, x, h => by
    have : x = 0 := Packing.Cert.beq_iff.mp h
    simp [this]
  | n + 1, x, h => by
    have h' : andB (Nat.ble (x % b) 1) (okDigits b n (x / b)) = true := h
    rw [Packing.Cert.andB_eq_true, Nat.ble_eq] at h'
    obtain ⟨h2, h3⟩ := okDigits_spec hb n (x / b) h'.2
    refine ⟨?_, fun k hk => ?_⟩
    · rw [pow_succ]
      exact (Nat.div_lt_iff_lt_mul hb).mp h2
    · cases k with
      | zero => simpa using h'.1
      | succ k =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        exact h3 k (by omega)

/-- A number is congruent mod `b - 1` to the sum of its first `n` digits in base `b` plus the rest
`x / b^n`. -/
theorem modEq_digits {b : ℕ} (hb : 1 ≤ b) : ∀ (n x : ℕ),
    x ≡ (∑ k : Fin n, x / b ^ (k : ℕ) % b) + x / b ^ n [MOD b - 1]
  | 0, x => by simpa using Nat.ModEq.refl x
  | n + 1, x => by
    have e1 : ∑ k : Fin (n + 1), x / b ^ (k : ℕ) % b =
        x % b + ∑ k : Fin n, x / b / b ^ (k : ℕ) % b := by
      rw [Fin.sum_univ_succ]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
    have e2 : x / b ^ (n + 1) = x / b / b ^ n := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [e1, e2, add_assoc]
    have hb1 : b ≡ 1 [MOD b - 1] := Nat.modEq_sub hb
    calc x = x % b + b * (x / b) := (Nat.mod_add_div x b).symm
      _ ≡ x % b + 1 * (x / b) [MOD b - 1] := Nat.ModEq.add_left _ (Nat.ModEq.mul_right _ hb1)
      _ = x % b + x / b := by rw [one_mul]
      _ ≡ x % b + (∑ k : Fin n, x / b / b ^ (k : ℕ) % b + x / b / b ^ n) [MOD b - 1] :=
        Nat.ModEq.add_left _ (modEq_digits hb n (x / b))

/-- For `x < b^n` with every digit `0` or `1` and `n + 2 ≤ b`, `x % (b - 1)` counts the nonzero
digits. -/
theorem mod_eq_card {b n x : ℕ} (hb : n + 2 ≤ b) (hx : x < b ^ n)
    (hd : ∀ k < n, x / b ^ k % b ≤ 1) :
    x % (b - 1) = #{k : Fin n | x / b ^ (k : ℕ) % b ≠ 0} := by
  have h1 := modEq_digits (by omega : 1 ≤ b) n x
  rw [Nat.div_eq_of_lt hx, add_zero] at h1
  have hsum : ∑ k : Fin n, x / b ^ (k : ℕ) % b = #{k : Fin n | x / b ^ (k : ℕ) % b ≠ 0} := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := hd k k.2
    split_ifs with h <;> omega
  have hle : #{k : Fin n | x / b ^ (k : ℕ) % b ≠ 0} ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp)
  rw [hsum] at h1
  rw [h1, Nat.mod_eq_of_lt (by omega)]

theorem xor_digit (s x y k : ℕ) :
    (x ^^^ y) / (2 ^ s) ^ k % 2 ^ s = (x / (2 ^ s) ^ k % 2 ^ s) ^^^ (y / (2 ^ s) ^ k % 2 ^ s) := by
  rw [← pow_mul, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]

theorem xor_le_one {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a ^^^ b ≤ 1 := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals decide

theorem xor_ne_zero_iff {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    a ^^^ b ≠ 0 ↔ (if a = 0 then (0 : Fin 2) else 1) ≠ (if b = 0 then 0 else 1) := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals decide

theorem ite_ne_zero_iff (a : ℕ) : (if a = 0 then (0 : Fin 2) else 1) ≠ 0 ↔ a ≠ 0 := by
  by_cases h : a = 0 <;> simp [h]

/-! ### Soundness -/

/-- **Soundness of `checkCW`.** If `checkCW s n d w M c` evaluates to `true`, there are `M`
distinct binary words of length `n`, each with `w` ones, pairwise at Hamming distance at least
`d`. -/
theorem hasCWCode_of_check {s n d w M : ℕ} {c : List ℕ} (h : checkCW s n d w M c = true) :
    HasCWCode n d w M := by
  obtain ⟨⟨hM, hd, hb, hok⟩, hpair⟩ := checkCW_iff.mp h
  subst hM
  have hb0 : 0 < 2 ^ s := by positivity
  have hw : ∀ i : Fin c.length, c.get i < (2 ^ s) ^ n ∧
      ∀ k < n, c.get i / (2 ^ s) ^ k % 2 ^ s ≤ 1 :=
    fun i => okDigits_spec hb0 n _ (hok _ (List.get_mem c i)).1
  let C : Fin c.length → (Fin n → Fin 2) := fun i k =>
    if c.get i / (2 ^ s) ^ (k : ℕ) % 2 ^ s = 0 then 0 else 1
  have hnorm : ∀ i, hammingNorm (C i) = w := by
    intro i
    rw [← (hok _ (List.get_mem c i)).2, mod_eq_card hb (hw i).1 (hw i).2, hammingNorm]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, C]
    exact ite_ne_zero_iff _
  have hdist : ∀ i j, hammingDist (C i) (C j) = (c.get i ^^^ c.get j) % (2 ^ s - 1) := by
    intro i j
    have hz : c.get i ^^^ c.get j < (2 ^ s) ^ n := by
      have h1 := (hw i).1
      have h2 := (hw j).1
      rw [← pow_mul] at h1 h2 ⊢
      exact Nat.xor_lt_two_pow h1 h2
    have hzd : ∀ k < n, (c.get i ^^^ c.get j) / (2 ^ s) ^ k % 2 ^ s ≤ 1 := by
      intro k hk
      rw [xor_digit]
      exact xor_le_one ((hw i).2 k hk) ((hw j).2 k hk)
    rw [mod_eq_card hb hz hzd, hammingDist]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, C, xor_digit]
    exact (xor_ne_zero_iff ((hw i).2 k k.2) ((hw j).2 k k.2)).symm
  have key : ∀ i j, i ≠ j → d ≤ hammingDist (C i) (C j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · rw [hdist]; exact List.pairwise_iff_get.mp hpair i j h1
    · rw [hammingDist_comm, hdist]; exact List.pairwise_iff_get.mp hpair j i h1
  refine ⟨C, fun i j hij => ?_, hnorm, key⟩
  by_contra hne
  have := key i j hne
  rw [hij, hammingDist_self] at this
  omega

end Packing.Code
