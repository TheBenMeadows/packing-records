/-
Soundness of the code checker `Packing.Code.checkCode`, and the statements it proves:
`HasCode q n d M` is `A_q(n,d) ≥ M`, `HasBinTerCode m n d M` is `N(m,n,d) ≥ M` for mixed
binary/ternary codes (Brouwer, Hämäläinen, Östergård and Sloane, IEEE Trans. Inf. Theory 44
(1998), 140-161), and both are cases of `HasMixedCode`.
-/
import Packing.Cert.Sound
import Packing.Code.Check

open Finset

namespace Packing.Code

open Packing.Cert (andB allB pairwiseB sumMap)

/-- There are `M` distinct words of length `n`, with the symbol at coordinate `i` taken from
`Fin (a i)`, every two of which are at Hamming distance at least `d`. -/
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

theorem diffN_cons_cons (a : ℕ) (xs : List ℕ) (b : ℕ) (ys : List ℕ) :
    diffN (a :: xs) (b :: ys) = (if a = b then 0 else 1) + diffN xs ys := by
  show Nat.add (Bool.rec (motive := fun _ => ℕ) 1 0 (Nat.beq a b)) (diffN xs ys) = _
  by_cases h : a = b
  · subst h; simp [Nat.beq_refl]
  · have : Nat.beq a b = false := by
      cases e : Nat.beq a b
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) h
    simp [this, h]

/-- `diffN` counts the coordinates at which two words of length `n` differ. -/
theorem diffN_eq_sum : ∀ (xs ys : List ℕ) (n : ℕ), xs.length = n → ys.length = n →
    diffN xs ys = ∑ k : Fin n, if xs.getD k 0 = ys.getD k 0 then 0 else 1
  | [], _, n, hx, _ => by subst hx; rfl
  | _ :: _, [], n, hx, hy => by simp at hy; subst hy; simp at hx
  | a :: xs, b :: ys, n, hx, hy => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨xs.length, by simp at hx; omega⟩
    rw [diffN_cons_cons, Fin.sum_univ_succ,
      diffN_eq_sum xs ys n (by simpa using hx) (by simpa using hy)]
    simp

theorem okWord_iff : ∀ (qs w : List ℕ),
    okWord qs w = true ↔ w.length = qs.length ∧ ∀ k : ℕ, k < w.length → w.getD k 0 < qs.getD k 0
  | [], [] => by simp [okWord]
  | [], _ :: _ => by
    simp only [List.length_cons, List.length_nil]
    exact ⟨fun h => Bool.noConfusion (h : false = true), fun h => by omega⟩
  | _ :: _, [] => by
    simp only [List.length_cons, List.length_nil]
    exact ⟨fun h => Bool.noConfusion (h : false = true), fun h => by omega⟩
  | q :: qs, b :: w => by
    have e : okWord (q :: qs) (b :: w) = andB (Nat.ble (Nat.succ b) q) (okWord qs w) := rfl
    rw [e, Packing.Cert.andB_eq_true, okWord_iff qs w, Nat.ble_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by simp [h2], fun k hk => ?_⟩
      cases k with
      | zero => simpa using h1
      | succ k => simpa using h3 k (by simpa using hk)
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa using h2 0 (by simp), by simpa using h1, fun k hk => ?_⟩
      simpa using h2 (k + 1) (by simpa using hk)

theorem checkCode_iff {qs : List ℕ} {d M : ℕ} {c : List (List ℕ)} :
    checkCode qs d M c = true ↔ c.length = M ∧ 1 ≤ d ∧ (∀ w ∈ c, okWord qs w = true) ∧
      c.Pairwise (fun u v => d ≤ diffN u v) := by
  unfold checkCode
  simp only [Packing.Cert.andB_eq_true, Packing.Cert.beq_iff, Packing.Cert.sumMap_one,
    Packing.Cert.allB_eq_true, Packing.Cert.pairwiseB_eq_true, Nat.ble_eq]

/-! ### Soundness -/

/-- **Soundness of `checkCode`.** If `checkCode qs d M c` evaluates to `true` and `qs` lists the
alphabet sizes `a`, there are `M` distinct words over those alphabets, pairwise at Hamming
distance at least `d`. -/
theorem hasMixedCode_of_check {n d M : ℕ} (a : Fin n → ℕ) {qs : List ℕ} (hq : qs.length = n)
    (ha : ∀ i : Fin n, qs.getD i 0 = a i) {c : List (List ℕ)} (h : checkCode qs d M c = true) :
    HasMixedCode a d M := by
  obtain ⟨hM, hd, hok, hpair⟩ := checkCode_iff.mp h
  subst hM
  have hw : ∀ i : Fin c.length, (c.get i).length = n ∧
      ∀ k : ℕ, k < (c.get i).length → (c.get i).getD k 0 < qs.getD k 0 := by
    intro i
    obtain ⟨h1, h2⟩ := (okWord_iff qs _).mp (hok _ (List.get_mem c i))
    exact ⟨h1.trans hq, h2⟩
  let C : Fin c.length → ((k : Fin n) → Fin (a k)) := fun i k =>
    ⟨(c.get i).getD k 0, by
      rw [← ha k]; exact (hw i).2 k (by rw [(hw i).1]; exact k.2)⟩
  have hdist : ∀ i j, hammingDist (C i) (C j) = diffN (c.get i) (c.get j) := by
    intro i j
    rw [diffN_eq_sum _ _ n (hw i).1 (hw j).1, hammingDist, Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [C, Fin.ext_iff]
  have key : ∀ i j, i ≠ j → d ≤ hammingDist (C i) (C j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · rw [hdist]; exact List.pairwise_iff_get.mp hpair i j h1
    · rw [hammingDist_comm, hdist]; exact List.pairwise_iff_get.mp hpair j i h1
  refine ⟨C, fun i j hij => ?_, key⟩
  by_contra hne
  have := key i j hne
  rw [hij, hammingDist_self] at this
  omega

/-- `checkCode` over `n` coordinates of alphabet size `q` proves `A_q(n,d) ≥ M`. -/
theorem hasCode_of_check {q n d M : ℕ} {c : List (List ℕ)}
    (h : checkCode (List.replicate n q) d M c = true) : HasCode q n d M :=
  hasMixedCode_of_check _ (by simp) (fun i => by simp [List.getD_eq_getElem?_getD]) h

/-- `checkCode` over `m` binary and then `n` ternary coordinates proves `N(m,n,d) ≥ M`. -/
theorem hasBinTerCode_of_check {m n d M : ℕ} {c : List (List ℕ)}
    (h : checkCode (List.replicate m 2 ++ List.replicate n 3) d M c = true) :
    HasBinTerCode m n d M := by
  refine hasMixedCode_of_check _ (by simp) (fun i => ?_) h
  have hi := i.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases h1 : (i : ℕ) < m
  · have h1' : (i : ℕ) < (List.replicate m 2).length := by simpa using h1
    rw [if_pos h1', List.getElem?_replicate, if_pos h1, if_pos h1]
    rfl
  · have h1' : ¬ (i : ℕ) < (List.replicate m 2).length := by simpa using h1
    have h2 : (i : ℕ) - m < n := by omega
    rw [if_neg h1', if_neg h1, List.length_replicate, List.getElem?_replicate, if_pos h2]
    rfl

end Packing.Code
