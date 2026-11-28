/-
A Boolean checker for lower bounds on the size of codes with a given minimum Hamming distance,
written for evaluation by the Lean kernel in the style of `Packing.Cert.check`: no Mathlib,
natural-number arithmetic only, recursion through `List.rec`.

A word is a list of symbols, and `qs` lists the alphabet size of each coordinate.
`checkCode qs d M c` returns `true` when `c` holds `M` words, each with one symbol below `qs[k]`
at every coordinate `k`, and every two words of `c` differ in at least `d ≥ 1` coordinates.
`Packing.Code.hasMixedCode_of_check` proves that this is what `true` means.
-/
import Packing.Cert.Check

namespace Packing.Code

open Packing.Cert (andB allB pairwiseB sumMap)

/-- The number of coordinates at which `xs` and `ys` differ (entries past the shorter list are
not counted). -/
noncomputable def diffN (xs : List Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun a _ ih ys =>
      List.rec (motive := fun _ => Nat) 0
        (fun b bs _ => Nat.add (Bool.rec (motive := fun _ => Nat) 1 0 (Nat.beq a b)) (ih bs)) ys) xs

/-- `w` has as many entries as `qs`, and each entry is below the matching entry of `qs`. -/
noncomputable def okWord (qs : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun ys => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) ys)
    (fun q _ ih ys =>
      List.rec (motive := fun _ => Bool) false
        (fun b bs _ => andB (Nat.ble (Nat.succ b) q) (ih bs)) ys) qs

/-- `c` holds `M` words over the alphabets `qs`, and every two of them differ in at least
`d ≥ 1` coordinates. -/
noncomputable def checkCode (qs : List Nat) (d M : Nat) (c : List (List Nat)) : Bool :=
  andB (Nat.beq (sumMap (fun _ => 1) c) M)
    (andB (Nat.ble 1 d)
      (andB (allB (okWord qs) c) (pairwiseB (fun u v => Nat.ble d (diffN u v)) c)))

end Packing.Code
