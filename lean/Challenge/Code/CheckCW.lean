import Challenge.Cert.CheckBlocks
namespace Packing.Code
open Packing.Cert (andB allB pairwiseB sumMap)
noncomputable def okDigits (b n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun x => Nat.beq x 0)
    (fun _ ih x => andB (Nat.ble (Nat.mod x b) 1) (ih (Nat.div x b))) n

/-- `x` stores a word of length `n` with `w` ones. -/
noncomputable def okCW (s n w x : Nat) : Bool :=
  andB (okDigits (Nat.pow 2 s) n x) (Nat.beq (Nat.mod x (Nat.sub (Nat.pow 2 s) 1)) w)

/-- The words stored as `x` and `y` differ in at least `d` coordinates. -/
noncomputable def farCW (s d x y : Nat) : Bool :=
  Nat.ble d (Nat.mod (Nat.xor x y) (Nat.sub (Nat.pow 2 s) 1))

/-- Every condition of `checkCW` except the distances: the count, `1 ≤ d`, `n + 2 ≤ 2^s`, and
the length and weight of each word. -/
noncomputable def headCW (s n d w M : Nat) (c : List Nat) : Bool :=
  andB (Nat.beq (sumMap (fun _ => 1) c) M)
    (andB (Nat.ble 1 d) (andB (Nat.ble (Nat.add n 2) (Nat.pow 2 s)) (allB (okCW s n w) c)))

/-- `c` holds `M` binary words of length `n`, each with `w` ones, and every two of them differ in
at least `d ≥ 1` coordinates. -/
noncomputable def checkCW (s n d w M : Nat) (c : List Nat) : Bool :=
  andB (headCW s n d w M c) (pairwiseB (farCW s d) c)

end Packing.Code
