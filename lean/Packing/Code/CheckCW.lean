/-
A Boolean checker for lower bounds on binary constant-weight codes, written for evaluation by the
Lean kernel in the style of `Packing.Code.checkCode`: no Mathlib, natural-number arithmetic only,
recursion through `Nat.rec` and `List.rec`.

A binary word of length `n` is stored as one natural number whose base-`2^s` digits are its
symbols: symbol `k` is `x / (2^s)^k % 2^s`, and every digit is `0` or `1`. When `n < 2^s - 1`,
the number of ones of such a word is its remainder mod `2^s - 1`, because `2^s ≡ 1`. `Nat.xor`
acts on each block of `s` bits separately, so the digits of `Nat.xor x y` mark the coordinates
where `x` and `y` differ, and the Hamming distance of `x` and `y` is `Nat.xor x y % (2^s - 1)`.
The kernel evaluates `Nat.xor` and `Nat.mod` on literals natively, so a pair costs two arithmetic
operations whatever `n` is.

`checkCW s n d w M c` returns `true` when `c` holds `M` such words of length `n`, each with
exactly `w` ones, and every two of them differ in at least `d ≥ 1` coordinates.
`Packing.Code.hasCWCode_of_check` proves that this is what `true` means.
-/
import Packing.Cert.CheckBlocks

namespace Packing.Code

open Packing.Cert (andB allB pairwiseB sumMap)

/-- `x` has at most `n` digits in base `b` and each of them is `0` or `1`. -/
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

/-- `checkCW` from its two parts, so that a long list can be checked in blocks with
`Packing.Cert.pairwiseB_append` and `Packing.Cert.crossB_append`. -/
theorem checkCW_of_blocks {s n d w M : Nat} {c : List Nat} (h1 : headCW s n d w M c = true)
    (h2 : pairwiseB (farCW s d) c = true) : checkCW s n d w M c = true :=
  Packing.Cert.andB_intro h1 h2

end Packing.Code
