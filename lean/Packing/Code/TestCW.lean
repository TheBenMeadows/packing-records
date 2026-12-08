/-
Known-answer tests for the constant-weight checker `checkCW`. Words are written with `s = 3`
(base 8) unless noted: `1100` is `1 + 8 = 9`, and the six words of length 4 and weight 2 are
`1100 = 9`, `1010 = 65`, `1001 = 513`, `0110 = 72`, `0101 = 520`, `0011 = 576`. They form a
code with minimum distance 2, so the checker accepts `d = 2` and must reject `d = 3`. Each other
case breaks one condition: the count, the weight, a pair too close, a repeated word, `d = 0`, a
digit that is not 0 or 1, a word longer than `n`, and a base too small for `n`.
-/
import Packing.Code.CheckCW

namespace Packing.Code.TestCW

open Packing.Code

/-- All six words of length 4 and weight 2. -/
def six : List Nat := [9, 65, 513, 72, 520, 576]

example : checkCW 3 4 2 2 6 six = true := by decide +kernel
example : checkCW 3 4 3 2 6 six = false := by decide +kernel
example : checkCW 3 4 2 2 5 six = false := by decide +kernel
example : checkCW 3 4 2 2 7 six = false := by decide +kernel
example : checkCW 3 4 2 1 6 six = false := by decide +kernel
example : checkCW 3 4 2 3 6 six = false := by decide +kernel

/-- `1100` and `0011` are at distance 4; `1010` is at distance 2 from `1100`. -/
example : checkCW 3 4 4 2 2 [9, 576] = true := by decide +kernel
example : checkCW 3 4 4 2 3 [9, 576, 65] = false := by decide +kernel
example : checkCW 3 4 2 2 3 [9, 576, 65] = true := by decide +kernel

/-- A repeated word, and `d = 0`, which would allow one. -/
example : checkCW 3 4 1 2 3 [9, 576, 9] = false := by decide +kernel
example : checkCW 3 4 0 2 2 [9, 576] = false := by decide +kernel

/-- `1110 = 73` has weight 3. Its distances to `1100` and `0011` are 1 and 3, so with `d = 1`
only the weight is wrong. -/
example : checkCW 3 4 1 2 3 [9, 576, 73] = false := by decide +kernel
example : checkCW 3 4 1 3 1 [73] = true := by decide +kernel

/-- `2` has digit 2 at coordinate 0. Its remainder mod 7 is 2 and its distance value to `0011`
is `578 % 7 = 4`, so only the digit check rejects it. -/
example : checkCW 3 4 2 2 2 [2, 576] = false := by decide +kernel

/-- `10001 = 4097` has length 5: accepted with `n = 5`, rejected with `n = 4`. -/
example : checkCW 3 5 4 2 2 [4097, 576] = true := by decide +kernel
example : checkCW 3 4 4 2 2 [4097, 576] = false := by decide +kernel

/-- `111` in base 4 is `21`, and `21 % 3 = 0`. With `n = 3` the base 4 is too small
(`n + 2 > 4`), and only that check rejects the false claim that `111` has weight 0. -/
example : checkCW 2 3 1 0 1 [21] = false := by decide +kernel
example : checkCW 3 3 1 3 1 [73] = true := by decide +kernel

end Packing.Code.TestCW
