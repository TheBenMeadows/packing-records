/-
The ten-point theorem stated again against the held-out definitions of `Heldout.lean`, which
holds `IsMaxMinDist` and the definitions it mentions. Built with the ten-point library, by
`lake build HeldoutCube10` after `lake build PackingCube10` (see "Ten points in a cube").
-/
import Heldout
import PackingCube10

namespace Heldout.Cube

theorem isMaxMinDist_ten : IsMaxMinDist 10 (3 / 4) := by
  exact Packing.Cube.isMaxMinDist_ten

end Heldout.Cube
