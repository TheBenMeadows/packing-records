/-
Prints the axioms of the code certificates. Run after `lake build Packing.Code.All`:
  lake env lean AuditCodes.lean
Every line must list only `propext`, `Classical.choice` and `Quot.sound`.
-/
import Packing.Code.All

#print axioms Packing.Code.hasMixedCode_of_check
#print axioms Packing.Code.hasCode_of_check
#print axioms Packing.Code.hasBinTerCode_of_check
#print axioms Packing.Code.Cells.code_A3_15_10_31
#print axioms Packing.Code.Cells.code_A3_16_11_21
#print axioms Packing.Code.Cells.code_A4_12_7_320
#print axioms Packing.Code.Cells.code_A4_12_8_145
#print axioms Packing.Code.Cells.code_A5_9_5_905
#print axioms Packing.Code.Cells.code_A5_9_6_166
#print axioms Packing.Code.Cells.code_N_4_10_7_86
