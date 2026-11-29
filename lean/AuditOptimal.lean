/-
Prints the axioms of the optimality brackets. Run after
`python3 gen/gen_cert.py 6-3-17 10-4-60 10-5-56 10-5-88 11-4-69 12-3-79 13-5-92` and
`lake build Packing.Cert.OptimalCells Packing.Cert.Optimal_6_3_17`:
  lake env lean AuditOptimal.lean
Every line must list only `propext`, `Classical.choice` and `Quot.sound`.
-/
import Packing.Cert.OptimalCells
import Packing.Cert.Optimal_6_3_17

#print axioms Packing.Cert.bracket_10_4_60
#print axioms Packing.Cert.bracket_10_5_56
#print axioms Packing.Cert.bracket_10_5_88
#print axioms Packing.Cert.bracket_11_4_69
#print axioms Packing.Cert.bracket_12_3_79
#print axioms Packing.Cert.bracket_13_5_92
#print axioms Packing.Cert.bracket_6_3_17
#print axioms Packing.Cert.grassOpt_10_4_60
#print axioms Packing.Cert.grassOpt_10_5_56
#print axioms Packing.Cert.grassOpt_10_5_88
#print axioms Packing.Cert.grassOpt_11_4_69
#print axioms Packing.Cert.grassOpt_12_3_79
#print axioms Packing.Cert.grassOpt_13_5_92
#print axioms Packing.Cert.grassOpt_6_3_17
