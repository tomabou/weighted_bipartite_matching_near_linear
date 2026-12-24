import BinaryNear

/-! The expanded type appears in BinaryNear.Main. The audit checks the family,
the operation bound, the program safety certificate, and the last theorem
separately so that it is easy to see the scope of each result. -/
#check WM.BinaryNear.binaryProgram
#check WM.BinaryNear.binary_costs
#check WM.BinaryNear.P.certified
#check WM.BinaryNear.merge_spec
#check WM.BinaryNear.thin_spec
#check WM.BinaryNear.correct
#check WM.BinaryNear.P.solve_time
#check WM.BinaryNear.P.optimal
#check WM.BinaryNear.program_spec
#check WM.BinaryNear.certified
#check WM.BinaryNear.intermediate
#check WM.BinaryNear.traces
#check WM.Near.reduced_bits
#check WM.BinaryNear.for_plan
#check WM.weighted_bipartite_matching_binary_isolation
#check WM.BinaryNear.rational_answers
#check WM.BinaryNear.trace_bits
#check WM.BinaryNear.lift_power
#check WM.BinaryNear.sharper_for_plan
#check WM.weighted_bipartite_matching_strong
#print WM.BinaryNear.bitLength
#print WM.BinaryNear.liftAnswers
#print WM.Near.exponent
#print WM.Bits.Encoded
#print axioms WM.BinaryNear.binary_costs
#print axioms WM.BinaryNear.for_plan
#print axioms WM.BinaryNear.program_spec
#print axioms WM.BinaryNear.certified
#print axioms WM.BinaryNear.intermediate
#print axioms WM.BinaryNear.traces
#print axioms WM.Near.reduced_bits
#print axioms WM.weighted_bipartite_matching_binary_isolation
#print axioms WM.BinaryNear.rational_answers
#print axioms WM.BinaryNear.trace_bits
#print axioms WM.BinaryNear.lift_power
#print axioms WM.BinaryNear.sharper_for_plan
#print axioms WM.weighted_bipartite_matching_strong
