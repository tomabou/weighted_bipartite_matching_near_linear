import Near

/-! The expanded type appears in Near.Main. The audit checks the family,
the operation bound, the program safety certificate, and the last theorem
separately so that it is easy to see the scope of each result. -/
#check WM.Near.program
#check WM.Near.program_spec
#check WM.Near.certified
#check WM.Near.intermediate
#check WM.Near.traces
#check WM.Near.reduced_bits
#check WM.Near.for_plan
#check WM.weighted_bipartite_matching_near_linear
#print WM.Near.exponent
#print WM.Bits.Encoded
#print axioms WM.Near.program_spec
#print axioms WM.Near.certified
#print axioms WM.Near.intermediate
#print axioms WM.Near.traces
#print axioms WM.Near.reduced_bits
#print axioms WM.Near.for_plan
#print axioms WM.weighted_bipartite_matching_near_linear
