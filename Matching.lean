module

public import Matching.Exact
public import Matching.Integer
public import Matching.Ratio
public import UniformGain

@[expose] public section


/-!
# Online Hypergraph Matching Beyond Greedy

This entry point checks both bounds and the explicit gain.
The finite statement uses arbitrary n and the maximum over all matchings.
-/

#check UniformGain.finiteBound
#check UniformGain.oneFunction
#check UniformGain.boundedRank
#check UniformGain.structuralDelta
#check UniformGain.exact
#check UniformGain.sampled
#check UniformGain.equation8
#check UniformGain.equation29
#check UniformGain.equation32
#check UniformGain.consistent
#check UniformGain.finiteExpectation

#check Online.uniform_rank
#check Online.bounded_rank
#check Online.exact_positive_gain
#check Online.positive_gain
#check Round.packing
#check Batch.upper_bound
#check Online.induced_legal
#check Online.upper
#check Online.fixed_input
#check Gain.sampled_bound
#check Gain.sampled_online
#check Gain.Stream.work_bound
#check Gain.Stream.integer_step
#check Gain.uniform_draw
#print Online.Policy
#print Online.Competitive
#print Online.rho
#print Batch.Hard
#print axioms UniformGain.finiteBound
#print axioms UniformGain.oneFunction
#print axioms UniformGain.boundedRank
#print axioms UniformGain.structuralDelta
#print axioms UniformGain.exact
#print axioms UniformGain.sampled
#print axioms UniformGain.equation8
#print axioms UniformGain.equation29
#print axioms UniformGain.equation32
#print axioms UniformGain.consistent
#print axioms UniformGain.normalized
#print axioms UniformGain.massNonneg
#print axioms UniformGain.supported
#print axioms UniformGain.finiteExpectation
#print axioms Online.uniform_rank
#print axioms Online.bounded_rank
#print axioms Online.upper
#print axioms Online.induced_legal
#print axioms Online.fixed_input
#print axioms Online.exact_positive_gain
#print axioms Online.positive_gain
#print axioms Batch.upper_bound
#print axioms Round.packing
#print axioms Gain.Stream.surplus
#print axioms Gain.Stream.expected_deficit
#print axioms Gain.Stream.expected_error
#print axioms Gain.sampled_bound
#print axioms Gain.sampled_online
#print axioms Gain.Stream.work_bound
#print axioms Gain.Stream.integer_step
#print axioms Gain.uniform_draw
#print axioms Gain.grid_size
