module

public import Matching

public section

open Online Filter
namespace HypergraphMatching

/-- For every fixed rank k ≥ 3 the explicit gain from (32) is positive.
A single causal policy works for all horizons, streams and matchings. -/
theorem explicitGain (k : ℕ) (hk : 3 ≤ k) :
    0 < UniformGain.epsilon k ∧
      ∃ P : Policy k, Competitive (rankModel k) P (1 / (k : ℝ) + UniformGain.epsilon k) := by
  obtain ⟨hpos, hbound⟩ := UniformGain.sampled k hk
  exact ⟨hpos, algorithm hk, fun e n _ => hbound e n⟩

/-- For rank at most k, the optimal ratio strictly beats greedy at k ≥ 3,
yet its product with k tends to one. -/
theorem boundedRank :
    (∀ k : ℕ, 3 ≤ k → 1 / (k : ℝ) < rho (rankModel k)) ∧
    Tendsto (fun k : ℕ => (k : ℝ) * rho (rankModel k)) atTop (nhds 1) := by
  exact Online.bounded_rank

/-- The same two conclusions hold for simple k-uniform inputs. -/
theorem uniformRank :
    (∀ k : ℕ, 3 ≤ k → 1 / (k : ℝ) < rho (uniformModel k)) ∧
    Tendsto (fun k : ℕ => (k : ℝ) * rho (uniformModel k)) atTop (nhds 1) := by
  exact Online.uniform_rank

end HypergraphMatching

#print axioms HypergraphMatching.explicitGain
#print axioms HypergraphMatching.boundedRank
#print axioms HypergraphMatching.uniformRank
