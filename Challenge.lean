module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Online Hypergraph Matching Beyond Greedy

Paper by Radu Vintan. The statements below concern adversarial edge arrivals.
The sequence is fixed independently of a policy's random choices. For any
prefix, a feasible set of indices consists of pairwise disjoint edges.
A policy evaluates real tests of its output by expectation. Linearity,
normalization and monotonicity give a probability law on feasible sets.
The causal law makes all prefix distributions independent of future edges
and the length of the input. A ratio must hold against every feasible
comparison set, including a maximum one.

The only proof holes here mark statements for Comparator. The solution
proves them without importing this file. These statements make no claim
about bit complexity, the sharper asymptotic rate, or vertex arrivals.
-/

open Finset
open scoped Classical
noncomputable section

namespace Gain

/-- An infinite list of finite edges on natural-number vertices. Only finite prefixes are evaluated. -/
abbrev Edges := ℕ → Finset ℕ

/-- A set of arrival indices contained in the first n positions with pairwise disjoint edges. -/
def Matching (e : Edges) (n : ℕ) (M : Finset ℕ) :=
  M ⊆ range n ∧ (↑M : Set ℕ).PairwiseDisjoint e
end Gain

namespace Online
open Gain

/-- A stream whose edges all have cardinality at most k. Its order is fixed before randomization. -/
abbrev Input (k : ℕ) := {e : Edges // ∀ i, (e i).card ≤ k}

/-- A real-valued observable of the finite set of accepted indices. -/
abbrev Test := Finset ℕ → ℝ
variable {k : ℕ}

/-- An online randomized policy evaluates every test on its chosen prefix matching.
The first four laws give a positive normalized linear expectation on feasible outputs.
The last law fixes the entire prefix distribution across all extensions and horizons. -/
structure Policy (k : ℕ) where
  ev : Input k → ℕ → Test → ℝ
  const : ∀ e n c, ev e n (fun _ => c) = c
  add : ∀ e n f g, ev e n (fun S => f S + g S) = ev e n f + ev e n g
  mul : ∀ e n (a : ℝ) f, ev e n (fun S => a*f S) = a * ev e n f
  mono : ∀ e n {f g}, (∀ S, Matching e.val n S → f S ≤ g S) → ev e n f ≤ ev e n g
  causal : ∀ e d n m, (∀ j < n, e.val j = d.val j) → n ≤ m → ∀ f,
    ev e m (fun S => f (S.filter (· < n))) = ev d n f

/-- Cardinality of the accepted set, viewed as a real number. -/
def size (S : Finset ℕ) : ℝ := S.card

/-- The first n edges all have size k and no two of them coincide. -/
def Simple (e : Input k) (n : ℕ) :=
  (∀ i < n, (e.val i).card = k) ∧ Set.InjOn e.val ↑(range n)

/-- An admissibility predicate on prefixes that includes every simple k-uniform prefix. -/
structure Model (k : ℕ) where
  allowed : Input k → ℕ → Prop
  contains : ∀ e n, Simple e n → allowed e n

/-- Only simple k-uniform prefixes are used to measure the guarantee. -/
def uniformModel (k : ℕ) : Model k := ⟨Simple,fun _ _ h => h⟩

/-- All prefixes of every stream of rank at most k are allowed. -/
def rankModel (k : ℕ) : Model k := ⟨fun _ _ => True,fun _ _ _ => trivial⟩

/-- On every allowed prefix the expected cardinality is at least r times the cardinality
of every feasible matching. The policy is fixed before the stream and the horizon. -/
def Competitive (M : Model k) (P : Policy k) (r : ℝ) :=
  ∀ e n, M.allowed e n → ∀ O, Matching e.val n O → r * O.card ≤ P.ev e n size

/-- The ratios attained by at least one causal policy in the model. -/
def ratios (M : Model k) : Set ℝ := {r | ∃ P, Competitive M P r}

/-- Supremum of achievable ratios in the given model. -/
def rho (M : Model k) : ℝ := sSup (ratios M)
end Online

open Real Gain
namespace UniformGain

/-- Minimum of the costs at x, next x, ..., next^[m] x (m+1 terms). -/
def minCost (nextStep cost : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => cost x
  | m + 1, x => min (cost x) (minCost nextStep cost m (nextStep x))

/-- The function ℓ p(ℓ) from (27). -/
def benefit (k : ℕ) (l : ℝ) := l * exp (-2 * (1 + 4 * (k : ℝ) / l))

/-- The ceiling of K (4k/a)^4, written as K divided by (a/(4k))^4. -/
def pairCount (k : ℕ) (K a : ℝ) : ℕ := ⌈K / (a/(4*k))^4⌉₊

/-- The next pair threshold, using the same count M throughout one inner minimum. -/
def nextPair (k M : ℕ) (l : ℝ) : ℝ := benefit k l / (8*k*(M+1:ℝ))

/-- G(a) in (27). There are M+1 thresholds eligible for the minimum. -/
def pairMin (k : ℕ) (K a : ℝ) : ℝ :=
  let M := pairCount k K a
  minCost (nextPair k M) (benefit k) M (a^2/(64*k))

/-- d₀ in the score argument. There are k thresholds, starting at b. -/
def scoreMin (k : ℕ) (K b : ℝ) : ℝ :=
  minCost (fun a => pairMin k K a / (8*k)) (pairMin k K) (k-1) b

/-- The smaller of d₀/8 and its square, with d₀ given by the score minimum. -/
def localBound (k : ℕ) (K b : ℝ) : ℝ :=
  let t := scoreMin k K b / 8
  min t (t^2)

/-- The budget K in the structural bound, fixed by the rank. -/
def creditBound (k : ℕ) : ℝ := 400*(k:ℝ)^2*(10000*(k:ℝ)^2+(k:ℝ)^2)

/-- Starting score b for the outer minimum, fixed by the rank. -/
def firstScore (k : ℕ) : ℝ := 1/(100*(k:ℝ)^2)

/-- Denominator of (29). The term k²/d is written as (k/d) k. -/
def denominator (k : ℕ) : ℝ :=
  let d := localBound k (creditBound k) (firstScore k)
  1+100*(k:ℝ)*(3+(k/d)*k+6*k)

/-- The structural constant δₖ in equation (29). -/
def delta (k : ℕ) : ℝ := 1 / denominator k

/-- m_* = ceil (12 k / δ_k). -/
def cutoff (k : ℕ) : ℕ := ⌈12*(k:ℝ)*denominator k⌉₊

/-- The minimum in (32), with 2^(-N) written as (1/2)^N. -/
def floorGain (k : ℕ) : ℝ :=
  let M := cutoff k
  min (1/(2*denominator k)) (((1/2:ℝ)^((M*k).choose k))/M)

/-- The gain for Algorithm 2, equation (32). -/
def epsilon (k : ℕ) : ℝ := floorGain k / (129*k)
end UniformGain

open Online Filter
namespace HypergraphMatching

/-- For every fixed rank k ≥ 3 the explicit gain from (32) is positive.
A single causal policy works for all horizons, streams and matchings. -/
theorem explicitGain (k : ℕ) (hk : 3 ≤ k) :
    0 < UniformGain.epsilon k ∧
      ∃ P : Policy k, Competitive (rankModel k) P (1 / (k : ℝ) + UniformGain.epsilon k) := by
  sorry

/-- For rank at most k, the optimal ratio strictly beats greedy at k ≥ 3,
yet its product with k tends to one. -/
theorem boundedRank :
    (∀ k : ℕ, 3 ≤ k → 1 / (k : ℝ) < rho (rankModel k)) ∧
    Tendsto (fun k : ℕ => (k : ℝ) * rho (rankModel k)) atTop (nhds 1) := by
  sorry

/-- The same two conclusions hold for simple k-uniform inputs. -/
theorem uniformRank :
    (∀ k : ℕ, 3 ≤ k → 1 / (k : ℝ) < rho (uniformModel k)) ∧
    Tendsto (fun k : ℕ => (k : ℝ) * rho (uniformModel k)) atTop (nhds 1) := by
  sorry

end HypergraphMatching
