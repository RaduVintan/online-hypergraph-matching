module

public import Matching.Transport

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section
namespace Online
open Batch
variable {k : ℕ} {ε : ℝ}

/-- A hard distribution against the batch model gives an upper bound for
    every competitive policy in the original edge-arrival model. -/
theorem competitive_le (h : Hard k ε) (M : Model k) (L : Policy k) {r : ℝ}
    (hr : Competitive M L r) : r ≤ (1+ε)/k := by
  obtain ⟨T,q,P,V,ip,iv,G,ht,hq,hk,ho,hu⟩ := h
  have : NeZero q := ⟨by omega⟩
  have hp : (0:ℝ) < Fintype.card (Hist T q) := by exact_mod_cast Fintype.card_pos
  have hh : (0:ℝ) < T := by exact_mod_cast ht
  have h1 (w : Hist T q) : r*T ≤ payoff (induced G hk L) w := by
    obtain ⟨S,hm,hS⟩ := (ho w).1
    have he := hr _ _ (M.contains _ _ (simple G hk w)) _ (backward_match G w hm)
    rw [card_image_of_injective _ idx_inj,hS] at he
    rw [value]
    exact he
  apply le_of_mul_le_mul_right _ hh
  refine le_trans ?_ (hu _ (induced_legal G hk L))
  rw [le_div_iff₀ hp,mul_comm]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun w _ => h1 w)

/-- Equivalent single-input formulation. The input can depend on the policy
    but is fixed independently of its private randomness. -/
theorem fixed_input (h : Hard k ε) (L : Policy k) :
    ∃ (e : Input k) (n : ℕ) (O : Finset ℕ), Simple e n ∧ Gain.Matching e.val n O ∧
      0 < O.card ∧ (∀ S, Gain.Matching e.val n S → S.card ≤ O.card) ∧
      L.ev e n size ≤ (1+ε)/k * O.card := by
  obtain ⟨T,q,P,V,ip,iv,G,ht,hq,hk,ho,hu⟩ := h
  have : NeZero q := ⟨by omega⟩
  have hp : (0:ℝ) < Fintype.card (Hist T q) := by exact_mod_cast Fintype.card_pos
  have h0 : ∃ w, payoff (induced G hk L) w ≤ (1+ε)/k * T := by
    by_contra! hn
    have h1 := sum_lt_sum_of_nonempty (univ_nonempty (α:=Hist T q)) (fun w _ => hn w)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at h1
    exact not_le_of_gt h1 ((div_le_iff₀ hp).mp (hu _ (induced_legal G hk L)))
  obtain ⟨w,hw⟩ := h0
  obtain ⟨S,hm,hS⟩ := (ho w).1
  refine ⟨input G hk w,T*q,S.image idx,simple G hk w,backward_match G w hm,?_⟩
  rw [card_image_of_injective _ idx_inj,hS,←value]
  refine ⟨ht,fun O hO => ?_,hw⟩
  rw [←size_positions hO.1]
  exact (ho w).2 _ (forward_match G w hO)

theorem upper (ε : ℝ) (he : 0 < ε) : ∃ N, ∀ k ≥ N, ∀ M : Model k, rho M ≤ (1+ε)/k := by
  obtain ⟨N,h⟩ := upper_bound ε he
  refine ⟨max N 3,fun k hk M => ?_⟩
  obtain ⟨ε',_,hε'⟩ := positive_gain ((le_max_right _ _).trans hk) M
  refine csSup_le (show (ratios M).Nonempty from ⟨_,_,hε'⟩) ?_
  rintro r ⟨L,hL⟩
  exact competitive_le (h k ((le_max_left _ _).trans hk)) M L hL

/-- Both bounds refer to the same supremum over randomized policies. -/
theorem limit (M : ∀ k, Model k) :
    Tendsto (fun k : ℕ => (k:ℝ)*rho (M k)) atTop (nhds 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,h⟩ := upper (ε/2) (by positivity)
  refine eventually_atTop.mpr ⟨max N 3, fun k hk => ?_⟩
  have h3 : 3 ≤ k := (le_max_right _ _).trans hk
  have hp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 := (div_lt_iff₀ hp).mp (above_greedy h3 (M k))
  have h2 := (le_div_iff₀ hp).mp (h k ((le_max_left _ _).trans hk) (M k))
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [h1,h2,he]

theorem uniform_rank :
    (∀ k : ℕ, 3 ≤ k → 1/(k:ℝ) < rho (uniformModel k)) ∧
    Tendsto (fun k : ℕ => (k:ℝ)*rho (uniformModel k)) atTop (nhds 1) :=
  ⟨fun _ h => above_greedy h _,limit uniformModel⟩

theorem bounded_rank :
    (∀ k : ℕ, 3 ≤ k → 1/(k:ℝ) < rho (rankModel k)) ∧
    Tendsto (fun k : ℕ => (k:ℝ)*rho (rankModel k)) atTop (nhds 1) :=
  ⟨fun _ h => above_greedy h _,limit rankModel⟩
end Online
#print axioms Online.upper
#print axioms Online.fixed_input
#print axioms Online.uniform_rank
#print axioms Online.bounded_rank
