module

public import Matching.Small

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Gain.Stream
variable (A : Stream) {n i : ℕ} {O : Finset ℕ}

def value (n : ℕ) : ℝ := A.plan n (fun B => B.law n (fun w => ((B.output n w).card:ℝ)))
lemma value_eq (n) : A.value n = A.plan n (fun B => B.X n) := by
  apply plan_congr
  intro s
  let B := A.schedule s
  have h : (fun w => ((B.output n w).card:ℝ)) = ∑ i ∈ range n, B.take i := funext (B.output_size n)
  exact (congrArg (B.law n).ev h).trans (B.objective n)

lemma robust_gain (k : ℕ) (h3 : 3 ≤ k) : ∃ d : ℝ, 0 < d ∧
    ∀ A : Stream, A.k = k → ∀ n O, A.Opt n O → Set.InjOn A.e ↑(range n) →
    d*O.card ≤ A.plan n (fun B => B.deficit n O) := by
  obtain ⟨L,hp,h⟩ := surplus k h3
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let M := ⌈12*(k:ℝ)*L⌉₊
  have hm : 12*(k:ℝ)*L ≤ M := Nat.le_ceil _
  have hm' : 0 < (M:ℝ) := lt_of_lt_of_le (by positivity) hm
  let z := (1/2:ℝ)^((M*k).choose k)
  have hz : 0 < z := by unfold z;positivity
  refine ⟨min (1/(2*L)) (z/M),lt_min (by positivity) (by positivity),fun A he n O ho hs => ?_⟩
  by_cases hO : O.Nonempty
  · by_cases hsize : O.card ≤ M
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ (O.card:ℝ))).trans ?_
      have h1 : z/M * O.card ≤ z := by
        apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsize) (by positivity : 0 ≤ z/M)).trans
        rw [div_mul_cancel₀ _ hm'.ne']
      refine h1.trans ((A.plan_const n z).ge.trans (A.plan_mono n ?_))
      intro s
      have hx := (A.schedule s).small (O:=O) (n:=n) ho hO hs hsize
      rw [show (A.schedule s).k = k from he] at hx
      exact hx
    · have h1 : (M:ℝ) ≤ O.card := Nat.cast_le.mpr (le_of_not_ge hsize)
      have h2 : A.plan n (fun _ => (O.card:ℝ)) ≤
          A.plan n (fun B => L*(B.deficit n O + B.Λ n)) :=
        A.plan_mono n (fun s => h (A.schedule s) he n O ho)
      rw [plan_const,plan_mul,plan_add] at h2
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ (O.card:ℝ))).trans ?_
      have he' := A.expected_error n
      rw [he] at he'
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [h2,h1,hm,mul_le_mul_of_nonneg_left he' hp.le]
  · rw [not_nonempty_iff_eq_empty.mp hO,card_empty,Nat.cast_zero,mul_zero]
    rw [not_nonempty_iff_eq_empty.mp hO] at ho
    exact (A.plan_const n 0).ge.trans (A.plan_mono n fun s => (A.schedule s).def_pos ho)

theorem sampled_gain (k : ℕ) (h3 : 3 ≤ k) : ∃ ε : ℝ, 0 < ε ∧
    ∀ A : Stream, A.k = k → ∀ n O, A.Opt n O → Set.InjOn A.e ↑(range n) →
    (1/(k:ℝ)+ε)*O.card ≤ A.value n := by
  obtain ⟨d,hp,h⟩ := robust_gain k h3
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨d/(129*k),by positivity,fun A he n O ho hs => ?_⟩
  have H := (h A he n O ho hs).trans (A.expected_deficit ho)
  rw [he] at H
  rw [value_eq]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 129*k)
  rw [←mul_assoc,show (129:ℝ)*k*(1/k+d/(129*k)) = 129+d by field_simp]
  linarith only [H]

theorem simulation_count (n : ℕ) :
    (∑ i ∈ range n, trials i * i) ≤ n^5 := by
  have h : ∀ i ∈ range n, trials i * i ≤ n^3*n := by
    intro i hi
    rw [trials_eq,copies]
    have ht := mem_range.mp hi
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ht _) ht.le
  have he := sum_le_sum h
  rw [sum_const,smul_eq_mul,card_range] at he
  exact he.trans_eq (by ring)
end Gain.Stream
#print axioms Gain.Stream.sampled_gain
#print axioms Gain.Stream.simulation_count
