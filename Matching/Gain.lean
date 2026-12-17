module

public import Matching.Local

@[expose] public section


open Finset Real
open scoped Classical
noncomputable section
namespace Gain.Stream

/-- Robust estimate for every fixed schedule, including zero probabilities. -/
lemma surplus (k : ℕ) (h3 : 3 ≤ k) :
    ∃ L : ℝ, 0 < L ∧ ∀ A : Stream, A.k = k → ∀ n O, A.Opt n O →
      (O.card:ℝ) ≤ L * (A.deficit n O + A.Λ n) := by
  let C := 10000*(k:ℝ)^2+(k:ℝ)^2
  let K := 400*k^2*C
  let b := 1/(100*(k:ℝ)^2)
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hc : 0 < C := by unfold C; positivity
  have hp : 0 < K := by unfold K; positivity
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨W,hw,h⟩ := charge k h3 K b hp hb
  refine ⟨1+100*k*(3+W*k+6*k),by positivity,fun A he n O ho => ?_⟩
  obtain ⟨y,H⟩ := A.directions ho
  have hu := sum_le_sum (fun f hf => h A he n O y H f hf)
  rw [← sum_biUnion ho.2, sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,
    ←sum_biUnion ho.2,sum_const,nsmul_eq_mul] at hu
  have ht := A.total_credit H
  have hl := A.total_loss ho
  have h0 := (A.base ho).1.trans (A.base ho).2
  have hn := A.total_noise ho
  have hm := H.mass
  rw [he] at hm h0 hl hn
  rw [show A.C = C by unfold Stream.C D C; rw [he], he] at ht
  have ha := mul_le_mul_of_nonneg_left ht (show 0 ≤ k/K by positivity)
  have h1 := mul_le_mul_of_nonneg_right h0 (show 0 ≤ k*b by positivity)
  have h2 := mul_le_mul_of_nonneg_left (add_le_add hl hn) hw.le
  have hs := hm.trans hu
  have hx : 0 ≤ A.X n := sum_nonneg (fun _ _ => A.xp _)
  rw [show (k:ℝ)/K * (4*C*(k*A.X n)) = A.X n/100 by unfold K;field_simp; ring] at ha
  rw [show (k:ℝ)*A.X n * (k*b) = A.X n/100 by unfold b;field_simp] at h1
  rw [←mul_sum,sum_add_distrib] at hs
  unfold U at ha
  have hd := A.def_pos ho
  have hp := A.Λp n
  have hu' : (k:ℝ)*b ≤ 1 := by
    unfold b
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have h3' : (3:ℝ) ≤ k := by exact_mod_cast h3
    nlinarith
  have h3' : (k:ℝ)*A.X n - O.card ≤ A.deficit n O := by
    unfold deficit;rw [he]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg fun i _ => A.Wp n i))
  have h4 : A.X n/100 ≤ (3+W*k+6*k)*(A.deficit n O+A.Λ n) := by
    linarith only [hs,ha,h1,h2,hx,hd,hp,h3',mul_le_of_le_one_right hd hu',mul_nonneg hk.le hd]
  linarith only [mul_le_mul_of_nonneg_left h4 hk.le,h0,hp]

end Gain.Stream
#print axioms Gain.Stream.surplus
