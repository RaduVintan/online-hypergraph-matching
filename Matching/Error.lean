module

public import Matching.Rate

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Gain.Stream
variable (A : Stream) (i : ℕ) {c u : ℝ}
lemma error_bound (hc : 0 ≤ c) (hu : 0 ≤ u) (t : ℝ) (ht : 0 ≤ t) :
    t*(A.next i c u).err i ≤ |u - t*A.law i (A.R i)| + 2*(|c-t*A.Q i|+1) := by
  rw [err,γ,rate_eq _ _ hc hu,next,old_law _ le_rfl,old_R,old_Q _ le_rfl]
  have h0 : (0:ℝ) ≤ |u - t*A.law i (A.R i)| + 2*(|c-t*A.Q i|+1) := by positivity
  split
  next hp =>
    obtain ⟨h1,h2⟩ := rate_ub A.kp hp
    rw [show (A.put i (rate A.k c u)).k = A.k by rfl,mul_max_of_nonneg _ _ ht,mul_zero]
    refine max_le h0 ?_
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg ht (A.qp i))
    let z := u/(c+1)
    have hz : 0 ≤ z := by unfold z; positivity
    have h4 : z*(c+1-t*A.Q i) ≤ 2*(|c-t*A.Q i|+1) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hz)
        (mul_le_mul_of_nonneg_right (by unfold z;linarith only [h1] : z ≤ 2) (by positivity : 0 ≤ |c-t*A.Q i|+1))
      linarith only [le_abs_self (c-t*A.Q i)]
    have h5 : u/(c+1)*(c+1) = u := div_mul_cancel₀ _ (by positivity)
    unfold z at h4
    linarith only [h3,h4,h5,neg_le_abs (u-t*A.law i (A.R i))]
  next => simpa using h0

lemma error_average {t : ℕ} (ht : 0 < t) :
    A.samples i t (fun c u => (A.next i c u).err i) ≤
      (A.k+3:ℝ)/√(t:ℝ) := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hs : 1 ≤ √(t:ℝ) := by simpa using sqrt_le_sqrt ht'
  have h := A.samples_mono i t (fun c u hc hu => A.error_bound i hc hu (t:ℝ) (by positivity))
  rw [samples_mul,samples_add,samples_mul,samples_add,samples_const] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < t by positivity)
  have he : (t:ℝ)*((A.k+3:ℝ)/√(t:ℝ)) = √(t:ℝ)*(A.k+3:ℝ) := by
    rw [←mul_div_assoc,div_eq_iff (by positivity),mul_right_comm,←sq,sq_sqrt (by positivity)]
  rw [he]; linarith only [h,A.dev_excess i ht,A.dev_free i ht,hs]

def copies (i : ℕ) := (i+1)^3
def budget (i : ℕ) := 1/√(copies i:ℝ)
lemma copies_pos (i) : 0 < copies i := by unfold copies;positivity
lemma budget_pos (i) : 0 ≤ budget i := by unfold budget;positivity

private lemma root_step {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (he : y^2-x^2 = 1) :
    1/y^3 ≤ 2*(1/x-1/y) := by
  have hy := hx.trans_le hxy
  have hp : 0 < y + x := by positivity
  have hi : y-x = 1/(y+x) := by rw [eq_div_iff hp.ne'];linarith only [he]
  rw [div_sub_div _ _ hx.ne' hy.ne',one_mul,mul_one,hi]
  field_simp
  have hm : (y+x)*x ≤ 2*y^2 := by nlinarith [mul_le_mul_of_nonneg_right hxy hx.le,mul_le_mul_of_nonneg_left hxy hy.le]
  linarith only [hm]
def invRoot (i : ℕ) := 1/√(i+1:ℝ)
lemma budget_step (i) : budget (i+1) ≤ 2*(invRoot i-invRoot (i+1)) := by
  let a := (i:ℝ)+1
  have ha : 0 < a := by unfold a;positivity
  have hb : 0 < a+1 := by positivity
  have h : √((a+1)^3) = (√(a+1))^3 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (√(a+1))^3),← pow_mul,mul_comm (3:ℕ),
      pow_mul,sq_sqrt hb.le]
  simp only [budget,copies,invRoot,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  rw [h]
  exact root_step (by positivity) (sqrt_le_sqrt (by linarith : a ≤ a+1))
    (by rw [sq_sqrt hb.le,sq_sqrt ha.le];ring)
lemma budget_sum (n) : ∑ j ∈ range n, budget j ≤ 3 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := sum_le_sum (s:=range n) fun j _ => budget_step j
    rw [←mul_sum,sum_range_sub' invRoot] at h
    rw [sum_range_succ']
    have hi : invRoot 0 = 1 := by norm_num [invRoot]
    have hb : budget 0 = 1 := by norm_num [budget,copies]
    have hp : 0 ≤ invRoot n := by unfold invRoot;positivity
    linarith
end Gain.Stream
