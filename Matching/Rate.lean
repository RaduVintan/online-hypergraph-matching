module

public import Matching.Deviation

@[expose] public section


/-! The proposal is rounded upward on the smallest power-of-two grid
    of size at least 64k. All rates stay in the range of the structural
    estimate, so the generic clipping operation is inactive. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Gain
lemma grid_exists (k : ℕ) : ∃ d : ℕ, 64*k ≤ 2^d := ⟨_, Nat.lt_two_pow_self.le⟩
def bits (k : ℕ) := Nat.find (grid_exists k)
def grid (k : ℕ) : ℝ := 2^bits k
lemma grid_pos (k) : 0 < grid k := by unfold grid;positivity
lemma grid_ge (k : ℕ) : 64*(k:ℝ) ≤ grid k := by
  have h : 64*k ≤ 2^bits k := Nat.find_spec (grid_exists k)
  unfold grid; exact_mod_cast h

def ideal (k : ℕ) (c u : ℝ) := max 0 (1+1/64-u/(c+1)) / k
def rate (k : ℕ) (c u : ℝ) := (⌈grid k * ideal k c u⌉₊:ℝ) / grid k

lemma rate_pos (k c u) : 0 ≤ rate k c u := div_nonneg (by positivity) (grid_pos k).le
lemma rate_lb {k : ℕ} (hk : (0:ℝ) < k) (c u) : 1+1/64-u/(c+1) ≤ k*rate k c u := by
  have h : ideal k c u ≤ rate k c u := by
    rw [rate,le_div_iff₀ (grid_pos _),mul_comm];exact Nat.le_ceil _
  exact (le_max_right _ _).trans ((div_le_iff₀ hk).mp h |>.trans_eq (mul_comm _ _))
lemma rate_ub {k : ℕ} (hk : (0:ℝ) < k) {c u : ℝ} (hp : 0 < rate k c u) :
    u/(c+1) < 1+1/64 ∧ (k:ℝ)*rate k c u ≤ 1+1/32-u/(c+1) := by
  have h : u/(c+1) < 1+1/64 := by
    by_contra! hn
    rw [rate,ideal,max_eq_left (sub_nonpos.mpr hn)] at hp; simp at hp
  refine ⟨h,?_⟩
  have hi : 0 ≤ ideal k c u := div_nonneg (le_max_left _ _) hk.le
  have g := grid_pos k
  have h1 : rate k c u ≤ ideal k c u + 1/grid k := by
    rw [rate,div_le_iff₀ g,add_mul,div_mul_cancel₀ _ g.ne',mul_comm (ideal _ _ _)]
    exact (Nat.ceil_lt_add_one (mul_nonneg g.le hi)).le
  have h2 := mul_le_mul_of_nonneg_left h1 hk.le
  have h3 : (k:ℝ)*(1/grid k) ≤ 1/64 := by
    rw [← mul_div_assoc,div_le_iff₀ g];linarith only [grid_ge k]
  rw [mul_add,ideal,max_eq_right (sub_nonneg.mpr h.le),mul_div_cancel₀ _ hk.ne'] at h2
  linarith

namespace Stream
variable (A : Stream) (i : ℕ) {c u : ℝ}
def next (i : ℕ) (c u : ℝ) := A.put i (rate A.k c u)
lemma rate_eq (hc : 0 ≤ c) (hu : 0 ≤ u) : (A.next i c u).b i = rate A.k c u := by
  have h : rate A.k c u ≤ (1+1/32)/A.k := by
    rw [le_div_iff₀ A.kp,mul_comm]
    rcases (rate_pos A.k c u).eq_or_lt with he|hp
    · rw [←he];norm_num
    · exact (rate_ub A.kp hp).2.trans (sub_le_self _ (by positivity))
  simp only [next,b,put,Function.update_self,min_eq_left h,max_eq_right (rate_pos _ _ _)]

lemma slack_lb (hc : 0 ≤ c) (hu : 0 ≤ u) :
    A.law i (A.R i) - A.Q i*(u/(c+1)) ≤ (A.next i c u).slack i := by
  rw [slack,x,rate_eq _ _ hc hu,next,old_law _ le_rfl,old_R,old_Q _ le_rfl]
  change _ ≤ _ + (A.k:ℝ) * _ - _
  linarith only [mul_le_mul_of_nonneg_right (rate_lb A.kp c u) (A.qp i)]
lemma slack_average (t) : 0 ≤ A.samples i t (fun c u => (A.next i c u).slack i) := by
  apply le_trans _ (A.samples_mono i t (fun c u hc hu => A.slack_lb i hc hu))
  rw [samples_sub,samples_const,samples_mul]
  exact sub_nonneg.mpr (A.ratio_le i t)
end Stream
end Gain
