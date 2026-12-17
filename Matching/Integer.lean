module

public import Matching.Main

@[expose] public section


/-! An integer implementation of a proposal given the counts and grid size.
    Natural subtraction clips negative numerators at zero. -/
open Finset
open scoped Classical
namespace Gain
def cutoff (D k c u : ℕ) : ℕ :=
  let a := D * (65*(c+1)-64*u)
  let d := 64*k*(c+1)
  (a+d-1)/d

noncomputable section
lemma ceil_ratio (a d : ℕ) (hd : 0 < d) :
    ⌈(a:ℝ) / d⌉₊ = (a+d-1)/d := by
  have iff (n : ℕ) : ⌈(a:ℝ) / d⌉₊ ≤ n ↔ (a+d-1)/d ≤ n := by
    rw [Nat.ceil_le,div_le_iff₀ (by positivity),Nat.div_le_iff_le_mul hd,← Nat.cast_mul,Nat.cast_le]
    omega
  exact le_antisymm ((iff _).mpr le_rfl) ((iff _).mp le_rfl)

lemma cast_trunc (a b : ℕ) : ((a-b:ℕ):ℝ) = max 0 ((a:ℝ)-b) := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr h))]

lemma cutoff_eq {k : ℕ} (hk : 3 ≤ k) (c u : ℕ) :
    cutoff (2^bits k) k c u = ⌈grid k * ideal k c u⌉₊ := by
  have hp : 0 < k := by omega
  unfold cutoff
  dsimp only
  rw [←ceil_ratio _ _ (by positivity)]
  congr 1
  rw [Nat.cast_mul,cast_trunc]
  unfold grid ideal
  push_cast
  have he : 65*((c:ℝ)+1)-64*u = (64*((c:ℝ)+1)) * (1+1/64-u/(c+1:ℝ)) := by
    have h := div_mul_cancel₀ (u:ℝ) (by positivity : (c+1:ℝ) ≠ 0)
    linarith only [h]
  have hm (x : ℝ) : max 0 (64*((c:ℝ)+1)*x) = 64*((c:ℝ)+1)*max 0 x := by
    rw [mul_max_of_nonneg _ _ (by positivity),mul_zero]
  rw [he,hm]
  have hp2 : 0 < (c+1:ℝ) := by positivity
  field_simp

lemma grid_size {k : ℕ} (hk : 3 ≤ k) :
    64*k ≤ 2^bits k ∧ 2^bits k < 128*k := by
  have h : 64*k ≤ 2^bits k := Nat.find_spec (grid_exists _)
  refine ⟨h,?_⟩
  cases he : bits k with
  | zero => simp;omega
  | succ j =>
    have hj := Nat.find_min (grid_exists k) (show j < bits k by omega)
    rw [pow_succ];omega

lemma cutoff_le {k : ℕ} (hk : 3 ≤ k) (c u : ℕ) :
    cutoff (2^bits k) k c u ≤ 2^bits k := by
  rw [cutoff_eq hk]
  have hp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h : rate k c u ≤ 1 := by
    rcases (rate_pos k c u).eq_or_lt with hz|hz
    · rw [←hz];norm_num
    have hu := (rate_ub hp hz).2
    have h3 : (3:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [hu,mul_le_mul_of_nonneg_right h3 hz.le,
      (by positivity : (0:ℝ) ≤ u/(c+1:ℝ))]
  rw [rate,div_le_iff₀ (grid_pos _),one_mul,grid] at h
  rw [← Nat.cast_le (α:=ℝ)];push_cast;exact h

theorem uniform_draw {k : ℕ} (hk : 3 ≤ k) (c u : ℕ) :
    (((range (2^bits k)).filter (fun j => j < cutoff (2^bits k) k c u)).card:ℝ) /
      (2:ℝ)^bits k = rate k c u := by
  have he : (range (2^bits k)).filter (fun j => j < cutoff (2^bits k) k c u) =
      range (cutoff (2^bits k) k c u) := by
    ext i
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp (fun h => lt_of_lt_of_le h (cutoff_le hk c u))
  rw [he,card_range,cutoff_eq hk];rfl
end
end Gain

namespace Gain.Stream
noncomputable section
variable (A : Stream) (i : ℕ)
lemma one_sample (w : Ω) : ∃ c u : ℕ, c ≤ 1 ∧ u ≤ A.k ∧
    A.F i w = c ∧ A.R i w = u := by
  let s := (A.e i).filter fun v => A.I i v w = 1
  have hn : A.N i w = (s.card:ℝ) := by
    rw [N,Finset.sum_apply,show s = _ from rfl,card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro v _
    rcases A.boolI i v w with h|h <;> simp [h]
  have hu : s.card ≤ A.k := (card_le_card (filter_subset _ _)).trans_eq (A.rank i)
  by_cases h : s.card = 0
  · exact ⟨1,0,le_rfl,Nat.zero_le _,by simp [F,vacant,hn,h],by simp [R,F,vacant,hn,h]⟩
  · refine ⟨0,s.card-1,by omega,by omega,by simp [F,vacant,hn,h],?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ s.card)]
    simp [R,F,vacant,hn,h]

/-- Changing the continuation away from attainable integer counts
    cannot change its expectation. -/
lemma integer_counts (t) (f g : Test)
    (h : ∀ c u : ℕ, c ≤ t → u ≤ t*A.k → f c u = g c u) :
    A.samples i t f = A.samples i t g := by
  induction t generalizing f g with
  | zero => simpa only [samples,Nat.cast_zero] using h 0 0 le_rfl (Nat.zero_le _)
  | succ t ih =>
    rw [samples,samples]
    apply ih
    intro c u hc hu
    apply congrArg (A.law i).ev
    funext w
    obtain ⟨a,b,ha,hb,hf,hr⟩ := A.one_sample i w
    rw [hf,hr,←Nat.cast_add,←Nat.cast_add]
    exact h _ _ (by omega) (by rw [Nat.succ_mul];omega)

theorem integer_step (f : Value) :
    step i f A = A.samples i (trials i) (fun c u =>
      f (A.put i ((cutoff (2^bits A.k) A.k ⌊c⌋₊ ⌊u⌋₊ : ℕ) / grid A.k))) := by
  apply integer_counts
  intro c u _ _
  simp only [Nat.floor_natCast,next,rate,cutoff_eq A.rank3]
end
end Gain.Stream
#print axioms Gain.Stream.integer_step
#print axioms Gain.uniform_draw
