module

public import Matching.Online

@[expose] public section


/-! Independent simulations with the rates stored so far. A sample contributes
    (free indicator, excess occupation). The continuation gives the value
    of a function of their two sums. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Gain

namespace Mean
variable (P : Mean)
lemma plus_ev (f g : RV) : P (fun w => f w + g w) = P f + P g := P.add _ _
lemma minus_ev (f g : RV) : P (fun w => f w - g w) = P f - P g := P.sub _ _
lemma mul_ev (a : ℝ) (g : RV) : P (fun w => a * g w) = a*P g := P.scale _ _
end Mean

namespace Stream
variable (A : Stream) (i : ℕ)
abbrev Test := ℝ → ℝ → ℝ
def samples : ℕ → Test → ℝ
  | 0,f => f 0 0
  | t+1,f => samples t (fun c u => A.law i (fun w => f (c+A.F i w) (u+A.R i w)))

lemma free_pos (w) : 0 ≤ A.F i w := by rcases A.boolF i w with h|h <;>simp [h]
lemma free_up (w) : A.F i w ≤ 1 := by rcases A.boolF i w with h|h <;>simp [h]
lemma qu : A.Q i ≤ 1 := ((A.law i).mono (g:=fun _ => 1) (A.free_up i)).trans_eq (Mean.const _ _)
lemma rp : 0 ≤ A.law i (A.R i) := (A.law i).pos (A.posR i)
lemma samples_const (t) (a : ℝ) : A.samples i t (fun _ _ => a) = a := by
  induction t with
  | zero => rfl
  | succ t ih => rw [samples];simpa only [Mean.const] using ih
lemma samples_add (t) (f g : Test) :
    A.samples i t (fun c u => f c u + g c u) = A.samples i t f + A.samples i t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih => simp only [samples,Mean.plus_ev]; rw [ih]
lemma samples_mul (t) (a : ℝ) (f : Test) :
    A.samples i t (fun c u => a*f c u) = a*A.samples i t f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih => simp only [samples,Mean.mul_ev _ a];rw [ih]
lemma samples_sub (t) (f g : Test) :
    A.samples i t (fun c u => f c u - g c u) = A.samples i t f - A.samples i t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih => simp only [samples,Mean.minus_ev]; rw [ih]
lemma samples_mono (t) {f g : Test} (h : ∀ c u : ℝ, 0 ≤ c → 0 ≤ u → f c u ≤ g c u) :
    A.samples i t f ≤ A.samples i t g := by
  induction t generalizing f g with
  | zero => exact h _ _ le_rfl le_rfl
  | succ t ih =>
    rw [samples,samples]
    exact ih fun c u hc hu => (A.law i).mono fun w => h _ _
      (add_nonneg hc (A.free_pos i w)) (add_nonneg hu (A.posR i w))
lemma samples_congr (t) {f g : Test} (h : ∀ c u : ℝ, 0 ≤ c → 0 ≤ u → f c u = g c u) :
    A.samples i t f = A.samples i t g :=
  le_antisymm (A.samples_mono _ _ fun c u hc hu => (h c u hc hu).le)
    (A.samples_mono _ _ fun c u hc hu => (h c u hc hu).ge)
lemma exclusive (w) (h : A.F i w = 1) : A.R i w = 0 := by
  have hn : A.N i w = 0 := by by_contra he;simp [F,vacant,he] at h
  simp [R,hn,h]


lemma split_ev (g : ℝ → ℝ) :
    A.law i (fun w => g (A.F i w)) = (1-A.Q i)*g 0 + A.Q i*g 1 := by
  have h : (fun w => g (A.F i w)) = fun w => g 0 + (g 1-g 0)*A.F i w := by
    funext w; rcases A.boolF i w with H|H <;> rw [H] <;> ring
  rw [h,Mean.plus_ev,Mean.mul_ev,Mean.const,Q];ring

lemma sim_excess (g : ℝ → ℝ) (c u : ℝ) :
    A.law i (fun w => (u+A.R i w)*g (c+A.F i w+1)) =
      (1-A.Q i)*(u*g (c+1)) + A.Q i*(u*g (c+1+1)) + A.law i (A.R i)*g (c+1) := by
  have h : (fun w => (u+A.R i w)*g (c+A.F i w+1)) =
      fun w => u*g (c+A.F i w+1) + g (c+1)*A.R i w := by
    funext w
    rcases A.boolF i w with H|H
    · rw [H,add_zero];ring
    · rw [A.exclusive i _ H]; ring
  rw [h,Mean.plus_ev,Mean.mul_ev _ (g _),A.split_ev i (fun x => u*g (c+x+1)),add_zero,mul_comm (g _)]

lemma sim_count (g : ℝ → ℝ) (c : ℝ) :
    A.law i (fun w => (c+A.F i w)*g (c+A.F i w)) =
      (1-A.Q i)*(c*g c) + A.Q i*(c*g (c+1)) + A.Q i*g (c+1) := by
  rw [A.split_ev i (fun x => (c+x)*g (c+x)),add_zero];ring

/-- A size-bias identity. This avoids any integration or division by Q. -/
lemma size_bias (t : ℕ) (g : ℝ → ℝ) :
    A.Q i * A.samples i t (fun c u => u*g (c+1)) =
    A.law i (A.R i) * A.samples i t (fun c _ => c*g c) := by
  induction t generalizing g with
  | zero => simp [samples]
  | succ t ih =>
    rw [samples,samples]
    simp only [A.sim_excess i g,A.sim_count i g]
    rw [samples_add,samples_add,samples_mul,samples_mul,samples_mul,
        samples_add,samples_add,samples_mul,samples_mul,samples_mul]
    have h := ih (fun x => g (x+1))
    linear_combination (1-A.Q i)*(ih g) + A.Q i*h

theorem ratio_le (t) :
    A.Q i * A.samples i t (fun c u => u/(c+1)) ≤ A.law i (A.R i) := by
  simp only [div_eq_mul_inv]
  rw [A.size_bias i t (fun x => x⁻¹)]
  apply mul_le_of_le_one_right (A.rp i)
  rw [← A.samples_const i t 1]
  apply samples_mono
  intro c _ _ _
  by_cases h : c = 0
  · simp [h]
  · exact (mul_inv_cancel₀ h).le
end Stream
end Gain
