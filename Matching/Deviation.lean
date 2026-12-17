module

public import Matching.Samples

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Gain
namespace Mean
variable (P : Mean)
lemma shift_sq {x : RV} {m a : ℝ} (hm : P x = m) (h : ∀ w, x w ^ 2 ≤ a^2)
    (d : ℝ) : P (fun w => (d + x w - m)^2) ≤ d^2 + a^2 := by
  have he : (fun w => (d + x w - m)^2) =
      fun w => ((d-m)^2 + (2*(d-m))*x w) + x w^2 := by funext w; ring
  have hu : P (fun w => x w^2) ≤ a^2 :=
    (P.mono (g:=fun _ => a^2) h).trans_eq (P.const _)
  rw [he,plus_ev,plus_ev,mul_ev,const,hm]
  nlinarith only [hu,sq_nonneg m]
end Mean
namespace Stream
variable (A : Stream) (i : ℕ) {p : Test} {x : RV} {m a : ℝ}
lemma variance (t : ℕ) (h : ∀ c u w, p (c+A.F i w) (u+A.R i w) = p c u + x w)
    (hz : p 0 0 = 0) (hm : A.law i x = m) (hu : ∀ w, x w^2 ≤ a^2) :
    A.samples i t (fun c u => (p c u - t*m)^2) ≤ t*a^2 := by
  induction t with
  | zero => simp [samples,hz]
  | succ t ih =>
    rw [samples]
    have h1 (c u : ℝ) : A.law i (fun w => (p (c+A.F i w) (u+A.R i w)-↑(t+1)*m)^2) ≤
        (p c u - t*m)^2 + a^2 := by
      have hid (w) : p (c+A.F i w) (u+A.R i w)-↑(t+1)*m =
          (p c u - t*m) + x w - m := by rw [h,Nat.cast_add,Nat.cast_one];ring
      simp only [hid]
      exact (A.law i).shift_sq hm hu _
    refine (A.samples_mono i t (fun c u _ _ => h1 c u)).trans ?_
    rw [samples_add,samples_const,Nat.cast_add,Nat.cast_one];linarith only [ih]

lemma deviation {t : ℕ} (ht : 0 < t) (ha : 0 < a)
    (h : ∀ c u w, p (c+A.F i w) (u+A.R i w) = p c u + x w)
    (hz : p 0 0 = 0) (hm : A.law i x = m) (hu : ∀ w, x w^2 ≤ a^2) :
    A.samples i t (fun c u => |p c u - t*m|) ≤ √(t:ℝ)*a := by
  let b := √(t:ℝ)*a
  have hb : 0 < b := by unfold b;positivity
  have hv := A.variance i t h hz hm hu
  have h1 (c u : ℝ) : 2*b*|p c u - t*m| ≤ (p c u - t*m)^2 + b^2 := by
    have he := sq_abs (p c u - t*m)
    nlinarith only [he,sq_nonneg (|p c u - t*m| - b)]
  have h2 := A.samples_mono i t (fun c u _ _ => h1 c u)
  rw [samples_mul,samples_add,samples_const] at h2
  change _ ≤ b
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*b)
  have eq : b^2 = t*a^2 := by unfold b;rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [eq,h2,hv]

lemma dev_excess {t : ℕ} (ht : 0 < t) :
    A.samples i t (fun _ u => |u - t*A.law i (A.R i)|) ≤ √(t:ℝ)*(A.k-1) := by
  exact A.deviation i (p:=fun _ u => u) (x:=A.R i) ht (by linarith [A.k3]) (by intros;rfl)
    rfl rfl (fun w => pow_le_pow_left₀ (A.posR i w) (A.upR i w) _)
lemma dev_free {t : ℕ} (ht : 0 < t) :
    A.samples i t (fun c _ => |c - t*A.Q i|) ≤ √(t:ℝ) := by
  simpa using A.deviation i (p:=fun c _ => c) (x:=A.F i) (m:=A.Q i) ht (by norm_num : (0:ℝ) < 1)
    (by intros;rfl) rfl rfl (fun w => pow_le_pow_left₀ (A.free_pos i w) (A.free_up i w) _)
end Stream
end Gain
