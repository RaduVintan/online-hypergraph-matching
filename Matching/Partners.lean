module

public import Matching.Signals

@[expose] public section


/-! Simultaneous prefix estimates. The increments of any one occupation
    indicator have disjoint supports, giving a fourth-power maximal bound. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Gain.Stream
variable (A : Stream) {n i j t : ℕ} {O : Finset ℕ} {y : ℕ → RV}

def Zt (n t v : ℕ) := A.law n (A.I t v)
def inc (i u : ℕ) := A.I (i+1) u - A.I i u
def dz (n i u : ℕ) := A.law n (A.inc i u)
def left (n i v : ℕ) := A.Z n v - A.Zt n i v
def corr (n : ℕ) (g : RV) (t u : ℕ) := (A.law n).ip (A.I t u) g
def fee2 (n : ℕ) (g : RV) (u : ℕ) :=
  ∑ i ∈ range n, (A.corr n g (i+1) u + A.corr n g i u)^2 * A.dz n i u
def credit (n : ℕ) (g : RV) := ∑ u ∈ A.V n, A.fee2 n g u
def partners (n : ℕ) (g : RV) (τ : ℝ) :=
  (A.V n).filter fun u => ∃ t ≤ n, τ ≤ |A.corr n g t u|

lemma I_diff (n v : ℕ) (h : i ≤ j) :
    (A.law n).ip (A.I j v-A.I i v) (A.I j v-A.I i v) = A.Zt n j v - A.Zt n i v := by
  have he : (A.I j v - A.I i v)*(A.I j v - A.I i v) = A.I j v - A.I i v := by
    ext w
    have ha := A.monoI h v w
    simp only [Pi.mul_apply,Pi.sub_apply]
    rcases A.boolI i v w with h1|h1 <;> rcases A.boolI j v w with h2|h2 <;> nlinarith
  rw [Mean.ip,he,Mean.sub]; rfl
lemma dz_pos (n i u) : 0 ≤ A.dz n i u := by
  unfold dz inc; rw [Mean.sub]
  exact sub_nonneg.mpr ((A.law n).mono (A.monoI (Nat.le_succ _) _))
lemma dz_eq (hi : i < n) (v) : A.dz n i v = if v ∈ A.e i then A.x i else 0 := by
  rw [dz, inc, A.update,add_sub_cancel_left]
  split
  · exact A.paid hi
  · exact Mean.zero _
lemma inc_off (n u : ℕ) (h : i ≠ j) : (A.law n).ip (A.inc i u) (A.inc j u) = 0 := by
  have hz (i j : ℕ) (lt : i < j) : A.inc i u * A.inc j u = 0 := by
    ext w; simp only [inc,Pi.mul_apply,Pi.sub_apply,Pi.zero_apply]
    have h1 := A.monoI (Nat.le_succ i) u w
    have h2 := A.monoI lt u w
    have h3 := A.monoI (Nat.le_succ j) u w
    rcases A.boolI (i+1) u w with h0|h0
    · rw [h0,show A.I i u w = 0 by linarith [A.posI i u w]]; ring
    · rw [show A.I (j+1) u w = A.I j u w by linarith [A.upI (j+1) u w]];ring
  rw [Mean.ip]
  rcases lt_or_gt_of_ne h with lt|gt
  · rw [hz i j lt,Mean.zero]
  · rw [mul_comm,hz j i gt,Mean.zero]

lemma fee2_pos (n g u) : 0 ≤ A.fee2 n g u :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (A.dz_pos _ _ _)
lemma credit_pos (n g) : 0 ≤ A.credit n g := sum_nonneg fun _ _ => A.fee2_pos _ _ _
lemma maximal (ht : t ≤ n) (g : RV) (hg : (A.law n).ip g g ≤ 1) (u : ℕ) :
    (A.corr n g t u ^2)^2 ≤ A.fee2 n g u := by
  let c := fun i => A.corr n g i u
  let d := fun i => c (i+1)+c i
  let z := fun i => d i • A.inc i u
  let P := A.law n
  have he : P.ip (∑ i ∈ range t, z i) g = c t ^2 := by
    rw [Mean.iSum]
    have H (i) (_ : i ∈ range t) : P.ip (z i) g = c (i+1)^2 - c i ^2 := by
      unfold z inc d c corr P; rw [Mean.sm,Mean.minus]; ring
    rw [sum_congr rfl H, sum_range_sub (fun i => c i ^2)]
    simp [c,corr]
  have ho (i) (_:i ∈ range t) (j) (_:j ∈ range t) (hne : i ≠ j) : P.ip (z i) (z j) = 0 := by
    simp [P,z,Mean.sm,Mean.smR,A.inc_off n u hne]
  have hh (i) (_:i ∈ range t) : P.ip (z i) (z i) = d i ^2 * A.dz n i u := by
    unfold P z dz inc
    rw [Mean.sm,Mean.smR,A.I_diff n u (Nat.le_succ i),Mean.sub]; unfold Zt; ring
  have H := P.cs_one hg (∑ i ∈ range t, z i)
  rw [he,P.orthogonal_sum _ _ ho,sum_congr rfl hh] at H
  exact H.trans (sum_le_sum_of_subset_of_nonneg (range_mono ht)
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (A.dz_pos _ _ _)))

lemma short_list (n : ℕ) (g : RV) (hg : (A.law n).ip g g ≤ 1) {τ : ℝ} (hp : 0 < τ) :
    ((A.partners n g τ).card:ℝ)*τ^4 ≤ A.credit n g := by
  have h (u) (hu : u ∈ A.partners n g τ) : τ^4 ≤ A.fee2 n g u := by
    obtain ⟨t,ht,hc⟩ := (mem_filter.mp hu).2
    have h' := pow_le_pow_left₀ hp.le hc 4
    rw [show |A.corr n g t u|^4 = (A.corr n g t u^2)^2 by rw [←sq_abs (A.corr n g t u)];ring] at h'
    exact h'.trans (A.maximal ht g hg u)
  have H := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at H
  exact H.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => A.fee2_pos _ _ _))

lemma norm_prefix (n t u) : (A.law n).ip (A.I t u) (A.I t u) ≤ 1 := by
  rw [Mean.ip,A.idemI]
  exact ((A.law n).mono (g:=1) (A.upI _ _)).trans (A.law n).one.le

lemma total_credit (H : A.Directions n O y) :
    ∑ v ∈ A.U O, A.credit n (y v) ≤ 4*A.C*((A.k:ℝ)*A.X n) := by
  have hc : 0 ≤ A.C := by unfold C D; positivity
  have he (u i) : (∑ v ∈ A.U O,
       (A.corr n (y v) (i+1) u + A.corr n (y v) i u)^2) ≤ 4*A.C := by
    have h (t) : ∑ v ∈ A.U O, A.corr n (y v) t u ^2 ≤ A.C :=
      (H.bessel (A.I t u)).trans (mul_le_of_le_one_right hc (A.norm_prefix _ _ _))
    have hu (v) (_ : v ∈ A.U O) :
        (A.corr n (y v) (i+1) u+A.corr n (y v) i u)^2 ≤
        2*A.corr n (y v) (i+1) u ^2+2*A.corr n (y v) i u ^2 := by
      nlinarith [sq_nonneg (A.corr n (y v) (i+1) u-A.corr n (y v) i u)]
    have hh := sum_le_sum hu
    rw [sum_add_distrib,←mul_sum,←mul_sum] at hh
    linarith only [hh,h i,h (i+1)]
  unfold credit fee2
  rw [sum_comm,← A.total n,mul_sum]
  apply sum_le_sum
  intro u _
  have hs : A.Z n u = ∑ i ∈ range n, A.dz n i u := by
    simp only [dz,inc,Mean.sub,sum_range_sub (fun i => A.law n (A.I i u))]
    simp [Z]
  rw [hs,mul_sum,sum_comm]
  apply sum_le_sum; intro i _
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (he u i) (A.dz_pos _ _ _)
end Gain.Stream
