module

public import Matching.Partners

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Gain.Stream
variable (A : Stream) {n i j t v u : ℕ}

def pair (n v u : ℕ) := ∑ i ∈ range n, if v ∈ A.e i ∧ u ∈ A.e i then A.x i else 0
lemma pair_pos (n v u) : 0 ≤ A.pair n v u := by
  apply sum_nonneg; intro i _; split; exact A.xp _; exact le_rfl

lemma pair_past (hi : i ≤ n) (v u : ℕ) :
    A.pair i v u ≤ (A.law n).ip (A.I i v) (A.I i u) := by
  induction i with
  | zero => simp [pair]
  | succ i ih =>
    have hstep :
        (A.law n).ip (A.I i v) (A.I i u) +
        (if v ∈ A.e i ∧ u ∈ A.e i then A.x i else 0) ≤
        (A.law n).ip (A.I (i+1) v) (A.I (i+1) u) := by
      split
      next h =>
        rw [← A.paid hi, Mean.ip,←Mean.add,Mean.ip,A.update,A.update,
          ite_eq_left h.1,ite_eq_left h.2]
        apply Mean.mono
        intro w; simp only [Pi.add_apply,Pi.mul_apply]
        rcases A.boolT i w with ht|ht <;> rw [ht] <;> linarith [A.posI i v w,A.posI i u w]
      · rw [add_zero]
        exact (A.law n).mono fun w => mul_le_mul (A.monoI (Nat.le_succ i) v w)
          (A.monoI (Nat.le_succ i) u w) (A.posI _ _ _) (A.posI _ _ _)
    rw [pair,sum_range_succ]
    exact le_trans (add_le_add (ih (by omega)) le_rfl) hstep

lemma pair_bound (hi : i < n) (hx : 0 < A.x i) (hv : v ∈ A.e i) (hu : u ∈ A.e i)
    (ne : u ≠ v) : A.pair i v u ≤ (1+1/32)*A.Q i + A.err i := by
  have hb : 0 < A.b i := lt_of_le_of_ne (A.bp i) (by
    intro h; unfold x at hx; rw [←h,zero_mul] at hx; exact lt_irrefl _ hx)
  have h : (A.law n).ip (A.I i v) (A.I i u) ≤ A.law n (A.R i) := by
    apply Mean.mono
    intro w; simp only [Pi.mul_apply]
    have hsum : A.I i v w + A.I i u w ≤ A.N i w := by
      have sub : ({v,u} : Finset ℕ) ⊆ A.e i := insert_subset hv (singleton_subset_iff.mpr hu)
      have H := sum_le_sum_of_subset_of_nonneg sub (f:=fun z => A.I i z w)
        (fun z _ _ => A.posI _ _ _)
      unfold N; rw [Finset.sum_apply]; simpa [ne.symm] using H
    have hf : 0 ≤ A.F i w := by rcases A.boolF i w with h|h <;> simp [h]
    have hr := A.posR i w
    rcases A.boolI i v w with h|h <;> simp only [h,zero_mul,one_mul] <;>
      first | exact hr | (simp only [R,Pi.add_apply,Pi.sub_apply,Pi.one_apply]; linarith)
  exact (A.pair_past hi.le v u).trans (h.trans ((A.target hi.le hb).trans
    (add_le_add (mul_le_mul_of_nonneg_right (A.gu i) (A.qp i)) le_rfl)))

lemma tail (hi : i ≤ n) (v) :
    A.left n i v = ∑ j ∈ Ico i n, A.dz n j v := by
  simp only [dz,inc,Mean.sub,sum_Ico_sub (fun t => A.law n (A.I t v)) hi]
  rfl
lemma left_pos (hi : i ≤ n) (v) : 0 ≤ A.left n i v := by
  rw [A.tail hi]; exact sum_nonneg fun _ _ => A.dz_pos _ _ _
lemma pair_left (hi : i ≤ n) (v u) :
    A.pair n v u - A.pair i v u ≤ A.left n i v := by
  unfold pair
  rw [← sum_Ico_eq_sub _ hi,A.tail hi]
  apply sum_le_sum
  intro j hj
  rw [A.dz_eq (mem_Ico.mp hj).2]
  split_ifs <;> first | exact le_rfl | exact A.xp _ | tauto

lemma find_partner (hi : i < n) (hx : 0 < A.x i) (hv : v ∈ A.e i)
    (g : RV) (hg : (A.law n).ip g g ≤ 1) (hm : A.law n g = 0)
    {a l : ℝ} (ha : 0 < a) (hl : l ≤ a^2/(64*A.k))
    (hs : a ≤ A.corr n g n v) (hleft : A.left n i v < l/2) (hq : A.Q i < l/4) (he : A.err i ≤ l/8) :
    ∃ u ∈ A.partners n g (a/(4*A.k)), u ∈ A.e i ∧ u ≠ v ∧ A.pair n v u < l := by
  have hk := A.kp
  have hl' := (le_div_iff₀ (by positivity)).mp hl
  have hb : 0 < A.b i := lt_of_le_of_ne (A.bp i) (by
    intro h; unfold x at hx; rw [←h,zero_mul] at hx; exact lt_irrefl _ hx)
  have h1 : 3*a/4 ≤ A.corr n g i v := by
    have hc := (A.law n).cs_one hg (A.I n v - A.I i v)
    rw [Mean.minus,A.I_diff _ v hi.le] at hc
    change (A.corr n g n v - A.corr n g i v)^2 ≤ A.left n i v at hc
    by_contra! h
    have hp : 0 < l := by linarith [A.qp i]
    nlinarith [mul_le_mul_of_nonneg_right A.k3 hp.le,
      sq_nonneg (A.corr n g n v - A.corr n g i v-a/4)]
  have h2 : (∑ u ∈ A.e i, A.corr n g i u) ≤ a/4 := by
    have hc := ((A.law n).cs_one hg (A.N i-1)).trans (A.lowQ hi hb)
    rw [Mean.minus,Mean.oneL,hm,sub_zero,N,Mean.iSum] at hc
    unfold corr; nlinarith [mul_lt_mul_of_pos_left hq hk,mul_le_mul_of_nonneg_left he hk.le]
  have h3 : ∃ u ∈ (A.e i).erase v, a/(4*A.k) ≤ |A.corr n g i u| := by
    by_contra! h
    have hle (u) (hu : u ∈ (A.e i).erase v) : -(A.corr n g i u) ≤ a/(4*A.k) :=
      (neg_le_abs _).trans (h u hu).le
    have hu := sum_le_sum hle
    rw [sum_neg_distrib,sum_const,nsmul_eq_mul,sum_erase_eq_sub hv] at hu
    have hcard : (((A.e i).erase v).card:ℝ) ≤ A.k := by
      exact_mod_cast (card_le_card (erase_subset v (A.e i))).trans (A.rank i).le
    have h4 := mul_le_mul_of_nonneg_right hcard (show 0 ≤ a/(4*A.k) by positivity)
    have he : A.k*(a/(4*A.k)) = a/4 := by field_simp
    linarith
  obtain ⟨u,hu,hc⟩ := h3
  obtain ⟨hne,hu⟩ := mem_erase.mp hu
  refine ⟨u,mem_filter.mpr ⟨A.vertices hi hu,i,hi.le,hc⟩,hu,hne,?_⟩
  linarith only [A.pair_bound hi hx hv hu hne,A.pair_left hi.le v u,hleft,hq,he,A.qp i]
end Gain.Stream
