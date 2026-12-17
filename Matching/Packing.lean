module

public import Matching.Round

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Round
set_option linter.unusedSectionVars false
variable {E V : Type} [DecidableEq E] [DecidableEq V]

lemma incidence (U : Finset V) (S : Finset E) (N : E → Finset V)
    (hn : ∀ i ∈ S, N i ⊆ U) (f : E → V → ℝ) :
    ∑ v ∈ U, ∑ i ∈ S.filter (fun i => v ∈ N i), f i v = ∑ i ∈ S, ∑ v ∈ N i, f i v := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter,show U.filter (fun v => v ∈ N i) = N i by
    ext v; exact mem_filter.trans (and_iff_right_of_imp (fun h => hn i hi h))]

namespace Data
variable (A : Data E V)
lemma total {r : ℕ} (hr : ∀ i ∈ A.all, (A.N i).card ≤ r) :
    ∑ v ∈ A.U, A.fill A.all A.w v ≤ (r:ℝ) * ∑ i ∈ A.all, A.w i := by
  unfold fill row
  rw [incidence A.U A.all A.N A.verts (fun i _ => A.w i), mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr i hi)) (A.pos i hi)

lemma impact_sum {D : ℕ} (hd : ∀ v ∈ A.U, (A.row A.all v).card ≤ D)
    {v : V} (hv : v ∈ A.U) :
    ∑ i ∈ A.all, ((A.impact i v).card : ℝ) ≤ (D:ℝ) * (A.r * D) := by
  have hc (j) (hj : j ∈ A.row A.all v) :
      (A.all.filter fun i => A.near j i).card ≤ A.r * D := by
    have sub : A.all.filter (fun i => A.near j i) ⊆ (A.N j).biUnion (A.row A.all) := by
      intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      obtain ⟨u,hu,hui⟩ := not_disjoint_iff.mp he
      exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hi,hui⟩⟩
    have hj' := (mem_filter.mp hj).1
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    exact (sum_le_sum (fun u hu => hd u (A.verts j hj' hu))).trans
      (by simpa using Nat.mul_le_mul_right D (A.rank j hj'))
  have he : (∑ i ∈ A.all, (A.impact i v).card) =
      ∑ j ∈ A.row A.all v, (A.all.filter fun i => A.near j i).card := by
    unfold impact
    simp only [card_filter]
    rw [sum_comm]
  have hg : ∑ i ∈ A.all, (A.impact i v).card ≤ D*(A.r*D) := by
    rw [he]
    exact (sum_le_sum hc).trans (by simpa using Nat.mul_le_mul_right (A.r*D) (hd v hv))
  exact_mod_cast hg

lemma cost {D : ℕ} (hd : ∀ v ∈ A.U, (A.row A.all v).card ≤ D) :
    ∑ i ∈ A.all, A.due i ≤ (2*A.r^2*A.b^4*(D:ℝ)^2 * A.r) * ∑ i ∈ A.all, A.w i := by
  unfold due budget
  rw [sum_comm]
  have hb := A.bp
  calc
    _ ≤ ∑ v ∈ A.U, A.expense A.all v * (2*A.r*A.b^3 * (D * (A.r * (D:ℝ)))) := by
      apply sum_le_sum
      intro v hv
      simp only [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.impact_sum hd hv)
        (by positivity)) (expense_pos (Subset.refl _) _)
    _ = 2*(A.r:ℝ)^2*A.b^4*(D:ℝ)^2 * ∑ v ∈ A.U, A.fill A.all A.w v := by
      simp only [expense,← sum_mul,← mul_sum]; ring
    _ ≤ _ := by
      rw [mul_assoc _ (A.r:ℝ)]
      exact mul_le_mul_of_nonneg_left (A.total A.rank) (by positivity)

lemma find (D : ℕ) (hd : ∀ v ∈ A.U, (A.row A.all v).card ≤ D)
    (hxp : 0 ≤ A.x) (hx : A.x * D ≤ 1 - 3*A.c) :
    ∃ M ⊆ A.all, (∀ j ∈ M, ∀ k ∈ M, j ≠ k → Disjoint (A.N j) (A.N k)) ∧
      (A.c^2*A.x - 2*(A.r:ℝ)^2*A.b^4*D^2*A.r) * (∑ i ∈ A.all, A.w i) ≤
        A.c^2 * ∑ j ∈ M, A.w j := by
  have hs : A.Safe A.all (fun _ => A.x) (fun _ => 1) :=
    ⟨Subset.refl _,fun _ => A.cu,fun _ => le_rfl,fun _ _ => hxp,fun _ _ => by simp⟩
  have hz : (∑ v ∈ A.U, A.pot A.all (fun _ => A.x) (fun _ => 1) v) = 0 := by
    apply sum_eq_zero
    intro v hv
    have hu : A.risk A.all (fun _ => A.x) (fun _ => 1) v ≤ 0 := by
      simp only [risk,fill,sum_const,nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (hd v hv)) hxp]
    simp [pot,sqp,max_eq_right hu]
  obtain ⟨M, hm, _, hl, h⟩ := extract hs
  refine ⟨M,hm,hl,le_trans ?_ h⟩
  unfold net
  rw [hz, ← mul_sum]
  linarith only [A.cost hd]
end Data

def Large (r : ℕ) (c : ℝ) (D : ℕ) : Prop :=
  0 < D ∧ 2 ≤ c^r*D ∧ 2*(r:ℝ)^3 ≤ c^3*(c^r)^4*D

lemma eventually_large (r : ℕ) {c : ℝ} (hp : 0 < c) :
    ∃ M : ℕ, ∀ D : ℕ, M ≤ D → Large r c D := by
  obtain ⟨a,ha⟩ := exists_nat_gt (2 / c^r)
  obtain ⟨b,hb⟩ := exists_nat_gt (2*(r:ℝ)^3 / (c^3*(c^r)^4))
  refine ⟨a+b+1,fun D h => ⟨by omega,?_,?_⟩⟩
  · rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp
      (ha.le.trans (Nat.cast_le.mpr (by omega)))
  · rw [mul_comm _ (D:ℝ)]; exact (div_le_iff₀ (by positivity)).mp
      (hb.le.trans (Nat.cast_le.mpr (by omega)))

theorem packing (S : Finset E) (U : Finset V) (N : E → Finset V) (w : E → ℝ)
    (D r : ℕ) (c : ℝ) (hc : 0 < c) (hu : c ≤ 1/4) (hL : Large r c D)
    (hD : ∀ v ∈ U, (S.filter fun i => v ∈ N i).card ≤ D)
    (hr : ∀ e ∈ S, (N e).card ≤ r) (hv : ∀ e ∈ S, N e ⊆ U)
    (hl : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ v ∈ N i, v ∈ N j → ∀ u ∈ N i, u ∈ N j → v = u)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∃ M ⊆ S, (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (N i) (N j)) ∧
      (1-4*c) * (∑ i ∈ S, w i) ≤ D * ∑ i ∈ M, w i := by
  obtain ⟨dp,h1,h2⟩ := hL
  have hd : (0:ℝ) < D := by exact_mod_cast dp
  let b := 1/(c^r*D)
  let x := (1-3*c)/D
  have hu' : b ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hx : x ≤ b*c^r := by
    have he : b*c^r = 1/(D:ℝ) := by unfold b; rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) hd.ne']; ring
    rw [he]; exact div_le_div_of_nonneg_right (by linarith) hd.le
  let A : Data E V := ⟨U,S,N,w,r,c,b,x,hr,hv,hl,hw,hc,by linarith,by unfold b; positivity,hu',hx⟩
  have hx' : x*D = 1-3*c := div_mul_cancel₀ _ hd.ne'
  have xp : 0 ≤ x := div_nonneg (by linarith) hd.le
  obtain ⟨M,hm,hlin,H⟩ := A.find D hD xp hx'.le
  refine ⟨M,hm,hlin,?_⟩
  have hb : 2*(r:ℝ)^2*b^4*D^2*r*D ≤ c^3 := by
    have hf : b ^ 4 * (c^r * D)^4 = 1 := by rw [← mul_pow, show b * _ = _ from div_mul_cancel₀ _ (by positivity : (c^r*D:ℝ) ≠ 0),one_pow]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (c^r*D)^4 by positivity)
    linear_combination (D:ℝ)^3 * h2 + 2*(r:ℝ)^3*(D:ℝ)^3 * hf
  have hsmall : c^2*(1-4*c) ≤ (c^2*x-2*(r:ℝ)^2*b^4*D^2*r)*D := by
    linear_combination hb - c^2*hx'
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  have hmul := mul_le_mul_of_nonneg_right hsmall (sum_nonneg hw)
  change (c^2*x-2*(r:ℝ)^2*b^4*D^2*r)*(∑ j ∈ S, w j) ≤ c^2*(∑ j ∈ M, w j) at H
  linarith only [hmul,mul_le_mul_of_nonneg_left H hd.le]
end Round
#print axioms Round.packing
