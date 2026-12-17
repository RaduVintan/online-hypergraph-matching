module

public import Matching.Packing

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Rows
variable {V E : Type} [DecidableEq V] [DecidableEq E]
set_option linter.unusedSectionVars false

def Linear (U : Finset V) (L : V → Finset E) :=
  ∀ v ∈ U, ∀ u ∈ U, v ≠ u → (L v ∩ L u).card ≤ 1
def miss (U : Finset V) (L : V → Finset E) (M : Finset E) :=
  U.filter fun v => Disjoint (L v) M
def degree (U : Finset V) (L : V → Finset E) (i : E) := U.filter fun v => i ∈ L v
def good (U : Finset V) (L : V → Finset E) (r : ℕ) (F : Finset E) :=
  (U.biUnion L).filter fun i => (degree U L i).card ≤ r ∧ i ∉ F

variable {U : Finset V} {L : V → Finset E} {D r q s : ℕ} {c a : ℝ}
lemma dual (hl : Linear U L) {i j : E} (hne : i ≠ j)
    {v : V} (hv : v ∈ degree U L i) (hv' : v ∈ degree U L j)
    {u : V} (hu : u ∈ degree U L i) (hu' : u ∈ degree U L j) : v = u := by
  simp only [degree,mem_filter] at *
  by_contra ne
  exact hne (card_le_one.mp (hl v hv.1 u hu.1 ne) i (mem_inter.mpr ⟨hv.2,hu.2⟩)
    j (mem_inter.mpr ⟨hv'.2,hu'.2⟩))

lemma heavy (hl : Linear U L) (r : ℕ) {v} (hv : v ∈ U) :
    ((L v).filter fun i => r < (degree U L i).card).card * r ≤ U.card := by
  let S := (L v).filter fun i => r < (degree U L i).card
  let f := fun i => (degree U L i).erase v
  have hp : (↑S : Set E).PairwiseDisjoint f := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro u hu hu'
    obtain ⟨hne,hm⟩ := mem_erase.mp hu
    exact hne (dual hl ne hm (mem_erase.mp hu').2
      (mem_filter.mpr ⟨hv,(mem_filter.mp hi).1⟩) (mem_filter.mpr ⟨hv,(mem_filter.mp hj).1⟩))
  have hsub : S.biUnion f ⊆ U := by
    intro u hu
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hu
    exact (mem_filter.mp (mem_erase.mp h).2).1
  have H := card_le_card hsub
  rw [card_biUnion hp] at H
  have he (i) (hi : i ∈ S) : r ≤ (f i).card := by
    rw [show f i = _ from rfl,card_erase_of_mem (show v ∈ degree U L i from
      mem_filter.mpr ⟨hv,(mem_filter.mp hi).1⟩)]
    exact Nat.le_sub_one_of_lt (mem_filter.mp hi).2
  simpa using (sum_le_sum he).trans H

lemma good_count (apos : 0 ≤ a) (hl : Linear U L) (hr : (U.card:ℝ) ≤ (r:ℝ)*(a*s))
    (rp : 0 < r) (hq : (q:ℝ) ≤ a*s) (hs : s ≤ D)
    (hlo : ∀ v ∈ U, (D:ℝ) ≤ (L v).card + 2*a*s)
    {F : Finset E} (hf : ∀ v ∈ U, (L v ∩ F).card ≤ q) {v} (hv : v ∈ U) :
    (1-4*a)*D ≤ (((L v ∩ good U L r F).card):ℝ) := by
  let H := (L v).filter fun i => r < (degree U L i).card
  have hh : (H.card:ℝ) ≤ a*s := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr rp)
    rw [mul_comm (a*s)]
    exact le_trans (by exact_mod_cast heavy hl r hv : (H.card:ℝ)*r ≤ U.card) hr
  have sub : L v ⊆ (L v ∩ good U L r F) ∪ (H ∪ (L v ∩ F)) := by
    intro i hi
    by_cases h : r < (degree U L i).card
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
    by_cases ht : i ∈ F
    · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hi,ht⟩))
    exact mem_union_left _ (mem_inter.mpr ⟨hi,mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨v,hv,hi⟩,not_lt.mp h,ht⟩⟩)
  have H' : (L v).card ≤ (L v ∩ good U L r F).card + (H.card+q) :=
    ((card_le_card sub).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left (hf v hv) _)) _)
  have h' : ((L v).card:ℝ) ≤ (L v ∩ good U L r F).card + ((H.card:ℝ)+q) := by exact_mod_cast H'
  have hd : (s:ℝ) ≤ D := by exact_mod_cast hs
  nlinarith [hlo v hv]

def Fits (U : Finset V) (L : V → Finset E) (M : Finset E) : Prop :=
  M ⊆ U.biUnion L ∧ ∀ v ∈ U, (L v ∩ M).card ≤ 1

lemma swap (U : Finset V) (L : V → Finset E) (w : V → ℝ) (S : Finset E) :
    ∑ i ∈ S, ∑ v ∈ degree U L i, w v =
    ∑ v ∈ U, ((L v ∩ S).card:ℝ) * w v := by
  simp only [degree,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter,show (S.filter fun i => i ∈ L v) = L v ∩ S by ext; simp [and_comm],
    sum_const,nsmul_eq_mul]

lemma loss_eq {M : Finset E} (h : Fits U L M) (w : V → ℝ) :
    ∑ v ∈ miss U L M, w v =
    (∑ v ∈ U, w v) - ∑ i ∈ M, ∑ v ∈ degree U L i, w v := by
  rw [swap, ← sum_sub_distrib, miss,sum_filter]
  apply sum_congr rfl
  intro v hv
  by_cases hd : Disjoint (L v) M
  · simp [hd,disjoint_iff_inter_eq_empty.mp hd]
  · have hpos : 0 < (L v ∩ M).card := card_pos.mpr
      (by obtain ⟨i,h1,h2⟩ := not_disjoint_iff.mp hd; exact ⟨i,mem_inter.mpr ⟨h1,h2⟩⟩)
    simp [hd,show (L v ∩ M).card = 1 from le_antisymm (h.2 v hv) hpos]


structure Available (U : Finset V) (L : V → Finset E) (q : ℕ) (a : ℝ) : Prop where
  linear : Linear U L
  small : a ≤ 1/4
  positive : 0 < a
  ready : ∃ (D r : ℕ) (c : ℝ), 0 < c ∧ c ≤ a ∧ Round.Large r c D ∧
    (∀ v ∈ U, (L v).card ≤ D) ∧
    ∀ F : Finset E, (∀ v ∈ U, (L v ∩ F).card ≤ q) →
    ∀ v ∈ U, (1-4*a)*D ≤ (((L v ∩ good U L r F).card):ℝ)

lemma single (H : Available U L q a) (w : V → ℝ) (hw : ∀ v ∈ U, 0 ≤ w v)
    (F : Finset E) (hf : ∀ v ∈ U, (L v ∩ F).card ≤ q) :
    ∃ M, Fits U L M ∧ Disjoint M F ∧
      ∑ v ∈ miss U L M, w v ≤ 8*a*(∑ v ∈ U, w v) := by
  obtain ⟨D,r,c,hc,hca,hL,hD,hf'⟩ := H.ready
  let S := good U L r F
  let W := fun i => ∑ v ∈ degree U L i, w v
  have hd (v) (hv : v ∈ U) : (S.filter fun i => v ∈ degree U L i).card ≤ D :=
    (card_le_card (show (S.filter fun i => v ∈ degree U L i) ⊆ L v from
      fun _ hi => (mem_filter.mp (mem_filter.mp hi).2).2)).trans (hD _ hv)
  obtain ⟨M, hm, lin, score⟩ := Round.packing S U (degree U L) W D r c hc
    (hca.trans H.small) hL hd (fun _ hi => (mem_filter.mp hi).2.1)
    (fun _ _ => filter_subset _ _) (fun _ _ _ _ ne _ h1 h2 _ h3 h4 => dual H.linear ne h1 h2 h3 h4)
    (fun i _ => sum_nonneg (fun v hv => hw v (mem_filter.mp hv).1))
  have fit : Fits U L M := by
    refine ⟨hm.trans (filter_subset _ _), fun v hv => card_le_one.mpr ?_⟩
    intro i hi j hj
    obtain ⟨i1,i2⟩ := mem_inter.mp hi
    obtain ⟨j1,j2⟩ := mem_inter.mp hj
    by_contra ne
    exact disjoint_left.mp (lin _ i2 _ j2 ne) (mem_filter.mpr ⟨hv,i1⟩) (mem_filter.mpr ⟨hv,j1⟩)
  refine ⟨M,fit,disjoint_left.mpr (fun i hi => (mem_filter.mp (hm hi)).2.2),?_⟩
  rw [loss_eq fit]
  have hc' : 0 ≤ 1-4*c := by linarith [H.small]
  have h0 : (0:ℝ) < D := by exact_mod_cast hL.1
  have h1 : (1-4*a)*D*(∑ v ∈ U, w v) ≤ ∑ i ∈ S, W i := by
    unfold W; rw [swap,mul_sum]
    exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (hf' F hf v hv) (hw v hv)
  have h2 := (mul_le_mul_of_nonneg_left h1 hc').trans score
  have h3 : 1-8*a ≤ (1-4*c)*(1-4*a) := by nlinarith [H.positive]
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg h0.le (sum_nonneg hw))
  apply le_of_mul_le_mul_left _ h0
  unfold W at h2
  linarith only [h2,h4]

lemma many (H : Available U L q a) (w : V → ℝ) (hw : ∀ v ∈ U, 0 ≤ w v) :
    ∃ M : Fin q → Finset E, (∀ i, Fits U L (M i)) ∧
      (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i, ∑ v ∈ miss U L (M i), w v ≤ 8*a*(∑ v ∈ U, w v)) := by
  suffices ∀ T : Finset (Fin q), ∃ M : Fin q → Finset E,
      (∀ i ∈ T, Fits U L (M i)) ∧ (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i ∈ T, ∑ v ∈ miss U L (M i), w v ≤ 8*a*(∑ v ∈ U, w v)) by
    simpa using this univ
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | @insert i T hi ih =>
    obtain ⟨M, fit, dis, cost⟩ := ih
    have hq (v) (hv : v ∈ U) : (L v ∩ T.biUnion M).card ≤ q := by
      have hsub : L v ∩ T.biUnion M ⊆ T.biUnion (fun j => L v ∩ M j) := by
        intro e he
        obtain ⟨he,ht⟩ := mem_inter.mp he
        obtain ⟨j,hj,h⟩ := mem_biUnion.mp ht
        exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨he,h⟩⟩
      have ht : T.card ≤ q := by simpa using card_le_univ T
      refine ((card_le_card hsub).trans card_biUnion_le).trans ?_
      simpa using (sum_le_sum (fun j hj => (fit j hj).2 v hv)).trans (by simpa using ht :
        (∑ _ ∈ T, 1) ≤ q)
    obtain ⟨K,hk,hdis,hcost⟩ := single H w hw (T.biUnion M) hq
    have eq (j) (hj : j ∈ T) : Function.update M i K j = M j :=
      Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    have hd (j) (hj : j ∈ T) : Disjoint K (M j) :=
      hdis.mono_right (fun _ h => mem_biUnion.mpr ⟨j,hj,h⟩)
    refine ⟨Function.update M i K, ?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with h|h
      · rw [h,Function.update_self]; exact hk
      · rw [eq j h]; exact fit j h
    · intro j hj k hk' ne
      rcases mem_insert.mp hj with e|e <;> rcases mem_insert.mp hk' with f|f
      · exact (ne (e.trans f.symm)).elim
      · rw [e,Function.update_self,eq k f]; exact hd k f
      · rw [f,Function.update_self,eq j e]; exact (hd j e).symm
      · rw [eq j e, eq k f]; exact dis j e k f ne
    · intro j hj
      rcases mem_insert.mp hj with h|h
      · rw [h,Function.update_self]; exact hcost
      · rw [eq j h]; exact cost j h

lemma balanced (H : Available U L q a) (hU : 0 < U.card)
    (w : V → ℝ) (hw : ∀ v ∈ U, 0 < w v) :
    ∃ M : Fin q → Finset E, (∀ i, Fits U L (M i)) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i, ∑ v ∈ miss U L (M i), w v ≤ 16*a*(∑ v ∈ U, w v)) ∧
      ∀ i, ((miss U L (M i)).card:ℝ) ≤ 16*a*U.card := by
  let W := ∑ v ∈ U, w v
  have hp : 0 < W := sum_pos hw (card_pos.mp hU)
  have hu : (0:ℝ) < U.card := by exact_mod_cast hU
  obtain ⟨M,fit,dis,cost⟩ := many H (fun v => W+U.card*w v)
    (fun v hv => by have := hw v hv; positivity)
  have H1 (i) := cost i
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at H1
  have hn (i) : 0 ≤ ∑ v ∈ miss U L (M i), w v :=
    sum_nonneg (fun v hv => (hw v (mem_filter.mp hv).1).le)
  refine ⟨M,fit,dis,fun i => ?_,fun i => ?_⟩
  · apply le_of_mul_le_mul_left _ hu
    unfold W at *
    linarith only [H1 i,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (miss U L (M i)).card) hp.le]
  · apply le_of_mul_le_mul_right _ hp
    unfold W at *
    linarith only [H1 i,mul_nonneg hu.le (hn i)]
end Rows
