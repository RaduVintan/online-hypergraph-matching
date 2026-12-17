module

public import Matching.Plan

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Gain.Stream
variable (A : Stream) {n i : ℕ} {O : Finset ℕ}

def inside (n : ℕ) (O : Finset ℕ) := (range n).filter fun i => A.e i ⊆ A.U O

lemma inside_count (ho : A.Opt n O) (hs : Set.InjOn A.e ↑(range n)) :
    (A.inside n O).card ≤ (O.card*A.k).choose A.k := by
  rw [← A.ucard ho,←card_powersetCard]
  apply card_le_card_of_injOn A.e
  · exact fun i hi => mem_powersetCard.mpr ⟨(mem_filter.mp hi).2,A.rank _⟩
  · exact hs.mono (show (↑(A.inside n O) : Set ℕ) ⊆ ↑(range n) from
      fun _ hi => (mem_filter.mp hi).1)

lemma empty_run {w} (h : ∀ i < n, A.take i w = 0) (hi : i ≤ n) (v) :
    A.I i v w = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [A.update,Pi.add_apply,ih (by omega)]
    split <;> simp [h i hi]

lemma silent_small (_ho : A.Opt n O) (hne : O.Nonempty) (w) :
    mute (A.inside n O) w ≤ (∑ v ∈ A.V n \ A.U O, A.I n v w) + ∑ f ∈ O,A.miss n f w := by
  have h1 := sum_nonneg (s:=A.V n \ A.U O) fun v _ => A.posI n v w
  have h2 := sum_nonneg (s:=O) fun f _ => A.miss_pos n f w
  rcases mute_bool (A.inside n O) w with he|he
  · rw [he];exact add_nonneg h1 h2
  rw [he]
  by_cases hh : ∀ i < n, A.take i w = 0
  · obtain ⟨f,hf⟩ := hne
    have hz : A.H n f w = 0 := by
      rw [H,Finset.sum_apply]
      exact sum_eq_zero fun v _ => A.empty_run hh le_rfl _
    have hf1 : A.miss n f w = 1 := by simp [miss,vacant,hz]
    exact le_add_of_nonneg_of_le h1 (hf1.ge.trans (single_le_sum (fun j _ => A.miss_pos n j w) hf))
  push Not at hh
  obtain ⟨i,hi,hh⟩ := hh
  have hit := (A.boolT i w).resolve_left hh
  have covered : ¬A.e i ⊆ A.U O := by
    intro hs
    have hw : w i = true := by cases h : w i <;> simp [take,bit,h] at hit ⊢
    have hi' : i ∈ A.inside n O := mem_filter.mpr ⟨mem_range.mpr hi,hs⟩
    exact one_ne_zero (he.symm.trans (mute_in hi' w hw))
  obtain ⟨v,hv,hv'⟩ := not_subset.mp covered
  have hh1 : 1 ≤ A.I n v w := by
    apply le_trans _ (A.monoI hi v w)
    rw [A.update,ite_eq_left hv,Pi.add_apply,hit];exact le_add_of_nonneg_left (A.posI _ _ _)
  exact le_add_of_le_of_nonneg (hh1.trans (single_le_sum (fun u _ => A.posI n u w)
    (mem_sdiff.mpr ⟨A.vertices hi hv,hv'⟩))) h2

lemma inside_deficit (ho : A.Opt n O) (hne : O.Nonempty) :
    A.pr (A.inside n O) ≤ A.deficit n O := by
  have hu := (A.law n).mono (f:=mute (A.inside n O))
    (g:=(∑ v ∈ A.V n \ A.U O,A.I n v) + ∑ i ∈ O,A.miss n i)
    (fun w => by simpa only [Pi.add_apply,Finset.sum_apply] using A.silent_small ho hne w)
  rw [A.law_mute (show A.inside n O ⊆ range n from filter_subset _ _),Mean.add,Mean.sum,Mean.sum] at hu
  have he := sum_sdiff (f:=A.Z n) (A.covered ho)
  rw [A.total n] at he
  unfold deficit
  have hh := A.hit_sum ho
  unfold W at hh ⊢
  unfold Z at he hh
  linarith only [hu,he,hh]

theorem small (ho : A.Opt n O) (hne : O.Nonempty) (hs : Set.InjOn A.e ↑(range n))
    {M : ℕ} (hm : O.card ≤ M) :
    (1/2:ℝ)^((M*A.k).choose A.k) ≤ A.deficit n O := by
  have h := (A.inside_count ho hs).trans (Nat.choose_le_choose _ (Nat.mul_le_mul_right _ hm))
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h).trans ?_
  apply le_trans _ (A.inside_deficit ho hne)
  rw [←prod_const]
  exact prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by linarith [A.half i]
end Gain.Stream
