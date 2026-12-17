module

public import Matching.Energy

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Gain

def mute (J : Finset ℕ) : RV := ∏ i ∈ J, (1-bit i)
lemma mute_in {i J} (hi : i ∈ (J : Finset ℕ)) (w : Ω) (hw : w i = true) : mute J w = 0 := by
  unfold mute; rw [Finset.prod_apply]
  exact prod_eq_zero hi (by simp [bit,hw])
lemma mute_out {J} {w : Ω} (h : ∀ i ∈ J, w i = false) : mute J w = 1 := by
  unfold mute; rw [Finset.prod_apply]
  exact prod_eq_one fun i hi => by simp [bit,h i hi]
lemma mute_bool (J w) : mute J w = 0 ∨ mute J w = 1 := by
  by_cases h : ∀ i ∈ J, w i = false
  · exact .inr (mute_out h)
  push Not at h
  obtain ⟨i,hi,hw⟩ := h
  exact .inl (mute_in hi _ (by simpa using hw))
lemma mute_past {J : Finset ℕ} {n : ℕ} (h : J ⊆ range n) : Past n (mute J) := by
  intro i hi w a
  unfold mute; rw [Finset.prod_apply,Finset.prod_apply]
  apply prod_congr rfl
  intro j hj
  exact congrArg (fun z => (1:ℝ)-z) (bit_past j i (le_trans (mem_range.mp (h hj)) hi) w a)
lemma mute_union (J K : Finset ℕ) : mute J * mute K = mute (J ∪ K) := by
  have h (J : Finset ℕ) (w) : mute J w = if ∀ i ∈ J, w i = false then 1 else 0 := by
    split
    next h => exact mute_out h
    next h =>
      push Not at h
      obtain ⟨i,hi,hw⟩ := h
      exact mute_in hi _ (by simpa using hw)
  ext w
  have he : (∀ i ∈ J ∪ K, w i = false) ↔ (∀ i ∈ J, w i = false) ∧ (∀ i ∈ K, w i = false) := by
    simp [or_imp,forall_and]
  rw [Pi.mul_apply,h,h,h]
  simp only [he]
  split_ifs <;> first | norm_num; done | tauto

namespace Stream
variable (A : Stream) {m n : ℕ} {J K : Finset ℕ}
def pr (J : Finset ℕ) := ∏ i ∈ J, (1-A.b i)
lemma pr_nn (J) : 0 ≤ A.pr J :=
  prod_nonneg fun i _ => by linarith [A.half i]
lemma pr_le (J) : A.pr J ≤ 1 :=
  prod_le_one₀ (fun i _ => by linarith [A.half i]) (fun i _ => sub_le_self _ (A.bp _))

lemma silent {f : RV} (h : Past m f) (hm : m ≤ n)
    (hJ : J ⊆ Ico m n) : A.law n (f * mute J) = A.law n f * A.pr J := by
  induction n,hm using Nat.le_induction generalizing J with
  | base =>
    have he : J = ∅ := by simpa using hJ
    simp [he,mute,pr]
  | succ i hmi ih =>
    let T := J.erase i
    have ht : T ⊆ Ico m i := by
      intro j hj
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      obtain ⟨h1,h2⟩ := mem_Ico.mp (hJ hj')
      exact mem_Ico.mpr ⟨h1,by omega⟩
    have hp : Past i (f*mute T) := (h.later hmi).times (mute_past
      (fun j hj => mem_range.mpr (mem_Ico.mp (ht hj)).2))
    have hu : A.law (i+1) (f * mute T) = A.law (i+1) f * A.pr T := by
      rw [A.past (Nat.le_succ i) hp,A.past (Nat.le_succ i) (h.later hmi),ih ht]
    by_cases hi : i ∈ J
    · have hs : i ∉ T := notMem_erase _ _
      have hd : J = insert i T := (insert_erase hi).symm
      have hm : f * mute J = f*mute T - bit i*(f*mute T) := by
        conv_lhs => rw [hd,mute,prod_insert hs]
        unfold mute; ring
      have hpr : A.pr J = (1-A.b i)*A.pr T := by
        conv_lhs => rw [hd,pr,prod_insert hs]
        rfl
      rw [hm,Mean.sub,A.coin (Nat.lt_succ_self _) hp,hu,hpr]; ring
    · simpa [T,erase_eq_of_notMem hi] using hu
lemma law_mute (h : J ⊆ range n) : A.law n (mute J) = A.pr J := by
  have hs : J ⊆ Ico 0 n := fun i hi => mem_Ico.mpr ⟨Nat.zero_le _,mem_range.mp (h hi)⟩
  simpa [Mean.one] using A.silent (f:=1) (fun _ _ _ _ => rfl) (Nat.zero_le _) hs

lemma union_b (J : Finset ℕ) : 1-A.pr J ≤ ∑ i ∈ J, A.b i := by
  induction J using Finset.induction_on with
  | empty => simp [pr]
  | @insert i s hi ih =>
    have he : A.pr (insert i s) = (1-A.b i)*A.pr s := prod_insert hi
    rw [he,sum_insert hi]
    nlinarith [A.pr_le s,A.bp i]
lemma pr_charge (J : Finset ℕ) : A.pr J * (∑ i ∈ J, A.b i) ≤ 1 - A.pr J := by
  induction J using Finset.induction_on with
  | empty => simp [pr]
  | @insert i s hi ih =>
    have he : A.pr (insert i s) = (1-A.b i)*A.pr s := prod_insert hi
    rw [he,sum_insert hi]
    have h0 := mul_nonneg (A.pr_nn s) (sum_nonneg (fun j (_:j ∈ s) => A.bp j))
    linarith only [ih,mul_nonneg (A.bp i) h0,mul_nonneg (sq_nonneg (A.b i)) (A.pr_nn s)]
lemma pr_lower (J : Finset ℕ) : exp (-2 * ∑ i ∈ J,A.b i) ≤ A.pr J := by
  unfold pr
  rw [mul_sum,Real.exp_sum]
  apply prod_le_prod₀ (fun i _ => (exp_pos _).le)
  intro i _
  rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2*A.b i))
    (show 0 ≤ 1-A.b i by linarith [A.half i])
  nlinarith [A.bp i,A.half i]
def signal (J : Finset ℕ) := mute J - A.pr J • (1 : RV)
lemma ip_signal (n) (g : RV) (J) : (A.law n).ip g (A.signal J) =
    A.law n (g*mute J) - A.pr J * A.law n g := by
  rw [signal,Mean.minusR,Mean.smR,Mean.oneR,Mean.ip]

lemma cov (hj : J ⊆ range n) (hk : K ⊆ range n) :
    0 ≤ (A.law n).ip (A.signal J) (A.signal K) ∧
    (A.law n).ip (A.signal J) (A.signal K) ≤ A.pr J * ∑ i ∈ J ∩ K, A.b i := by
  have h1 : A.pr (J ∪ K) = A.pr J * A.pr (K \ J) := by
    rw [← union_sdiff_self_eq_union,pr,prod_union disjoint_sdiff_self_right]; rfl
  have h2 : A.pr K = A.pr (J ∩ K) * A.pr (K \ J) := by
    unfold pr; rw [inter_comm,← prod_union (disjoint_sdiff_inter K J).symm,show K ∩ J ∪ K \ J = K by ext; simp]
  have he : (A.law n).ip (A.signal J) (A.signal K) =
      A.pr J * (A.pr (K \ J) * (1-A.pr (J ∩ K))) := by
    unfold signal
    rw [Mean.minus,Mean.minusR,Mean.minusR,Mean.sm,Mean.sm,Mean.smR,Mean.smR,Mean.oneL,
      Mean.oneR,Mean.oneR,Mean.one,Mean.ip,mute_union,A.law_mute (union_subset hj hk),
      A.law_mute hj,A.law_mute hk,h1,h2]
    ring
  rw [he]
  have h0 := sub_nonneg.mpr (A.pr_le (J ∩ K))
  exact ⟨mul_nonneg (A.pr_nn _) (mul_nonneg (A.pr_nn _) h0),
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left h0 (A.pr_le _)).trans (A.union_b _)) (A.pr_nn _)⟩
end Stream
end Gain
