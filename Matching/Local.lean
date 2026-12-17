module

public import Matching.Interval

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Gain.Stream

variable (A : Stream) {y : ℕ → RV} {n f : ℕ} {O J : Finset ℕ}
def score (n : ℕ) (y : ℕ → RV) (v : ℕ) := A.corr n (y v) n v
lemma whole (h : J ⊆ range n) (f : ℕ) :
    (∑ v ∈ A.e f, (A.law n).ip (A.I n v) (A.signal J))^2 ≤ A.loss n f := by
  have hb := (A.cov h h).2
  rw [inter_self] at hb
  have hu := hb.trans ((A.pr_charge J).trans (sub_le_self 1 (A.pr_nn J)))
  have hh := (A.law n).cs_one hu (A.H n f-1)
  have hm : A.law n (A.signal J) = 0 := by
    rw [signal,Mean.sub,A.law_mute h,Mean.scale,Mean.one];ring
  rw [Mean.minus,Mean.oneL,hm,sub_zero,H,Mean.iSum] at hh
  exact hh

def noise (n f : ℕ) := ∑ i ∈ range n, if ¬Disjoint (A.e f) (A.e i) then A.err i else 0

lemma noise_pos (n f) : 0 ≤ A.noise n f := by
  apply sum_nonneg
  intro i _; split; exact A.ep i; exact le_rfl

lemma total_noise (ho : A.Opt n O) : ∑ f ∈ O,A.noise n f ≤ A.k*A.Λ n := by
  unfold noise Λ
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  let T := O.filter fun f => ¬Disjoint (A.e f) (A.e i)
  have ht : T.card ≤ A.k := by
    have he (f) (hf : f ∈ T) := not_disjoint_iff.mp (mem_filter.mp hf).2
    choose! g h1 h2 using he
    have hu : Set.InjOn g ↑T := by
      intro f hf d hd eq
      by_contra ne
      exact disjoint_left.mp (ho.2 (mem_filter.mp hf).1 (mem_filter.mp hd).1 ne)
        (h1 _ hf) (eq.symm ▸ h1 _ hd)
    exact (card_le_card_of_injOn _ h2 hu).trans (A.rank i).le
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (A.ep i)

lemma unavoidable (k : ℕ) (h3 : 3 ≤ k) (K b : ℝ) (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ ∀ A : Stream, A.k = k → ∀ n O y, A.Directions n O y →
    ∀ f ∈ O, (∑ v ∈ A.e f, A.credit n (y v)) ≤ K →
    (∃ v ∈ A.e f, b ≤ A.score n y v) → η ≤ A.loss n f + A.noise n f := by
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h d := separate k h3 K (if 0 < d then d else 1) (by split <;> linarith)
  choose g hg H using h
  obtain ⟨d,hd,hs⟩ := gap k (fun x => g x / (8*k)) g (fun x _ => div_pos (hg x) (by positivity))
    (fun x _ => hg x) b hb
  refine ⟨min ((d/8)^2) (d/8),lt_min (by positivity) (by positivity),fun A he n O y hy f hf hc hm => ?_⟩
  obtain ⟨a,ha,hab,hd',hgap⟩ := hs ((A.e f).image (A.score n y))
    (card_image_le.trans ((A.rank f).trans he).le)
  let S := (A.e f).filter fun v => a ≤ A.score n y v
  have sub : S ⊆ A.e f := filter_subset _ _
  have hsize : S.card ≤ A.k := (card_le_card sub).trans (A.rank f).le
  obtain ⟨v,hv,hv'⟩ := hm
  have hS : S.Nonempty := ⟨v,mem_filter.mpr ⟨hv,hab.trans hv'⟩⟩
  have hcredit : ∑ v ∈ S, A.credit n (y v) ≤ K :=
    (sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => A.credit_pos _ _)).trans hc
  obtain ⟨l,hl,sep⟩ := H a A he n S y (fun u _ => hy.norm _) hcredit
  rw [ite_eq_left ha] at sep
  by_cases hno : d/8 ≤ A.noise n f
  · exact (min_le_right _ _).trans (hno.trans (le_add_of_nonneg_left ((A.law n).nn _)))
  have hp : A.pay l ≤ 1 := exp_le_one_iff.mpr (by
    have := sep.lp;have := A.kp;exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hdl : d ≤ l := hd'.trans (hl.trans (mul_le_of_le_one_right sep.lp.le hp))
  have ht' (i) (hi : i<n) (v) (hv : v∈ S) (hi' : v ∈ A.e i) : A.err i ≤ l/8 := by
    have hm : A.err i ≤ A.noise n f := by
      have hi'' : ¬Disjoint (A.e f) (A.e i) := not_disjoint_iff.mpr ⟨v,sub hv,hi'⟩
      unfold noise
      apply le_trans _ (single_le_sum (fun j _ => ?_) (mem_range.mpr hi))
      · rw [ite_eq_left hi'']
      · split;exact A.ep j;exact le_rfl
    linarith only [hm,hno,hdl]
  obtain ⟨J,hJ,ht,small⟩ := A.interval hy ha sep hS hsize (fun v hv => (mem_filter.mp hv).2) ht'
  have test (u) (hu : u ∈ A.e f \ S) :
      (A.law n).ip (A.I n u) (A.signal J) ≤ g a/(8*k) := by
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    have hlow : A.score n y u < a := lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hu,h⟩))
    have hsub : J ⊆ A.localSet n O u := by
      intro i hi
      obtain ⟨v,hv,he⟩ := ht i hi
      exact mem_filter.mpr ⟨hJ hi,f,hf,hu,not_disjoint_iff.mpr ⟨v,sub hv,he⟩⟩
    exact (hy.local_test u _ hsub).trans (hgap _ (mem_image_of_mem _ hu) hlow)
  have hct : (((A.e f \ S).card):ℝ) ≤ k := by
    exact_mod_cast (card_le_card sdiff_subset).trans ((A.rank f).trans he).le
  have total := sum_le_sum test
  rw [sum_const,nsmul_eq_mul] at total
  have bound := total.trans (mul_le_mul_of_nonneg_right hct (div_pos (hg a) (by positivity)).le)
  rw [show (k:ℝ)*(g a/(8*k)) = g a/8 by field_simp] at bound
  have h1 := A.whole hJ f
  let z := fun v => (A.law n).ip (A.I n v) (A.signal J)
  have eq : ∑ v ∈ A.e f \ S, z v + ∑ v ∈ S, z v = ∑ v ∈ A.e f, z v :=
    sum_sdiff sub
  unfold z at eq
  have hs' : d/8 ≤ -(∑ v ∈ A.e f, (A.law n).ip (A.I n v) (A.signal J)) := by
    linarith only [bound,small,hd',hl,eq]
  refine (min_le_left _ _).trans (le_add_of_le_of_nonneg ?_ (A.noise_pos _ _))
  exact (pow_le_pow_left₀ (by positivity) hs' 2).trans (by rwa [neg_sq])

lemma score_bound (h : A.Directions n O y) (v) : A.score n y v ≤ 1 := by
  have hu := ((A.law n).cs_one (h.norm v) (A.I n v)).trans (A.norm_prefix n n v)
  unfold score corr; nlinarith

lemma charge (k : ℕ) (h3 : 3 ≤ k) (K b : ℝ) (hK : 0 < K) (hb : 0 < b) :
    ∃ W : ℝ, 0 < W ∧ ∀ A : Stream, A.k = k → ∀ n O y, A.Directions n O y →
      ∀ f ∈ O, ∑ v ∈ A.e f, A.score n y v ≤ k*b +
        (k/K)*(∑ v ∈ A.e f, A.credit n (y v)) + W*(A.loss n f + A.noise n f) := by
  obtain ⟨d,hd,h⟩ := unavoidable k h3 K b hb
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨k/d,by positivity,fun A he n O y hy f hf => ?_⟩
  have hc : 0 ≤ (k/K)*(∑ v ∈ A.e f, A.credit n (y v)) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => A.credit_pos _ _)
  have hl : 0 ≤ k/d*(A.loss n f + A.noise n f) := mul_nonneg (by positivity)
    (add_nonneg ((A.law n).nn _) (A.noise_pos _ _))
  have hm : ∑ v ∈ A.e f, A.score n y v ≤ (k:ℝ) := by
    simpa [A.rank,he] using sum_le_sum (s:=A.e f) (fun v _ => A.score_bound hy v)
  by_cases big : (∑ v ∈ A.e f, A.credit n (y v)) ≤ K
  · by_cases hh : ∃ v ∈ A.e f, b ≤ A.score n y v
    · have hu := mul_le_mul_of_nonneg_left (h A he n O y hy f hf big hh)
        (show (0:ℝ) ≤ k/d by positivity)
      rw [div_mul_cancel₀ _ hd.ne'] at hu; nlinarith only [hu,hm,hc,mul_pos hk hb]
    · push Not at hh
      have hu := sum_le_sum fun v hv => (hh v hv).le
      rw [sum_const,nsmul_eq_mul,A.rank,he] at hu
      linarith only [hu,hc,hl]
  · have hu := mul_le_mul_of_nonneg_left (le_of_not_ge big) (show (0:ℝ) ≤ k/K by positivity)
    rw [div_mul_cancel₀ _ hK.ne'] at hu; linarith only [hu,hm,hl,mul_pos hk hb]
end Gain.Stream
