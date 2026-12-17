module

public import Matching.Gap

@[expose] public section


open Finset Real
open scoped Classical
noncomputable section
namespace Gain.Stream
variable (A : Stream) {n f v j i : ℕ} {y : ℕ → RV} {O S : Finset ℕ} {a l : ℝ}
def stop (n j : ℕ) (S : Finset ℕ) (l : ℝ) :=
  (Ico j n).filter fun i => (∃ v ∈ S, v ∈ A.e i) ∧ (i = j ∨ l/4 ≤ A.Q i)

lemma is_local (hf : f ∈ O) (hs : S ⊆ A.e f) (hv : v ∈ A.e f) :
    A.stop n j S l ⊆ A.localSet n O v := by
  intro i hi
  obtain ⟨hi,⟨u,hu,h⟩,_⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hi).2,f,hf,hv,
    not_disjoint_iff.mpr ⟨u,hs hu,h⟩⟩

lemma stop_prob (n j : ℕ) (hs : S.card ≤ A.k) (hl : 0 < l) : A.pay l ≤ A.pr (A.stop n j S l) := by
  let J := A.stop n j S l
  have hu (v) : ∑ i ∈ J, A.dz n i v ≤ 1 := by
    have hsub : J ⊆ Ico 0 n := fun i hi =>
      mem_Ico.mpr ⟨Nat.zero_le _,(mem_Ico.mp (mem_filter.mp hi).1).2⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => A.dz_pos _ _ _)).trans ?_
    rw [← A.tail (Nat.zero_le n)]; simpa [left,Zt] using A.zu n v
  have he (i) (hi : i ∈ J) :
      A.b i ≤ (if i = j then (1:ℝ) else 0) + (4/l)*(∑ v ∈ S, A.dz n i v) := by
    obtain ⟨hi,⟨v,hv,h⟩,hQ⟩ := mem_filter.mp hi
    have h1 := single_le_sum (f:=A.dz n i) (fun u _ => A.dz_pos n i u) hv
    rw [A.dz_eq (mem_Ico.mp hi).2,ite_eq_left h] at h1
    split
    · exact (show A.b i ≤ 1 by linarith [A.half i]).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => A.dz_pos _ _ _))))
    next hn =>
      rw [zero_add,div_mul_eq_mul_div,le_div_iff₀ hl]
      unfold x at h1
      linarith only [h1,mul_le_mul_of_nonneg_left (hQ.resolve_left hn) (A.bp i)]
  have hb := sum_le_sum he
  rw [sum_add_distrib,←mul_sum,sum_comm (s:=J) (t:=S),sum_ite_eq'] at hb
  have hcost : ∑ i ∈ J, A.b i ≤ 1+4*A.k/l := by
    have h1 : (if j ∈ J then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
    have h2 := sum_le_sum (s:=S) (fun v _ => hu v)
    rw [sum_const,nsmul_eq_mul,mul_one] at h2
    have h3 := mul_le_mul_of_nonneg_left (h2.trans (Nat.cast_le.mpr hs))
      (show 0 ≤ 4/l by positivity)
    have eq : 4/l*A.k = 4*A.k/l := by ring
    linarith only [hb,h1,h3,eq]
  exact le_trans (exp_le_exp.mpr (by linarith : -2*(1+4*A.k/l) ≤ -2*∑ i ∈ J, A.b i)) (A.pr_lower J)

lemma muted_gain (n : ℕ) (J : Finset ℕ) (i v : ℕ) :
    (A.law n).ip (A.inc i v) (mute J) ≤ A.dz n i v ∧
    (i ∈ J → (A.law n).ip (A.inc i v) (mute J) = 0) := by
  constructor
  · apply Mean.mono; intro w
    exact mul_le_of_le_one_right (sub_nonneg.mpr (A.monoI (Nat.le_succ i) v w))
      (show mute J w ≤ 1 by rcases mute_bool J w with h|h <;> simp [h])
  · intro hi
    rw [Mean.ip,show A.inc i v * mute J = 0 by
      ext w; cases h : w i with
      | true => simp [mute_in hi w h]
      | false => by_cases hh : v ∈ A.e i <;> simp [inc,A.update,take,bit,h,hh],Mean.zero]

lemma lost_tail (hj : j ≤ n) (J : Finset ℕ) (hJ : J ⊆ Ico j n) (v) :
    (A.law n).ip (A.I n v) (A.signal J) =
      (∑ i ∈ Ico j n, (A.law n).ip (A.inc i v) (mute J)) - A.pr J * A.left n j v := by
  have he : ∑ i ∈ Ico j n, A.inc i v = A.I n v - A.I j v :=
    sum_Ico_sub (fun i => A.I i v) hj
  rw [A.ip_signal,← Mean.iSum,he,Mean.minus,Mean.ip,Mean.ip,A.silent (A.seen j v) hj hJ]
  unfold left Z Zt; ring

lemma suppressed (H : A.Directions n O y) (ha : 0 < a)
    (hl : A.Separated n S y a l) (hv : v ∈ S) (hs : a ≤ A.corr n (y v) n v)
    (hleft : ∀ i > j, i ≤ n → A.left n i v < l/2) (heps : ∀ i<n, v ∈ A.e i → A.err i ≤ l/8) :
    (∑ i ∈ Ico j n, (A.law n).ip (A.inc i v) (mute (A.stop n j S l))) ≤
       l*A.pay l/(8*A.k) := by
  let W := (A.partners n (y v) (a/(4*A.k))).filter (fun u => A.pair n v u < l)
  let J := A.stop n j S l
  apply le_trans _ (hl.fee v hv)
  unfold pair; rw [sum_comm]
  have sub : Ico j n ⊆ range n := fun _ h => mem_range.mpr (mem_Ico.mp h).2
  have pos (i u : ℕ) : 0 ≤ if v ∈ A.e i ∧ u ∈ A.e i then A.x i else 0 := by
    split; exact A.xp _; exact le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ =>
    sum_nonneg (fun u _ => pos i u)))
  apply sum_le_sum
  intro i hi
  have hin := (mem_Ico.mp hi).2
  have h0 := sum_nonneg (s:=W) (fun u _ => pos i u)
  have h := A.muted_gain n J i v
  by_cases hj : i ∈ J
  · exact (h.2 hj).le.trans h0
  apply h.1.trans
  rw [A.dz_eq hin]
  split
  next he =>
    by_cases hx : 0 < A.x i
    · have neither : ¬ (i = j ∨ l/4 ≤ A.Q i) :=
        fun he' => hj (mem_filter.mpr ⟨hi,⟨v,hv,he⟩,he'⟩)
      push Not at neither
      have lt := lt_of_le_of_ne (mem_Ico.mp hi).1 neither.1.symm
      obtain ⟨u,hu,he',_,ht⟩ := A.find_partner hin hx he (y v) (H.norm v)
        (H.mean v) ha hl.small hs (hleft i lt hin.le) neither.2 (heps i hin he)
      have hw : u ∈ W := mem_filter.mpr ⟨hu,ht⟩
      have hs1 := single_le_sum (fun w _ => pos i w) hw
      rw [ite_eq_left (show v ∈ A.e i ∧ u ∈ A.e i from ⟨he,he'⟩)] at hs1
      exact hs1
    · exact (le_of_not_gt hx).trans h0
  · exact h0


lemma interval (H : A.Directions n O y) (ha : 0 < a)
    (hl : A.Separated n S y a l) (he : S.Nonempty) (hc : S.card ≤ A.k)
    (hs : ∀ v ∈ S, a ≤ A.corr n (y v) n v)
    (heps : ∀ i<n, ∀ v∈ S, v∈ A.e i → A.err i ≤ l/8) :
    ∃ J ⊆ range n, (∀ i ∈ J, ∃ v ∈ S, v ∈ A.e i) ∧
      (∑ v ∈ S, (A.law n).ip (A.I n v) (A.signal J)) ≤ -(l*A.pay l)/4 := by
  have hk := A.kp
  have h0 := hl.lp
  have hp := A.pay_pos l
  have hz (v) (hv : v ∈ S) : l/2 ≤ A.Z n v := by
    have h := (A.law n).cs_one (H.norm v) (A.I n v)
    have hi : (A.law n).ip (A.I n v) (A.I n v) = A.Z n v := by rw [Mean.ip,A.idemI];rfl
    rw [hi] at h
    have h2 : a^2 ≤ A.Z n v := (pow_le_pow_left₀ ha.le (hs v hv) 2).trans h
    have h3 := (le_div_iff₀ (by positivity)).mp hl.small
    nlinarith [mul_le_mul_of_nonneg_left A.k3 h0.le]
  obtain ⟨j,hj,_,hL,hlt⟩ := A.cut n h0 S he hz
  let J := A.stop n j S l
  have sub : J ⊆ Ico j n := filter_subset _ _
  refine ⟨J,fun i hi => mem_range.mpr (mem_Ico.mp (sub hi)).2,
    fun i hi => (mem_filter.mp hi).2.1,?_⟩
  have hm (v) (hv : v ∈ S) :
      (A.law n).ip (A.I n v) (A.signal J) ≤ l*A.pay l/(8*A.k)-A.pr J*A.left n j v := by
    rw [A.lost_tail hj.le J sub]
    exact sub_le_sub (A.suppressed H ha hl hv (hs v hv)
      (fun i h hi => hlt i h hi v hv) (fun i hi hv' => heps i hi v hv hv')) le_rfl
  have h := sum_le_sum hm
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at h
  have hu : (S.card:ℝ) * (l*A.pay l/(8*A.k)) ≤ l*A.pay l/8 := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc)
      (by positivity : (0:ℝ) ≤ l*A.pay l/(8*A.k))).trans ?_
    apply le_of_eq; field_simp
  have hh := mul_le_mul (A.stop_prob n j hc h0) hL (by positivity) (A.pr_nn J)
  change A.pay l*(l/2) ≤ A.pr J * (∑ v ∈ S, A.left n j v) at hh
  linarith only [hu,h,hh,mul_pos h0 hp]
end Gain.Stream
