module

public import Matching.Frame
public import Matching.Coins

@[expose] public section


/-! A projection estimate for fixed schedules. We include the constant in
    the frame and project uncentred indicators. The noise has mean zero. -/
open Finset
open scoped Classical
noncomputable section
namespace Gain
namespace Mean
variable {P : Mean} {S : Finset RV}
lemma young' (P : Mean) (f g : RV) (a : ℝ) (ha : 0 < a) (c : ℝ) :
    2*c*P.ip f g ≤ a*P.ip f f + c^2/a*P.ip g g := by
  have h := P.nn (a • f - c • g)
  simp only [minus,minusR,sm,smR,P.sym g f] at h
  apply le_of_mul_le_mul_left _ ha
  have he := congrArg (fun x => x*P.ip g g) (div_mul_cancel₀ (c^2) ha.ne')
  linarith only [h,he]

lemma drift (F : P.Frame S) (f r : RV) {u Q k : ℝ} (hu : 0 < u) (hu' : u ≤ 2)
    (hk : 3 ≤ k) (hq : 0 ≤ Q) (hf : P.ip f f ≤ Q)
    (hr : P.ip r r ≤ (k-1)*(33/64*u)*Q) (ho : P.ip f r = 0) :
    2*P.ip (P.proj S f) (P.proj S r) - u*P.ip (P.proj S f) (P.proj S f) ≤
      (k-2-1/8)*Q := by
  have H1 := P.young' (P.proj S f) (P.proj S r) u hu (3/4)
  have H2 := P.young' (P.res S f) (P.res S r) (1/4) (by norm_num) (-1/4)
  rw [F.split,F.split,F.split,ho] at H2
  have H3 : (1/4 : ℝ) ≤ (3/4)^2/u := (le_div_iff₀ hu).mpr (by linarith)
  have H4 := mul_le_mul_of_nonneg_left hr (show 0 ≤ (3/4:ℝ)^2/u by positivity)
  have eq := div_mul_cancel₀ ((3/4:ℝ)^2) hu.ne'
  have eq' : (3/4:ℝ)^2/u*((k-1)*(33/64*u)*Q) = (3/4:ℝ)^2*((k-1)*(33/64)*Q) := by
    rw [show (k-1)*(33/64*u)*Q = u*((k-1)*(33/64)*Q) by ring,← mul_assoc,eq]
  rw [eq'] at H4
  have H5 := mul_le_mul_of_nonneg_right H3 (P.nn (P.res S r))
  rw [F.split] at H5
  linarith only [hf,H1,H2,H4,H5,P.nn (P.proj S f),mul_le_mul_of_nonneg_right hk hq,hq]

lemma proj_add (P : Mean) (S : Finset RV) (x y : RV) :
    P.proj S (x+y) = P.proj S x + P.proj S y := by
  simp [proj,plus,add_smul,sum_add_distrib]
lemma proj_sub (P : Mean) (S : Finset RV) (x y : RV) :
    P.proj S (x-y) = P.proj S x - P.proj S y := by
  simp [proj,minus,sub_smul,sum_sub_distrib]
lemma proj_sm (P : Mean) (S : Finset RV) (c : ℝ) (x : RV) :
    P.proj S (c • x) = c • P.proj S x := by simp [proj,sm,smul_sum,mul_smul]
end Mean

namespace Stream
variable (A : Stream) {n i j : ℕ} {S : Finset RV}
def η (i : ℕ) := A.take i - A.b i • A.F i
lemma predictable {g : RV} (h : i < n) (hg : Past i g) :
    (A.law n).ip (A.η i) g = 0 := by
  rw [η,Mean.minus,Mean.sm, Mean.ip,Mean.ip,take,mul_assoc,A.coin h ((A.seenF i).times hg),sub_self]
lemma eta_old (i : ℕ) : Past (i+1) (A.η i) :=
  (A.seenT i).minus (((A.seenF i).later (Nat.le_succ _)).sm _)
lemma independent (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    (A.law n).ip (A.η i) (A.η j) = 0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [Mean.sym]; exact A.predictable hj ((A.eta_old _).later h)
  · exact A.predictable hi ((A.eta_old _).later h)
lemma mean_noise (hi : i < n) : (A.law n).ip (A.η i) 1 = 0 :=
  A.predictable hi (fun _ _ _ _ => rfl)
lemma normF (hi : i ≤ n) : (A.law n).ip (A.F i) (A.F i) = A.Q i := by
  rw [Mean.ip,show A.F i*A.F i = A.F i by
    ext w; rcases A.boolF i w with h|h <;> simp [h], A.qeq hi]
lemma normT (hi : i < n) : (A.law n).ip (A.take i) (A.take i) = A.x i := by
  rw [Mean.ip,show A.take i*A.take i = A.take i by
    ext w; rcases A.boolT i w with h|h <;> simp [h], A.paid hi]
lemma normη (hi : i < n) : (A.law n).ip (A.η i) (A.η i) ≤ A.b i := by
  have h := A.normT hi
  rw [show A.take i = A.η i + A.b i • A.F i by rw [η,sub_add_cancel]] at h
  simp only [Mean.plus, Mean.plusR, Mean.sm, Mean.smR,
    (A.law n).sym (A.F i) (A.η i), A.predictable hi (A.seenF i)] at h
  have hf : A.Q i ≤ 1 := by
    rw [← (A.law i).one]
    apply Mean.mono
    intro w; rcases A.boolF i w with h|h <;> simp [h]
  have hn := mul_nonneg (sq_nonneg (A.b i)) ((A.law n).nn (A.F i))
  have hx : A.x i ≤ A.b i := mul_le_of_le_one_right (A.bp i) hf
  linarith only [h,hn,hx]

def fee (n : ℕ) (S : Finset RV) (i : ℕ) : ℝ :=
  let y := (A.law n).proj S (A.η i)
  (A.law n).ip y y / A.b i

lemma fees (F : (A.law n).Frame S) :
    ∑ i ∈ range n, A.fee n S i ≤ (S.card:ℝ)-1 := by
  have he (i) (hi : i ∈ range n) : A.fee n S i =
      ∑ y ∈ S.erase 1, (A.law n).ip (A.η i) y ^ 2 / A.b i := by
    dsimp only [fee]
    rw [F.projSq,← add_sum_erase S _ F.const, A.mean_noise (mem_range.mp hi),zero_pow (by decide : 2 ≠ 0),zero_add]; simp [div_eq_mul_inv,sum_mul]
  rw [sum_congr rfl he, sum_comm]
  have h1 := card_pos.mpr (show S.Nonempty from ⟨_,F.const⟩)
  have hu (y) (hy : y ∈ S.erase 1) :
      ∑ i ∈ range n, (A.law n).ip (A.η i) y ^ 2 / A.b i ≤ 1 :=
    ((A.law n).bessel (range n) A.η A.b
      (fun _ h _ h' ne => A.independent (mem_range.mp h) (mem_range.mp h') ne)
      (fun _ hi => A.normη (mem_range.mp hi)) y).trans (F.diag y (mem_erase.mp hy).2).le
  simpa [card_erase_of_mem F.const,Nat.cast_sub h1] using sum_le_sum hu

lemma norms (hi : i < n) (hb : 0 < A.b i) :
    (A.law n).ip (A.R i) (A.R i) ≤ (A.k-1:ℝ)*(A.γ i*A.Q i+A.err i) ∧
    (A.law n).ip (A.F i) (A.R i) = 0 := by
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.target hi.le hb) (by linarith [A.k3] : (0:ℝ) ≤ A.k-1))
    rw [← Mean.scale]
    exact (A.law n).mono fun w => mul_le_mul_of_nonneg_right (A.upR i w) (A.posR i w)
  · rw [Mean.ip,show A.F i*A.R i = 0 by
      ext w; simp [R,F,vacant]; split <;> simp_all, Mean.zero]


lemma lowQ (hi : i < n) (hb : 0 < A.b i) :
    (A.law n).ip (A.N i - 1) (A.N i - 1) ≤ 2*A.k*(A.Q i+3*A.err i) := by
  obtain ⟨h1,h2⟩ := A.norms hi hb
  rw [show A.N i - 1 = A.R i - A.F i by rw [R,add_sub_cancel_right],Mean.minus,Mean.minusR,Mean.minusR,
      (A.law n).sym (A.R i) (A.F i),h2,A.normF hi.le]
  have h3 := mul_le_mul_of_nonneg_left (A.gu i) (show 0 ≤ (A.k:ℝ)-1 by linarith [A.k3])
  linarith only [h1,mul_le_mul_of_nonneg_right h3 (A.qp i), A.qp i, mul_nonneg A.kp.le (A.qp i),A.ep i,mul_nonneg A.kp.le (A.ep i)]

lemma change (F : (A.law n).Frame S) (hi : i < n) :
    let P := A.law n
    let u := P.proj S (A.take i)
    2*P.ip (P.proj S (A.N i)) u + A.k*P.ip u u ≤
      (A.k-1/10:ℝ)*A.x i + 101*A.k*A.fee n S i + 6*A.k*A.err i := by
  let P := A.law n
  have F' : P.Frame S := F
  have kp := A.kp
  by_cases hb : A.b i = 0
  · have ht : P.ip (P.proj S (A.take i)) (P.proj S (A.take i)) = 0 :=
      le_antisymm ((F'.proj_le _).trans (by rw [show P = _ from rfl, A.normT hi,x,hb,zero_mul])) (P.nn _)
    have hcs := P.cs (P.proj S (A.N i)) (P.proj S (A.take i))
    rw [ht,mul_zero] at hcs
    have hz := (sq_nonpos_iff _).mp hcs
    dsimp only
    simp [fee,x,hb] at ht hz ⊢
    unfold P at ht hz; rw [ht,hz];simp;have := A.ep i;positivity
  have bp := lt_of_le_of_ne (A.bp i) (Ne.symm hb)
  obtain ⟨hr,ho⟩ := A.norms hi bp
  let r := A.R i
  let f := A.F i
  let y := P.proj S (A.η i)
  let b := A.b i
  let d := (A.k:ℝ)*b-1
  have h1 : 0 ≤ (A.k:ℝ)*b := mul_nonneg kp.le bp.le
  have hu : (A.k:ℝ)*b ≤ 1+1/32 := A.bu i
  have hq := A.qp i
  have hk := A.k3
  have h2 : A.γ i ≤ 33/64*(2-A.k*b) := by unfold γ b; linarith [h1,A.bu i]
  let Q := A.Q i+3*A.err i
  have hp := A.ep i
  have h0 : A.Q i ≤ Q := by unfold Q;linarith
  have h3 : P.ip r r ≤ (A.k-1:ℝ)*(33/64*(2-A.k*b))*Q := by
    rw [mul_assoc]
    refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    unfold Q
    linarith only [mul_le_mul_of_nonneg_right h2 hq,mul_le_mul_of_nonneg_right hu hp,hp]
  have drift := Mean.drift F' f r (by linarith : 0 < 2-A.k*b) (by linarith)
    hk (hq.trans h0) ((A.normF hi.le).le.trans h0) h3 ho
  let g := r + d • f
  have hg : P.ip (P.proj S g) (P.proj S g) ≤ 2*A.k*(A.Q i+3*A.err i) := by
    apply (F'.proj_le _).trans
    unfold g
    have hf : P.ip f f = A.Q i := A.normF hi.le
    have hof : P.ip f r = 0 := ho
    rw [Mean.plus,Mean.plusR,Mean.plusR,Mean.sm,Mean.smR,Mean.smR,P.sym r f,hof,Mean.sm,hf]
    have hd : d^2 ≤ 1 := by unfold d; nlinarith
    change _ ≤ 2*A.k*Q
    have hu2 := h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [h1] : (33/64:ℝ)*(2-A.k*b) ≤ 33/32) (by linarith only [hk] : (0:ℝ) ≤ A.k-1)) (hq.trans h0))
    have h4 : d * (d * A.Q i) ≤ Q := by rw [←mul_assoc,←sq]; exact (mul_le_of_le_one_left hq hd).trans h0

    have h6 : 0 ≤ Q := hq.trans h0
    simp only [mul_zero, add_zero, zero_add]
    refine (add_le_add hu2 h4).trans ?_
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk]) h6
  have hc : 2 * P.ip (P.proj S g) y ≤ b*Q / 50 + 100*A.k*A.fee n S i := by
    have hh := P.young' (P.proj S g) y (b/(100*A.k)) (by change 0 < A.b i/(100*A.k); positivity) 1
    have hm := mul_le_mul_of_nonneg_left hg (show 0 ≤ b/(100*A.k) by exact div_nonneg bp.le (by positivity))
    have e : b/(100*A.k) * (2*A.k*(A.Q i+3*A.err i)) = b*Q/50 := by unfold Q; field_simp; ring
    have e' : 1^2/(b/(100*A.k))*P.ip y y = 100*A.k*A.fee n S i := by
      change _ = 100*A.k*(P.ip y y/b)
      rw [div_div_eq_mul_div]; ring
    rw [e] at hm
    rw [e'] at hh
    linarith only [hm,hh]
  have hfee : A.k * P.ip y y ≤ (A.k:ℝ)*A.fee n S i := by
    apply mul_le_mul_of_nonneg_left _ kp.le
    exact (le_div_iff₀ bp).mpr (mul_le_of_le_one_right (P.nn _) (by linarith [A.half i]))
  have hc1 : P.proj S 1 = 1 := by
    unfold Mean.proj
    rw [sum_eq_single_of_mem 1 F'.const,F'.diag _ F'.const, one_smul]
    intro v hv hn; rw [F'.off _ F'.const _ hv hn.symm,zero_smul]
  have hN : P.proj S (A.N i) = P.proj S r - P.proj S f + 1 := by
    have e : A.N i = r-f+1 := by unfold r f R; abel
    rw [e,Mean.proj_add,Mean.proj_sub,hc1]
  have hT : P.proj S (A.take i) = y + b • P.proj S f := by
    unfold y η b f; rw [Mean.proj_sub,Mean.proj_sm,sub_add_cancel]
  have hy : P.ip 1 (P.proj S (A.take i)) = A.x i := by
    rw [P.sym,F'.test _ F'.const,Mean.oneR]; exact A.paid hi
  change 2*P.ip (P.proj S (A.N i)) (P.proj S (A.take i)) +
    A.k*P.ip (P.proj S (A.take i)) (P.proj S (A.take i)) ≤ _
  rw [hN,Mean.plus,hy, hT]
  unfold g d at hc
  rw [Mean.proj_add,Mean.proj_sm,Mean.plus,Mean.sm] at hc
  simp only [Mean.minus,Mean.plus,Mean.plusR,Mean.smR,Mean.sm,
    P.sym y (P.proj S f), P.sym (P.proj S r) (P.proj S f)]
  rw [show A.x i = b*A.Q i from rfl] 
  have he := mul_le_mul_of_nonneg_left drift (show 0 ≤ b from bp.le)
  have h4 : b ≤ 1/2 := A.half i
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hp) kp.le
  have h6 := mul_nonneg kp.le hp
  have h7 := mul_nonneg (show 0 ≤ b from bp.le) (hq.trans h0)
  have h8 := mul_nonneg (show 0 ≤ b from bp.le) hp
  unfold Q at he hc h7
  linarith only [hc,hfee,he,h5,h6,h7,h8]
end Stream
end Gain
