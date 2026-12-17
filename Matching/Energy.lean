module

public import Matching.Project

@[expose] public section


open Finset Real
open scoped Classical
noncomputable section
namespace Gain.Stream
variable (A : Stream) (n : ℕ)

def V := (range n).biUnion A.e
def Z (v : ℕ) := A.law n (A.I n v)
def H (f : ℕ) := ∑ v ∈ A.e f, A.I n v
def loss (f : ℕ) := (A.law n).ip (A.H n f - 1) (A.H n f - 1)
def Opt (O : Finset ℕ) := O ⊆ range n ∧ (↑O : Set ℕ).PairwiseDisjoint A.e
def U (O : Finset ℕ) := O.biUnion A.e

variable {n} {O S : Finset ℕ}
lemma vertices {i : ℕ} (hi : i < n) : A.e i ⊆ A.V n :=
  fun _ h => mem_biUnion.mpr ⟨i,mem_range.mpr hi,h⟩
lemma covered (ho : A.Opt n O) : A.U O ⊆ A.V n := biUnion_subset_biUnion_of_subset_left A.e ho.1
lemma zp (n v) : 0 ≤ A.Z n v := (A.law n).pos (A.posI n v)
lemma zu (n v) : A.Z n v ≤ 1 :=
  ((A.law n).mono (g:=1) (A.upI n v)).trans (A.law n).one.le

lemma total (n : ℕ) : ∑ v ∈ A.V n, A.Z n v = (A.k:ℝ)*A.X n := by
  let L := fun i => ∑ v ∈ A.V n, A.law n (A.I i v)
  have h (i) (hi : i ∈ range n) : L (i+1)-L i = (A.k:ℝ)*A.x i := by
    unfold L
    rw [← sum_sub_distrib,← sum_subset (A.vertices (mem_range.mp hi)) (by
      intro v _ hv; simp [A.update, hv])]
    have he (v) (hv : v ∈ A.e i) :
        A.law n (A.I (i+1) v) - A.law n (A.I i v) = A.x i := by
      rw [A.update,ite_eq_left hv,Mean.add,A.paid (mem_range.mp hi)]; ring
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,A.rank]
  have he := sum_congr rfl h
  rw [sum_range_sub,← mul_sum,show L 0 = 0 by simp [L],sub_zero] at he
  exact he

lemma on_opt (ho : A.Opt n O) :
    ∑ f ∈ O, A.law n (A.H n f) = ∑ v ∈ A.U O, A.Z n v := by
  rw [U,sum_biUnion ho.2]
  exact sum_congr rfl (fun i _ => (A.law n).sum _ _)
def miss (n i : ℕ) := vacant (A.H n i)
def W (n i : ℕ) := A.law n (A.miss n i)
lemma miss_pos (n i w) : 0 ≤ A.miss n i w := by unfold miss vacant;split <;> simp
lemma Wp (n i) : 0 ≤ A.W n i := (A.law n).pos (A.miss_pos n i)
lemma WQ {i} (hi : i < n) : A.W n i ≤ A.Q i := by
  rw [← A.qeq hi.le]
  apply (A.law n).mono
  intro w
  by_cases h : A.H n i w = 0
  · have h0 : A.N i w ≤ A.H n i w := by
      unfold H N; rw [Finset.sum_apply,Finset.sum_apply]
      exact sum_le_sum fun v _ => A.monoI hi.le v w
    have he : A.N i w = 0 := (A.count i w).resolve_right (by linarith)
    simp [miss,F,vacant,h,he]
  · simp only [miss,vacant,ite_eq_right h]
    rcases A.boolF i w with he|he <;>simp [he]
def deficit (n : ℕ) (O : Finset ℕ) :=
  A.k * A.X n - O.card + 2 * ∑ i ∈ O, A.W n i
def slack (i : ℕ) := A.law i (A.R i) + A.k*A.x i - (1+1/64)*A.Q i

lemma H_lb {i : ℕ} (hi : i < n) : 1 + A.Q i / 64 + A.slack i ≤ A.law n (A.H n i) := by
  have he : 1 + A.Q i / 64 + A.slack i ≤ A.law n (A.N i)+A.k*A.x i := by
    rw [slack,← A.past hi.le (A.pastR i), R, Mean.add, Mean.sub,Mean.one,A.qeq hi.le]; linarith
  rw [← A.paid hi,← Mean.scale,← Mean.add,← A.update_sum] at he
  refine he.trans ((A.law n).mono ?_)
  intro w; unfold H; rw [Finset.sum_apply,Finset.sum_apply]
  exact sum_le_sum (fun v _ => A.monoI hi v w)
lemma H_count (n i w) : A.H n i w = 0 ∨ 1 ≤ A.H n i w := by
  unfold H; rw [Finset.sum_apply]
  by_cases h : ∀ v ∈ A.e i, A.I n v w = 0
  · exact .inl (sum_eq_zero h)
  push Not at h
  obtain ⟨v,hv,hn⟩ := h
  exact .inr (((A.boolI n v w).resolve_left hn).ge.trans (single_le_sum (fun u _ => A.posI n u w) hv))
lemma hit_sum (ho : A.Opt n O) :
    (O.card:ℝ) - (∑ f ∈ O, A.W n f) ≤ ∑ v ∈ A.U O, A.Z n v := by
  rw [← A.on_opt ho]
  have h (i) (hi : i ∈ O) : 1-A.W n i ≤ A.law n (A.H n i) := by
    rw [W,← (A.law n).one,←Mean.sub]
    apply (A.law n).mono
    intro w
    rcases A.H_count n i w with he|he
    · simp [miss,vacant,he]
    · exact (sub_le_self _ (A.miss_pos n i w)).trans he
  simpa [sum_sub_distrib] using sum_le_sum h
lemma base (ho : A.Opt n O) :
    (O.card:ℝ) - A.deficit n O ≤ ∑ v ∈ A.U O, A.Z n v ∧
    (∑ v ∈ A.U O, A.Z n v) ≤ (A.k:ℝ)*A.X n := by
  have h := (sum_le_sum_of_subset_of_nonneg (A.covered ho)
    (f:= A.Z n) (fun v _ _ => A.zp n v)).trans (A.total n).le
  unfold deficit
  exact ⟨by linarith [A.hit_sum ho],h⟩
lemma def_pos (ho : A.Opt n O) : 0 ≤ A.deficit n O := by
  have H := (A.hit_sum ho).trans (A.base ho).2
  unfold deficit
  linarith only [H,sum_nonneg (s:=O) (fun i _ => A.Wp n i)]
lemma def_ub (ho : A.Opt n O) :
    A.deficit n O + 128*(∑ i ∈ O,A.slack i) ≤ 129*(A.k*A.X n-O.card) := by
  have h := sum_le_sum (fun i (hi : i ∈ O) => A.H_lb (mem_range.mp (ho.1 hi)))
  rw [A.on_opt ho,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h
  simp only [div_eq_mul_inv,←sum_mul] at h
  have hW := sum_le_sum (s:=O) (fun i hi => A.WQ (mem_range.mp (ho.1 hi)))
  unfold deficit;linarith only [h,(A.base ho).2,hW]

lemma loss_step {i : ℕ} (_hi : i < n) :
    A.loss n i ≤ A.k*(A.law n (A.H n i)-1) + (A.k+1:ℝ)*A.W n i := by
  have hle (w) : A.H n i w ≤ A.k := by
    unfold H; rw [Finset.sum_apply]
    simpa [A.rank] using sum_le_sum (s:=A.e i) (fun u _ => A.upI n u w)
  have hs : A.loss n i ≤ A.law n ((A.k:ℝ) • (A.H n i-1) + (A.k+1:ℝ) • A.miss n i) := by
    apply (A.law n).mono
    intro w
    change (A.H n i w-1)*(A.H n i w-1) ≤ (A.k:ℝ)*(A.H n i w-1)+(A.k+1:ℝ)*A.miss n i w
    rcases A.H_count n i w with h|h
    · rw [miss,vacant,ite_eq_left h,h];linarith
    · nlinarith [hle w,mul_nonneg (show (0:ℝ) ≤ A.k+1 by positivity) (A.miss_pos n i w)]
  rw [Mean.add,Mean.scale,Mean.scale,Mean.sub,Mean.one] at hs
  exact hs

lemma total_loss (ho : A.Opt n O) :
    ∑ f ∈ O, A.loss n f ≤ (A.k:ℝ)*A.deficit n O := by
  have hu := sum_le_sum (fun i (hi : i ∈ O) => A.loss_step (mem_range.mp (ho.1 hi)))
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_const,
    nsmul_eq_mul,mul_one,A.on_opt ho] at hu
  have hs := (A.base ho).2
  unfold deficit
  have hn := sum_nonneg (s:=O) (fun i _ => A.Wp n i)
  linarith only [hu,mul_le_mul_of_nonneg_left hs A.kp.le,
    mul_le_mul_of_nonneg_right A.k3 hn,hn]

def energy (n : ℕ) (S : Finset RV) (t : ℕ) :=
  ∑ v ∈ A.V n, ∑ y ∈ S, (A.law n).ip (A.I t v) y ^ 2
lemma incr {i : ℕ} (hi : i < n) {B : Finset RV} (F : (A.law n).Frame B) :
    A.energy n B (i+1) - A.energy n B i ≤
      ((A.k:ℝ)-1/10)*A.x i + 101*A.k*A.fee n B i + 6*A.k*A.err i := by
  let P := A.law n
  apply le_trans _ (A.change F hi)
  apply le_of_eq
  unfold energy
  rw [← sum_sub_distrib,← sum_subset (A.vertices hi) (by
    intro v _ hv; simp [A.update,hv])]
  rw [F.pair,F.projSq,mul_sum,mul_sum,←sum_add_distrib]
  simp only [← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [N,Mean.iSum]
  have eq (v) (hv : v ∈ A.e i) :
      P.ip (A.I (i+1) v) y ^ 2 - P.ip (A.I i v) y ^ 2 =
        2*P.ip (A.I i v) y*P.ip (A.take i) y + P.ip (A.take i) y ^ 2 := by
    rw [A.update,ite_eq_left hv,Mean.plus]; ring
  unfold P at eq
  rw [sum_congr rfl eq,sum_add_distrib,sum_const,nsmul_eq_mul,A.rank,←sum_mul,←mul_sum]; ring

lemma projected {B : Finset RV} (F : (A.law n).Frame B) :
    A.energy n B n ≤ ((A.k:ℝ)-1/10)*A.X n + 101*A.k*(B.card-1:ℝ) + 6*A.k*A.Λ n := by
  have he := sum_le_sum (fun i (h : i ∈ range n) => A.incr (mem_range.mp h) F)
  rw [sum_range_sub,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,←mul_sum,
    show A.energy n B 0 = 0 by simp [energy],sub_zero] at he
  exact he.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (A.fees F) (by positivity))) le_rfl)

def D : ℝ := 10000*A.k^2
lemma residual (ho : A.Opt n O) :
    ∃ B : Finset RV, (A.law n).Frame B ∧
      (O.card:ℝ) - A.deficit n O - (A.k-1/20:ℝ)*A.X n - 6*A.k*A.Λ n ≤
        ∑ v ∈ A.U O, (A.law n).ip ((A.law n).res B (A.I n v)) ((A.law n).res B (A.I n v)) ∧
      ∀ y : RV, ∑ v ∈ A.U O, (A.law n).ip y ((A.law n).res B (A.I n v)) ^ 2 ≤
        A.D*(A.law n).ip y y := by
  have hk := A.kp
  obtain ⟨B,F,hb,hs⟩ := (A.law n).spread (A.U O) (A.I n) A.D (by unfold D; positivity)
  refine ⟨B,F,?_,hs⟩
  have hh := A.projected F
  simp_rw [F.split,F.projSq] 
  rw [sum_sub_distrib]
  have he (v) : (A.law n).ip (A.I n v) (A.I n v) = A.Z n v := by rw [Mean.ip,A.idemI]; rfl
  simp_rw [he] at hb ⊢
  have hp : ∑ v ∈ A.U O, ∑ y ∈ B, (A.law n).ip (A.I n v) y ^ 2 ≤ A.energy n B n :=
    sum_le_sum_of_subset_of_nonneg (A.covered ho) (fun v _ _ => sum_nonneg (fun y _ => sq_nonneg _))
  have ht := hb.trans (A.base ho).2
  unfold D at ht
  have hsmall : 10000*(A.k:ℝ)*(B.card-1:ℝ) ≤ A.X n := by
    apply le_of_mul_le_mul_left _ hk; linarith only [ht]
  have hx : 0 ≤ A.X n := sum_nonneg (fun i _ => A.xp i)
  linarith only [hh,hp,hsmall,hx,(A.base ho).1]
end Gain.Stream
