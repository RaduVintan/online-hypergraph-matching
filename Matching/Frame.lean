module

public import Matching.Mean

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Gain.Mean
variable {P : Mean} {S : Finset RV}
structure Frame (P : Mean) (S : Finset RV) : Prop where
  const : (1 : RV) ∈ S
  diag : ∀ f ∈ S, P.ip f f = 1
  off : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → P.ip f g = 0

def proj (P : Mean) (S : Finset RV) (f : RV) : RV := ∑ y ∈ S, P.ip f y • y
def res (P : Mean) (S : Finset RV) (f : RV) : RV := f - P.proj S f

namespace Frame
variable (F : P.Frame S)
include F
lemma test (f : RV) {y} (hy : y ∈ S) : P.ip (P.proj S f) y = P.ip f y := by
  unfold proj
  rw [iSum,sum_eq_single_of_mem y hy, sm, F.diag y hy, mul_one]
  intro x hx hn; rw [sm,F.off x hx y hy hn,mul_zero]
lemma perp (f : RV) {y} (hy : y ∈ S) : P.ip (P.res S f) y = 0 := by
  rw [res,minus,F.test _ hy,sub_self]
lemma mean (f : RV) : P (P.res S f) = 0 := by simpa using F.perp f F.const
lemma pair (f g : RV) : P.ip (P.proj S f) (P.proj S g) =
    ∑ y ∈ S, P.ip f y * P.ip g y := by
  conv_lhs => arg 3; unfold proj
  rw [iSumR]
  apply sum_congr rfl
  intro y hy; rw [smR,F.test f hy,mul_comm]
lemma split (f g : RV) :
    P.ip (P.res S f) (P.res S g) = P.ip f g - P.ip (P.proj S f) (P.proj S g) := by
  have orth (a b : RV) : P.ip (P.res S a) (P.proj S b) = 0 := by
    unfold proj; rw [iSumR]
    apply sum_eq_zero; intro y hy; rw [smR,F.perp a hy,mul_zero]
  have h := orth f g
  have h' := orth g f
  unfold res at h h' ⊢
  rw [minus] at h h'
  rw [minusR, minus, minus,P.sym (P.proj S f) g, P.sym (P.proj S f) (P.proj S g)]
  rw [P.sym (P.proj S f) (P.proj S g)] at h
  linarith
lemma proj_le (f : RV) : P.ip (P.proj S f) (P.proj S f) ≤ P.ip f f := by
  have h := P.nn (P.res S f); rw [F.split] at h; linarith
lemma res_le (f : RV) : P.ip (P.res S f) (P.res S f) ≤ P.ip f f := by
  rw [F.split]; exact sub_le_self _ (P.nn _)
lemma projSq (f : RV) : P.ip (P.proj S f) (P.proj S f) = ∑ y ∈ S, P.ip f y ^ 2 := by
  rw [F.pair]; simp [sq]
lemma transfer (f g : RV) : P.ip f (P.res S g) =
    P.ip (P.res S f) (P.res S g) := by
  have h : P.ip (P.proj S f) (P.res S g) = 0 := by
    rw [P.sym]; unfold proj; rw [iSumR]; apply sum_eq_zero
    intro y hy; rw [smR,F.perp _ hy,mul_zero]
  conv_rhs => arg 2; unfold res
  rw [minus,h,sub_zero]

lemma extend {f : RV} (hd : P.ip f f = 1) (ho : ∀ v ∈ S, P.ip f v = 0) :
    P.Frame (insert f S) := by
  refine ⟨mem_insert_of_mem F.const,?_,?_⟩
  · intro v hv
    rcases mem_insert.mp hv with h|h
    · rw [h]; exact hd
    · exact F.diag _ h
  · intro v hv u hu ne
    rcases mem_insert.mp hv with h|h <;> rcases mem_insert.mp hu with g|g
    · exact (ne (h.trans g.symm)).elim
    · rw [h]; exact ho _ g
    · rw [g,P.sym]; exact ho _ h
    · exact F.off _ h _ g ne
end Frame

variable {V : Type}
def energy (P : Mean) (U : Finset V) (I : V → RV) (f : RV) : ℝ :=
  ∑ v ∈ U, P.ip (I v) f ^ 2

lemma frame_bound (F : P.Frame S) (U : Finset V) (I : V → RV) :
    ∑ f ∈ S, P.energy U I f ≤ ∑ v ∈ U, P.ip (I v) (I v) := by
  unfold energy; rw [sum_comm]; apply sum_le_sum
  intro v hv; rw [← F.projSq]; exact F.proj_le _

/-- Pick an orthonormal family until no remaining direction carries
    more than D units of terminal energy. -/
lemma spread (P : Mean) (U : Finset V) (I : V → RV) (D : ℝ) (hd : 0 < D) :
    ∃ S, P.Frame S ∧ ((S.card:ℝ)-1)*D ≤ ∑ v ∈ U, P.ip (I v) (I v) ∧
    ∀ y : RV, ∑ v ∈ U, P.ip y (P.res S (I v)) ^ 2 ≤ D * P.ip y y := by
  let rich := fun S : Finset RV => P.Frame S ∧ ∀ y ∈ S, y ≠ 1 → D ≤ P.energy U I y
  let X := ∑ v ∈ U, P.ip (I v) (I v)
  have upper (S) (h : rich S) : ((S.card:ℝ)-1)*D ≤ X := by
    have H := sum_le_sum (s:=S.erase 1) (f:=fun _ => D)
      (fun y hy => h.2 y (mem_erase.mp hy).2 (mem_erase.mp hy).1)
    have hp := card_pos.mpr (show S.Nonempty from ⟨_,h.1.const⟩)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem h.1.const,Nat.cast_sub hp,Nat.cast_one] at H
    exact H.trans ((sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun _ _ _ => sum_nonneg (fun _ _ => sq_nonneg _))).trans (frame_bound h.1 U I))
  obtain ⟨m,hm⟩ := exists_nat_gt (X/D+1)
  let T := (range m).filter fun d => ∃ S, rich S ∧ S.card = d
  have inT (S) (h : rich S) : S.card ∈ T := by
    have hl := (le_div_iff₀ hd).mpr (upper S h)
    exact mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast
      (show (S.card:ℝ) < m by linarith)),S,h,rfl⟩
  have h1 : rich {1} := by
    simp [rich]
    exact ⟨by simp,by simp [P.one],by simp⟩
  have ht := max'_mem T ⟨_,inT _ h1⟩
  obtain ⟨S,H,hS⟩ := (mem_filter.mp ht).2
  have F := H.1
  refine ⟨S,F,upper S H,fun y => ?_⟩
  let g := P.res S y
  have he : ∑ v ∈ U, P.ip y (P.res S (I v)) ^ 2 = P.energy U I g := by
    apply sum_congr rfl; intro v _
    rw [F.transfer y,P.sym g, F.transfer (I v),P.sym]
  rw [he]
  have hx : P.ip g g ≤ P.ip y y := F.res_le _
  by_cases hg : P.ip g g = 0
  · have hz : P.energy U I g = 0 := by
      apply sum_eq_zero
      intro v _
      have hh := P.cs (I v) g
      rw [hg,mul_zero] at hh
      exact le_antisymm hh (sq_nonneg _)
    rw [hz]; exact mul_nonneg hd.le (P.nn _)
  have hpos := lt_of_le_of_ne (P.nn g) (Ne.symm hg)
  let b := √(P.ip g g)
  have hb : 0 < b := Real.sqrt_pos.mpr hpos
  have hb2 : b^2 = P.ip g g := Real.sq_sqrt hpos.le
  let f := b⁻¹ • g
  have diag : P.ip f f = 1 := by
    unfold f; rw [sm,smR,← hb2]; field_simp
  have off : ∀ v ∈ S, P.ip f v = 0 := by
    intro v hv; unfold f g; rw [sm,F.perp _ hv,mul_zero]
  have nf : f ∉ S := fun h => one_ne_zero (diag.symm.trans (off _ h))
  by_contra! habs
  have he' : D ≤ P.energy U I f := by
    have eq : P.energy U I f = b⁻¹ ^ 2 * P.energy U I g := by
      unfold energy f; rw [mul_sum]; apply sum_congr rfl; intro v _; rw [smR,mul_pow]
    rw [eq,inv_pow,inv_mul_eq_div, hb2,le_div_iff₀ hpos]
    exact (mul_le_mul_of_nonneg_left hx hd.le).trans habs.le
  have hn : rich (insert f S) := by
    refine ⟨F.extend diag off,fun z hz hne => ?_⟩
    rcases mem_insert.mp hz with e|e
    · rw [e]; exact he'
    · exact H.2 z e hne
  have hl := le_max' _ _ (inT _ hn)
  rw [← hS] at hl
  rw [card_insert_of_notMem nf] at hl
  omega
end Gain.Mean
