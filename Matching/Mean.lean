module

public import Matching.Base

@[expose] public section


/-! Probability calculations with a positive normalized functional.
    All expectations constructed below are finite sums. -/
open Finset
open scoped Classical
noncomputable section
namespace Gain
abbrev Ω := ℕ → Bool
abbrev RV := Ω → ℝ

structure Mean where
  ev : RV → ℝ
  add : ∀ f g, ev (f+g) = ev f + ev g
  scale : ∀ (a : ℝ) f, ev (a • f) = a*ev f
  mono : ∀ {f g}, (∀ w, f w ≤ g w) → ev f ≤ ev g
  one : ev 1 = 1

namespace Mean
variable (P : Mean)
instance : CoeFun Mean (fun _ => RV → ℝ) := ⟨Mean.ev⟩
@[simp] lemma const (c : ℝ) : P (fun _ => c) = c := by
  simpa [one] using (show P (fun _ => c*(1:ℝ)) = c*P 1 from P.scale c 1)
@[simp] lemma zero : P 0 = 0 := P.const 0
lemma pos {f : RV} (hf : ∀ w, 0 ≤ f w) : 0 ≤ P f := by
  rw [← P.zero]; exact P.mono hf
lemma sub (f g : RV) : P (f-g) = P f - P g := by
  have := P.add (f-g) g; rw [sub_add_cancel] at this; linarith
lemma sum {ι : Type} (s : Finset ι) (f : ι → RV) :
    P (∑ i ∈ s, f i) = ∑ i ∈ s, P (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha,add,ih]

def ip (f g : RV) := P (f*g)
lemma sym (f g : RV) : P.ip f g = P.ip g f := by unfold ip; rw [mul_comm]
lemma plus (f g h : RV) : P.ip (f+g) h = P.ip f h + P.ip g h := by
  unfold ip; rw [add_mul,add]
lemma minus (f g h : RV) : P.ip (f-g) h = P.ip f h - P.ip g h := by
  unfold ip; rw [sub_mul,sub]
lemma sm (a : ℝ) (f g : RV) : P.ip (a • f) g = a * P.ip f g := by
  unfold ip; rw [smul_mul_assoc,scale]
lemma plusR (h f g : RV) : P.ip h (f+g) = P.ip h f + P.ip h g := by
  rw [sym,plus,P.sym f,P.sym g]
lemma minusR (h f g : RV) : P.ip h (f-g) = P.ip h f - P.ip h g := by
  rw [sym,minus,P.sym f,P.sym g]
lemma smR (a : ℝ) (f g : RV) : P.ip f (a • g) = a * P.ip f g := by
  rw [sym,sm,sym]
lemma iSum {ι : Type} (s : Finset ι) (f : ι → RV) (g : RV) :
    P.ip (∑ i ∈ s, f i) g = ∑ i ∈ s, P.ip (f i) g := by
  unfold ip; rw [sum_mul,P.sum]
lemma iSumR {ι : Type} (g : RV) (s : Finset ι) (f : ι → RV) :
    P.ip g (∑ i ∈ s, f i) = ∑ i ∈ s, P.ip g (f i) := by
  unfold ip; rw [mul_sum,P.sum]
@[simp] lemma oneL (f : RV) : P.ip 1 f = P f := by simp [ip]
@[simp] lemma oneR (f : RV) : P.ip f 1 = P f := by simp [ip]
@[simp] lemma zeroL (f : RV) : P.ip 0 f = 0 := by simp [ip]
@[simp] lemma zeroR (f : RV) : P.ip f 0 = 0 := by simp [ip]
lemma nn (f : RV) : 0 ≤ P.ip f f := P.pos fun w => mul_self_nonneg (f w)
lemma young (f g : RV) (a : ℝ) :
    2*a*P.ip f g ≤ a^2*P.ip f f + P.ip g g := by
  have H := P.nn (a • f - g)
  simp only [minus,minusR,sm,smR,P.sym g f] at H
  linarith
lemma cs (f g : RV) : P.ip f g ^ 2 ≤ P.ip f f * P.ip g g := by
  by_cases hf : P.ip f f = 0
  · have hh := P.young f g ((P.ip g g + 1)/(2*P.ip f g))
    have hfg : P.ip f g = 0 := by
      by_contra hn
      rw [hf,mul_zero,zero_add,mul_comm 2,mul_assoc,div_mul_cancel₀ _ (by positivity : (2:ℝ)*P.ip f g ≠ 0)] at hh
      linarith
    simp [hfg,hf]
  have h := P.nn (P.ip f g • f - P.ip f f • g)
  simp only [minus,minusR,sm,smR,P.sym g f] at h
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (P.nn f) (Ne.symm hf))
  linarith only [h]
lemma cs_one {y : RV} (hy : P.ip y y ≤ 1) (f : RV) : P.ip f y ^ 2 ≤ P.ip f f :=
  (P.cs f y).trans (mul_le_of_le_one_right (P.nn _) hy)

lemma orthogonal_sum {ι : Type} (s : Finset ι) (f : ι → RV)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P.ip (f i) (f j) = 0) :
    P.ip (∑ i ∈ s, f i) (∑ i ∈ s, f i) = ∑ i ∈ s, P.ip (f i) (f i) := by
  rw [iSum]
  apply sum_congr rfl
  intro i hi
  rw [iSumR,sum_eq_single_of_mem i hi (fun j hj hn => ho i hi j hj hn.symm)]

/-- Weighted Bessel. The weights can be larger than the squared norms. -/
lemma bessel {ι : Type} (s : Finset ι) (f : ι → RV) (w : ι → ℝ)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P.ip (f i) (f j) = 0)
    (hw : ∀ i ∈ s, P.ip (f i) (f i) ≤ w i) (y : RV) :
    ∑ i ∈ s, P.ip (f i) y ^ 2 / w i ≤ P.ip y y := by
  let d := fun i => P.ip (f i) y / w i
  let z := fun i => d i • f i
  have hz : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P.ip (z i) (z j) = 0 := by
    intro i hi j hj ne; simp [z,sm,smR,ho _ hi _ hj ne]
  have he : P.ip (∑ i ∈ s,z i) y = ∑ i ∈ s, P.ip (f i) y ^ 2 / w i := by
    rw [iSum]
    apply sum_congr rfl; intro i _; unfold z d; rw [sm]; ring
  have le : P.ip (∑ i ∈ s,z i) (∑ i ∈ s,z i) ≤ P.ip (∑ i ∈ s,z i) y := by
    rw [orthogonal_sum _ _ _ hz, iSum]
    apply sum_le_sum
    intro i hi
    simp only [z,sm,smR]
    have hid : d i * (d i * w i) = d i * P.ip (f i) y := by
      unfold d
      by_cases h : w i = 0
      · simp [h]
      · rw [div_mul_cancel₀ _ h]
    linarith only [hid,mul_le_mul_of_nonneg_left (hw i hi) (sq_nonneg (d i))]
  linarith only [he,le,P.young (∑ i ∈ s,z i) y 1]
end Mean
end Gain
