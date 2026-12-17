module

public import Matching.Mean

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Gain

def Past (n : ℕ) (f : RV) := ∀ i ≥ n, ∀ w a, f (Function.update w i a) = f w
lemma Past.later {n m f} (h : Past n f) (he : n ≤ m) : Past m f :=
  fun i hi => h i (he.trans hi)
lemma Past.plus {n f g} (h : Past n f) (h' : Past n g) : Past n (f+g) := by
  intro i hi w b; simp [h i hi,h' i hi]
lemma Past.minus {n f g} (h : Past n f) (h' : Past n g) : Past n (f-g) := by
  intro i hi w b; simp [h i hi,h' i hi]
lemma Past.times {n f g} (h : Past n f) (h' : Past n g) : Past n (f*g) := by
  intro i hi w b; simp [h i hi,h' i hi]
lemma Past.sm {n f} (h : Past n f) (c : ℝ) : Past n (c • f) := by
  intro i hi w b; simp [h i hi]
lemma Past.sum {n : ℕ} {V : Type} {S : Finset V} {f : V → RV} (h : ∀ i ∈ S, Past n (f i)) :
    Past n (∑ i ∈ S, f i) := by
  intro j hj w b
  rw [Finset.sum_apply,Finset.sum_apply]
  exact sum_congr rfl fun i hi => h i hi j hj w b

def bit (i : ℕ) : RV := fun w => if w i then 1 else 0
lemma bit_past (i : ℕ) : Past (i+1) (bit i) := by
  intro j hj w b; simp [bit, show i ≠ j by omega]

namespace Mean
def start : Mean where
  ev f := f (fun _ => false)
  add _ _ := rfl
  scale _ _ := rfl
  mono h := h _
  one := rfl

def push (P : Mean) (i : ℕ) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) : Mean where
  ev f := (1-b)*P (fun w => f (Function.update w i false)) +
           b*P (fun w => f (Function.update w i true))
  add f g := by
    have he (d : Bool) : P (fun w => (f+g) (Function.update w i d)) =
        P (fun w => f (Function.update w i d)) + P (fun w => g (Function.update w i d)) :=
      P.add _ _
    rw [he,he]; ring
  scale c f := by
    have he (d : Bool) : P (fun w => (c • f) (Function.update w i d)) =
        c * P (fun w => f (Function.update w i d)) := P.scale _ _
    rw [he,he]; ring
  mono := by
    intro f g h
    exact add_le_add (mul_le_mul_of_nonneg_left (P.mono (fun _ => h _)) (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left (P.mono (fun _ => h _)) hb)
  one := by simp

lemma push_old (P : Mean) {i b f} (hb : 0 ≤ b) (hu : b ≤ 1) (h : Past i f) :
    P.push i hb hu f = P f := by
  simp [push,h i le_rfl]; ring

lemma push_bit (P : Mean) {i b f} (hb : 0 ≤ b) (hu : b ≤ 1) (h : Past i f) :
    P.push i hb hu (bit i * f) = b*P f := by
  simp [push,bit,h i le_rfl]
end Mean

structure Stream where
  k : ℕ
  rank3 : 3 ≤ k
  e : ℕ → Finset ℕ
  rank : ∀ i, (e i).card = k
  raw : ℕ → ℝ

namespace Stream
variable (A : Stream)
lemma kp : (0:ℝ) < A.k := by exact_mod_cast (show 0 < A.k by have := A.rank3; omega)
lemma k3 : (3:ℝ) ≤ A.k := by exact_mod_cast A.rank3

def vacant (N : RV) : RV := fun w => if N w = 0 then 1 else 0
def I : ℕ → ℕ → RV
  | 0, _ => 0
  | i+1, v => I i v + if v ∈ A.e i then
        bit i * vacant (∑ u ∈ A.e i, I i u) else 0

def N (i : ℕ) := ∑ v ∈ A.e i, A.I i v
def F (i : ℕ) := vacant (A.N i)
def R (i : ℕ) := A.N i - 1 + A.F i
def take (i : ℕ) := bit i * A.F i
@[simp] lemma init (v) : A.I 0 v = 0 := rfl
lemma update (i v) : A.I (i+1) v = A.I i v + if v ∈ A.e i then A.take i else 0 := by
  rw [I]; rfl
lemma seen (n v) : Past n (A.I n v) := by
  induction n generalizing v with
  | zero => exact fun _ _ _ _ => rfl
  | succ i ih =>
    rw [update]
    apply ((ih v).later (Nat.le_succ _)).plus
    split
    · apply (bit_past i).times
      have hn : Past i (A.N i) := Past.sum (fun u _ => ih u)
      intro j hj w b
      unfold F vacant; rw [hn j (by omega)]
    · exact fun _ _ _ _ => rfl

lemma seenF (i) : Past i (A.F i) := by
  have hn : Past i (A.N i) := Past.sum (fun u _ => A.seen i u)
  intro j hj w b; unfold F vacant; rw [hn j hj]
lemma seenT (i) : Past (i+1) (A.take i) :=
  (bit_past i).times ((A.seenF i).later (Nat.le_succ _))

lemma boolF (i w) : A.F i w = 0 ∨ A.F i w = 1 := by unfold F vacant; split <;> simp
lemma boolT (i w) : A.take i w = 0 ∨ A.take i w = 1 := by
  by_cases h : w i
  · simpa [take,bit,h] using A.boolF i w
  · simp [take,bit,h]
lemma posT (i w) : 0 ≤ A.take i w := by rcases A.boolT i w with h|h <;> simp [h]
lemma upT (i w) : A.take i w ≤ 1 := by rcases A.boolT i w with h|h <;> simp [h]
lemma monoI {n m : ℕ} (h : n ≤ m) (v w) : A.I n v w ≤ A.I m v w := by
  induction m,h using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    rw [update,Pi.add_apply]
    split
    · exact le_add_of_le_of_nonneg ih (A.posT i w)
    · simpa
lemma posI (n v w) : 0 ≤ A.I n v w := A.monoI (Nat.zero_le n) v w
lemma empty (i w) (h : A.N i w = 0) {v} (hv : v ∈ A.e i) : A.I i v w = 0 := by
  unfold N at h; rw [Finset.sum_apply] at h
  exact le_antisymm ((single_le_sum (fun u _ => A.posI i u w) hv).trans h.le) (A.posI i v w)
lemma boolI (n v w) : A.I n v w = 0 ∨ A.I n v w = 1 := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [update]
    split
    next hv =>
      by_cases hn : A.N i w = 0
      · simpa [A.empty i w hn hv] using A.boolT i w
      · simpa [take,F,vacant,hn] using ih
    · simpa using ih
lemma upI (n v w) : A.I n v w ≤ 1 := by rcases A.boolI n v w with h|h <;> simp [h]
lemma idemI (n v) : A.I n v * A.I n v = A.I n v := by
  ext w; rcases A.boolI n v w with h|h <;> simp [h]
lemma count (i w) : A.N i w = 0 ∨ 1 ≤ A.N i w := by
  by_cases h : ∀ v ∈ A.e i, A.I i v w = 0
  · left; unfold N; rw [Finset.sum_apply]; exact sum_eq_zero h
  push Not at h
  obtain ⟨v,hv,hn⟩ := h
  right; unfold N; rw [Finset.sum_apply]
  exact ((A.boolI i v w).resolve_left hn).ge.trans (single_le_sum (fun u _ => A.posI i u w) hv)
lemma upN (i w) : A.N i w ≤ A.k := by
  unfold N; rw [Finset.sum_apply]
  simpa [A.rank] using sum_le_sum (s:=A.e i) (fun u _ => A.upI i u w)
lemma posR (i w) : 0 ≤ A.R i w := by
  rcases A.count i w with h|h
  · simp [R,F,vacant,h]
  · simp [R,F,vacant,show A.N i w ≠ 0 by linarith]; linarith
lemma upR (i w) : A.R i w ≤ A.k-1 := by
  rcases A.count i w with h|h
  · simp [R,F,vacant,h]; have := A.rank3; omega
  · simp [R,F,vacant,show A.N i w ≠ 0 by linarith]; linarith [A.upN i w]


def b (i : ℕ) := max 0 (min (A.raw i) ((1+1/32)/A.k))
lemma bp (i) : 0 ≤ A.b i := le_max_left _ _
lemma bu (i) : (A.k:ℝ)*A.b i ≤ 1+1/32 := by
  rw [mul_comm,←le_div_iff₀ A.kp]
  apply max_le _ (min_le_right _ _)
  have := A.kp; positivity
lemma half (i) : A.b i ≤ 1/2 := by
  nlinarith [A.bu i,mul_le_mul_of_nonneg_right A.k3 (A.bp i)]
def law : ℕ → Mean
  | 0 => Mean.start
  | i+1 => (law i).push i (A.bp i) ((A.half i).trans (by norm_num))
def Q (i : ℕ) : ℝ := A.law i (A.F i)
def x (i : ℕ) := A.b i * A.Q i
def X (n : ℕ) := ∑ i ∈ range n, A.x i
lemma qp (i) : 0 ≤ A.Q i :=
  (A.law i).pos fun w => by rcases A.boolF i w with h|h <;> simp [h]
lemma xp (i) : 0 ≤ A.x i := mul_nonneg (A.bp _) (A.qp _)

variable {i j n : ℕ}
lemma past {f : RV} (h : i ≤ n) (hf : Past i f) : A.law n f = A.law i f := by
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    rw [law,Mean.push_old _ _ _ (hf.later h),ih]
lemma coin {f : RV} (h : i < n) (hf : Past i f) :
    A.law n (bit i * f) = A.b i * A.law n f := by
  rw [A.past h ((bit_past i).times (hf.later (Nat.le_succ i))), A.past h.le hf,
    law,Mean.push_bit _ _ _ hf]
lemma paid (h : i < n) : A.law n (A.take i) = A.x i := by
  rw [take,A.coin h (A.seenF i),A.past h.le (A.seenF i)]; rfl
lemma pastR (i) : Past i (A.R i) :=
  ((Past.sum (fun v _ => A.seen i v)).minus (show Past i 1 from fun _ _ _ _ => rfl)).plus (A.seenF i)
lemma qeq (h : i ≤ n) : A.law n (A.F i) = A.Q i := A.past h (A.seenF i)

def γ (i : ℕ) : ℝ := 1+1/32 - A.k*A.b i
lemma gp (i) : 0 ≤ A.γ i := sub_nonneg.mpr (A.bu i)
lemma gu (i) : A.γ i ≤ 1+1/32 := sub_le_self _ (mul_nonneg A.kp.le (A.bp i))

def err (i : ℕ) := if 0 < A.b i then max 0 (A.law i (A.R i)-A.γ i*A.Q i) else 0
lemma ep (i) : 0 ≤ A.err i := by unfold err; split; exact le_max_left _ _; exact le_rfl
def Λ (n : ℕ) := ∑ i ∈ range n, A.err i
lemma Λp (n) : 0 ≤ A.Λ n := sum_nonneg fun _ _ => A.ep _
lemma target (h : i ≤ n) (hb : 0 < A.b i) :
    A.law n (A.R i) ≤ A.γ i * A.Q i + A.err i := by
  rw [A.past h (A.pastR _),err,ite_eq_left hb]; linarith [le_max_right 0 (A.law i (A.R i)-A.γ i*A.Q i)]

lemma update_sum (i : ℕ) : ∑ v ∈ A.e i, A.I (i+1) v = A.N i + (A.k:ℝ) • A.take i := by
  have he := sum_congr (s₁ := A.e i) (f := A.I (i+1)) (g:=fun v => A.I i v + A.take i)
    rfl (fun v hv => by rw [update,ite_eq_left hv])
  rw [he,sum_add_distrib,sum_const,A.rank,Nat.cast_smul_eq_nsmul]; rfl

lemma objective (n) : A.law n (∑ i ∈ range n, A.take i) = A.X n := by
  rw [Mean.sum]
  exact sum_congr rfl fun _ hi => A.paid (mem_range.mp hi)
end Stream
end Gain
