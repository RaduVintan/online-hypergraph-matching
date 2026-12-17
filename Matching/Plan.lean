module

public import Matching.Error

@[expose] public section


/-! Planning is independent of the played coins. The continuation can evaluate
    the played matching under the completed schedule. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Gain.Stream

variable (A : Stream) {n i : ℕ}
abbrev Value := Stream → ℝ
/-- Keep the cubic expression opaque to kernel reduction of the recursive
    sampling operator. The equality below fixes its value exactly. -/
lemma copies_exists (n : ℕ) : ∃ m, m = copies n := ⟨_,rfl⟩
def trials (n : ℕ) := Classical.choose (copies_exists n)
lemma trials_eq (n) : trials n = copies n := Classical.choose_spec (copies_exists n)

def step (i : ℕ) (f : Value) : Value := fun A =>
    A.samples i (trials i) (fun c u => f (A.next i c u))
def plan (n : ℕ) : Value → ℝ :=
  Nat.rec (motive:=fun _ => Value → ℝ) (fun f => f A) (fun i prev f => prev (step i f)) n
lemma forward (n) (f) : A.plan (n+1) f = A.plan n (step n f) := rfl
lemma plan_const (n) (a : ℝ) : A.plan n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [forward];unfold step;simp only [samples_const];exact ih
lemma plan_add (n) (f g : Value) :
    A.plan n (fun B => f B + g B) = A.plan n f + A.plan n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [forward];unfold step;simp only [samples_add];rw [ih]
lemma plan_mul (n) (a : ℝ) (f : Value) :
    A.plan n (fun B => a*f B) = a*A.plan n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [forward];unfold step;simp only [samples_mul _ _ _ a];rw [ih]
lemma plan_sub (n) (f g : Value) :
    A.plan n (fun B => f B - g B) = A.plan n f - A.plan n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [forward];unfold step;simp only [samples_sub];rw [ih]
lemma plan_sum (n) (S : Finset ℕ) (f : Stream → ℕ → ℝ) :
    A.plan n (fun B => ∑ i ∈ S, f B i) = ∑ i ∈ S, A.plan n (fun B => f B i) := by
  induction S using Finset.induction_on with
  | empty => simp [plan_const]
  | insert i S hi ih => simp only [sum_insert hi,plan_add,ih]

lemma plan_mono (n) {f g : Value} (h : ∀ s, f (A.schedule s) ≤ g (A.schedule s)) :
    A.plan n f ≤ A.plan n g := by
  induction n generalizing f g with
  | zero => exact h A.raw
  | succ n ih =>
    rw [forward,forward]
    apply ih
    intro s
    exact (A.schedule s).samples_mono _ _ fun c u _ _ => h (Function.update s n (rate A.k c u))

lemma plan_congr (n) {f g : Value} (h : ∀ s, f (A.schedule s) = g (A.schedule s)) :
    A.plan n f = A.plan n g := le_antisymm (A.plan_mono n fun s => (h s).le)
      (A.plan_mono n fun s => (h s).ge)

lemma early (hi : i < n) (f : Value)
    (h : ∀ (B : Stream) j, i < j → ∀ p, f (B.put j p) = f B) :
    A.plan n f = A.plan (i+1) f := by
  induction n,hi using Nat.le_induction with
  | base => rfl
  | succ n hi ih =>
    rw [forward,← ih]
    apply plan_congr
    intro s
    simp only [step,next,h _ n hi,samples_const]

lemma plan_slack (hi : i < n) : 0 ≤ A.plan n (fun B => B.slack i) := by
  rw [A.early hi _ (fun B _ h => B.old_slack h),forward]
  exact le_trans (A.plan_const i 0).ge (A.plan_mono i (fun s => (A.schedule s).slack_average i _))

lemma plan_error (hi : i < n) :
    A.plan n (fun B => B.err i) ≤ (A.k+3:ℝ)*budget i := by
  rw [A.early hi _ (fun B _ h => B.old_err h),forward,budget,←mul_div_assoc,mul_one,←trials_eq]
  exact (A.plan_mono i (g:=fun _ => (A.k+3:ℝ)/√(trials i:ℝ))
    (fun s => (A.schedule s).error_average i (by rw [trials_eq];exact copies_pos _))).trans_eq (A.plan_const _ _)

lemma expected_error (n) : A.plan n (fun B => B.Λ n) ≤ 6*A.k := by
  unfold Λ
  rw [A.plan_sum n _ err]
  have h := sum_le_sum (s:=range n) fun j hj => A.plan_error (mem_range.mp hj)
  rw [← mul_sum] at h
  linarith only [h,A.k3,mul_le_mul_of_nonneg_left (budget_sum n) (by positivity : 0 ≤ (A.k+3:ℝ))]

lemma expected_deficit {O} (ho : A.Opt n O) :
    A.plan n (fun B => B.deficit n O) ≤ 129*(A.k*A.plan n (fun B => B.X n)-O.card) := by
  have h : A.plan n (fun B => B.deficit n O + 128*(∑ i ∈ O,B.slack i)) ≤
      A.plan n (fun B => 129*(A.k*B.X n-O.card)) :=
    A.plan_mono n fun s => (A.schedule s).def_ub ho
  rw [plan_add,plan_mul,A.plan_sum n O slack,plan_mul,plan_sub,plan_mul,plan_const] at h
  have hp := sum_nonneg (s:=O) fun i hi => A.plan_slack (mem_range.mp (ho.1 hi))
  linarith only [hp,h]
end Gain.Stream
