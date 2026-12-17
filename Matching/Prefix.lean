module

public import Matching.Sampled

@[expose] public section


/-! Causality. Stored probabilities may be initialized arbitrarily.
    The planner overwrites a rate before it can be used. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Gain.Stream
variable (A B : Stream) {n m i : ℕ}

lemma same_samples (hk : A.k = B.k) (he : ∀ j ≤ i, A.e j = B.e j)
    (hr : ∀ j < i, A.raw j = B.raw j) (t : ℕ) (f : Test) :
    A.samples i t f = B.samples i t f := by
  have h1 : A.F i = B.F i := by rw [F,F,A.same_N B he]
  have h2 : A.R i = B.R i := by rw [R,R,A.same_N B he,h1]
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [samples,samples,A.same_law B hk hr,h1,h2,ih]

lemma same_plan (hk : A.k = B.k) (he : ∀ j < n,A.e j = B.e j)
    (f g : Value) (h : ∀ s t, (∀ j < n,s j = t j) → f (A.schedule s) = g (B.schedule t)) :
    A.plan n f = B.plan n g := by
  induction n generalizing f g with
  | zero => exact h A.raw B.raw (by simp)
  | succ n ih =>
    rw [forward,forward]
    apply ih (fun j hj => he _ (by omega))
    intro s t hr
    unfold step
    rw [(A.schedule s).same_samples (B.schedule t) (i:=n) hk (fun j hj => he _ (by omega)) hr]
    apply samples_congr
    intro c u _ _
    apply h (Function.update s n (rate A.k c u)) (Function.update t n (rate B.k c u))
    intro j hj
    by_cases e : j = n
    · subst j; rw [Function.update_self,Function.update_self,hk]
    · simp [Function.update_of_ne e,hr j (by omega)]

/-- Expectation of a function of the actual proposal bits after planning. -/
def play (n : ℕ) (f : RV) := A.plan n (fun B => B.law n f)

lemma same_play (hk : A.k = B.k) (he : ∀ j < n,A.e j = B.e j) :
    A.play n = B.play n := by
  funext f
  exact A.same_plan B hk he _ _ (fun s t h =>
    congrArg (fun P : Mean => P f) ((A.schedule s).same_law (B.schedule t) hk h))

lemma play_past (hm : n ≤ m) {f : RV} (hf : Past n f) : A.play m f = A.play n f := by
  have hstep : A.plan m (fun B => B.law n f) = A.plan n (fun B => B.law n f) := by
    induction m,hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [forward,←ih]
      apply plan_congr
      intro s
      simp only [step,next,old_law _ hm,samples_const]
  exact (A.plan_congr m (fun s => (A.schedule s).past hm hf)).trans hstep

lemma play_value (n) : A.play n (fun w => ((A.output n w).card:ℝ)) = A.value n := by
  apply plan_congr
  intro s
  have ho : A.output n = (A.schedule s).output n := by
    funext w
    unfold output
    exact filter_congr fun i _ => by rw [A.same_take (A.schedule s) (i:=i)
      (fun _ _ => rfl) (w:=w) (w':=w) (fun _ _ => rfl)]
  rw [ho]
end Gain.Stream
#print axioms Gain.Stream.same_play
#print axioms Gain.Stream.play_past
