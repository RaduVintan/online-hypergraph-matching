module

public import Matching.Main

@[expose] public section


/-! A common model for the algorithm and the upper bound.
    Input and output labels are natural numbers. A law is specified by the
    expectation of every real-valued test of the finite output set. -/
open Finset
open scoped Classical
noncomputable section
namespace Online
open Gain
abbrev Input (k : ℕ) := {e : Edges // ∀ i, (e i).card ≤ k}
abbrev Test := Finset ℕ → ℝ
variable {k n : ℕ}

/-- Positivity on feasible outputs forces support on the finite collection
    of matchings of the prefix. Causality is equality in joint distribution. -/
structure Policy (k : ℕ) where
  ev : Input k → ℕ → Test → ℝ
  const : ∀ e n c, ev e n (fun _ => c) = c
  add : ∀ e n f g, ev e n (fun S => f S + g S) = ev e n f + ev e n g
  mul : ∀ e n (a : ℝ) f, ev e n (fun S => a*f S) = a * ev e n f
  mono : ∀ e n {f g}, (∀ S, Matching e.val n S → f S ≤ g S) → ev e n f ≤ ev e n g
  causal : ∀ e d n m, (∀ j < n, e.val j = d.val j) → n ≤ m → ∀ f,
    ev e m (fun S => f (S.filter (· < n))) = ev d n f

lemma Policy.congr (P : Policy k) (e : Input k) (n) {f g : Test}
    (h : ∀ S, Matching e.val n S → f S = g S) : P.ev e n f = P.ev e n g :=
  le_antisymm (P.mono e n fun s hs => (h s hs).le) (P.mono e n fun s hs => (h s hs).ge)
lemma Policy.sum (P : Policy k) (e : Input k) (n) {X : Type} (I : Finset X) (f : X → Test) :
    P.ev e n (fun S => ∑ i ∈ I, f i S) = ∑ i ∈ I, P.ev e n (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [P.const]
  | insert i s hi ih => simp only [sum_insert hi,P.add,ih]

def stream (hk : 3 ≤ k) (e : Input k) := uniform hk e.val e.property
def algorithm (hk : 3 ≤ k) : Policy k where
  ev e n f := (stream hk e).run n (fun w => f ((stream hk e).decoded n w))
  const e n c := by simp only [Stream.run,Stream.play,Mean.const,Stream.plan_const]
  add e n f g := by simp only [Stream.run,Stream.play,Mean.plus_ev,Stream.plan_add]
  mul e n a f := by simp only [Stream.run,Stream.play,Mean.mul_ev _ a,Stream.plan_mul _ _ a]
  mono := by
    intro e n f g h
    obtain ⟨_,_,H⟩ := sampled_bound k hk
    apply Stream.plan_mono
    intro s
    apply Mean.mono
    intro w
    exact h _ ((H _ e.property n).1 w)
  causal e d _ _ he hm f := sampled_online hk _ _ e.property d.property he hm f

def size (S : Finset ℕ) : ℝ := S.card
def Simple (e : Input k) (n : ℕ) :=
  (∀ i < n, (e.val i).card = k) ∧ Set.InjOn e.val ↑(range n)

/-- A class of inputs containing every simple k-uniform sequence. -/
structure Model (k : ℕ) where
  allowed : Input k → ℕ → Prop
  contains : ∀ e n, Simple e n → allowed e n

def uniformModel (k : ℕ) : Model k := ⟨Simple,fun _ _ h => h⟩
def rankModel (k : ℕ) : Model k := ⟨fun _ _ => True,fun _ _ _ => trivial⟩
def Competitive (M : Model k) (P : Policy k) (r : ℝ) :=
  ∀ e n, M.allowed e n → ∀ O, Matching e.val n O → r * O.card ≤ P.ev e n size
def ratios (M : Model k) : Set ℝ := {r | ∃ P, Competitive M P r}
def rho (M : Model k) : ℝ := sSup (ratios M)

theorem positive_gain (hk : 3 ≤ k) (M : Model k) :
    ∃ ε : ℝ, 0 < ε ∧ Competitive M (algorithm hk) (1/(k:ℝ)+ε) := by
  obtain ⟨ε,hp,h⟩ := sampled_bound k hk
  exact ⟨ε,hp,fun e n _ => (h _ e.property n).2⟩

lemma ratios_bdd (M : Model k) : BddAbove (ratios M) := by
  refine ⟨1,?_⟩
  rintro r ⟨P,h⟩
  let e : Input k := ⟨fun _ => range k,fun _ => (card_range _).le⟩
  have he : Simple e 1 := by
    refine ⟨fun _ _ => card_range _,?_⟩
    intro i hi j hj _
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  have ho : Matching e.val 1 {0} := by
    refine ⟨by simp,?_⟩
    intro i hi j hj hn
    simp only [mem_coe,mem_singleton] at hi hj
    exact (hn (hi.trans hj.symm)).elim
  have h1 := h e 1 (M.contains e 1 he) _ ho
  have h2 : P.ev e 1 size ≤ P.ev e 1 (fun _ => 1) := by
    apply P.mono
    intro S hs
    unfold size
    exact_mod_cast ((card_le_card hs.1).trans_eq (card_range 1) : S.card ≤ 1)
  simpa [P.const] using h1.trans h2

theorem above_greedy (hk : 3 ≤ k) (M : Model k) : 1/(k:ℝ) < rho M := by
  obtain ⟨ε,hε,h⟩ := positive_gain hk M
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hε)
    (le_csSup (ratios_bdd M) (show 1/(k:ℝ)+ε ∈ ratios M from ⟨_,h⟩))
end Online
#print axioms Online.above_greedy
