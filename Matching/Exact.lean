module

public import Matching.Policy

@[expose] public section


/-! Recover the exact policy from the same fixed-schedule theorem. -/
open Finset
open scoped Classical
noncomputable section
namespace Gain.Stream
variable (A B : Stream) {n i : ℕ}
def proposal (P : Mean) (i : ℕ) : ℝ :=
  if P (A.F i) = 0 then 0 else
    max 0 ((1+1/64 - P (A.R i)/P (A.F i))/A.k)
lemma proposal_ok (P : Mean) (i) :
    0 ≤ A.proposal P i ∧ (A.k:ℝ)*A.proposal P i ≤ 1+1/64 := by
  have hr := P.pos (A.posR i)
  have hf := P.pos (f:=A.F i) (fun w => by rcases A.boolF i w with h|h <;> simp [h])
  unfold proposal
  split
  · norm_num
  · refine ⟨le_max_left _ _,?_⟩
    rw [mul_max_of_nonneg _ _ A.kp.le,mul_zero,mul_div_cancel₀ _ A.kp.ne']
    exact max_le (by norm_num) (sub_le_self _ (div_nonneg hr hf))
lemma proposal_half (P : Mean) (i) : A.proposal P i ≤ 1/2 := by
  obtain ⟨hp,hu⟩ := A.proposal_ok P i
  nlinarith [mul_le_mul_of_nonneg_right A.k3 hp]

def exactLaw : ℕ → Mean
  | 0 => Mean.start
  | i+1 => (exactLaw i).push i (A.proposal_ok (exactLaw i) i).1 ((A.proposal_half (exactLaw i) i).trans (by norm_num))

def idealStream := A.schedule (fun i => A.proposal (A.exactLaw i) i)
lemma ideal_rate (i) : A.idealStream.b i = A.proposal (A.exactLaw i) i := by
  have hu : A.proposal (A.exactLaw i) i ≤ (1+1/32)/A.k := by
    rw [le_div_iff₀ A.kp,mul_comm];linarith only [(A.proposal_ok (A.exactLaw i) i).2]
  unfold b
  exact (congrArg (max 0) (min_eq_left hu)).trans (max_eq_right (A.proposal_ok _ _).1)

lemma exact_realized (n) : A.idealStream.law n = A.exactLaw n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply mean_ext
    intro f
    rw [law,exactLaw]
    dsimp only [Mean.push]
    rw [ih,A.ideal_rate]

lemma same_proposal (hk : A.k = B.k) (he : ∀ j ≤ i, A.e j = B.e j) (P : Mean) :
    A.proposal P i = B.proposal P i := by
  unfold proposal R F; rw [A.same_N B he,hk]
lemma same_exact (hk : A.k = B.k) (he : ∀ j < n, A.e j = B.e j) :
    A.exactLaw n = B.exactLaw n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he' : ∀ j ≤ n, A.e j = B.e j := fun j h => he _ (by omega)
    have h := ih (fun j hj => he' _ hj.le)
    apply mean_ext
    intro f
    rw [exactLaw,exactLaw]
    dsimp only [Mean.push]
    rw [h,A.same_proposal B hk he']

lemma obeys (i) : A.idealStream.b i = A.idealStream.proposal (A.idealStream.law i) i := by
  rw [ideal_rate,exact_realized]
  exact A.same_proposal A.idealStream rfl (fun _ _ => rfl) _

lemma zero_cost (he : A.b i = A.proposal (A.law i) i) : 0 ≤ A.slack i ∧ A.err i = 0 := by
  have hr := A.rp i
  unfold proposal at he
  change A.b i = if A.Q i = 0 then 0 else max 0 ((1+1/64 - A.law i (A.R i)/A.Q i)/A.k) at he
  unfold slack err γ x
  split_ifs at he with hz
  · rw [he,hz,ite_eq_right (lt_irrefl _)]
    exact ⟨by linarith,rfl⟩
  have hp := lt_of_le_of_ne (A.qp i) (Ne.symm hz)
  have hu : A.law i (A.R i) / A.Q i * A.Q i = A.law i (A.R i) := div_mul_cancel₀ _ hz
  have hl := (div_le_iff₀ A.kp).mp (show (1+1/64 - A.law i (A.R i)/A.Q i)/A.k ≤ A.b i
    by rw [he]; exact le_max_right _ _)
  constructor
  · linarith only [hu,mul_le_mul_of_nonneg_right hl hp.le]
  split
  next hb =>
    have H := lt_of_lt_of_eq hb he
    rw [lt_max_iff] at H
    rw [max_eq_right (H.resolve_left (lt_irrefl _)).le] at he
    apply max_eq_left
    linarith only [hp,hu,congrArg (fun y => y*A.Q i) ((eq_div_iff A.kp.ne').mp he)]
  next => rfl

theorem exact_gain (k : ℕ) (hk : 3 ≤ k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Stream, A.k = k → ∀ n O, A.Opt n O →
      (1/(k:ℝ)+ε)*O.card ≤ A.exactLaw n (fun w => ((A.output n w).card:ℝ)) := by
  obtain ⟨L,hp,h⟩ := surplus k hk
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨1/(129*L*k),by positivity,fun A he n O ho => ?_⟩
  let B := A.idealStream
  have hb : B.Opt n O := ho
  have h0 := h B he n O hb
  have h1 := B.def_ub hb
  have h2 (i) := B.zero_cost (A.obeys i)
  have h3 := sum_nonneg (s:=O) fun i _ => (h2 i).1
  have h4 : B.Λ n = 0 := sum_eq_zero (fun i _ => (h2 i).2)
  rw [h4,add_zero] at h0
  rw [show B.k = k from he] at h1
  have h5 : (fun w => ((A.output n w).card:ℝ)) = ∑ i ∈ range n,B.take i := by
    funext w
    rw [A.output_size,Finset.sum_apply,Finset.sum_apply]
    exact sum_congr rfl (fun i _ => A.same_take B (fun _ _ => rfl) (fun _ _ => rfl))
  rw [h5,←exact_realized]
  change _ ≤ B.law n _
  rw [objective]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 129*L*k)
  rw [←mul_assoc,show 129*L*k*(1/(k:ℝ)+1/(129*L*k)) = 129*L+1 by field_simp]
  linarith only [h0,mul_le_mul_of_nonneg_left h1 hp.le,mul_nonneg hp.le h3]

end Gain.Stream
#print axioms Gain.Stream.exact_gain

namespace Gain.Stream
variable (A B : Stream) {n m : ℕ}
lemma exact_causal (hk : A.k = B.k) (he : ∀ j < n,A.e j = B.e j) (hm : n ≤ m)
    (f : Finset ℕ → ℝ) :
    A.exactLaw m (fun w => f ((A.output m w).filter (· < n))) =
    B.exactLaw n (fun w => f (B.output n w)) := by
  have ho (w) : (A.output m w).filter (· < n) = B.output n w := by
    ext i
    simp only [output,mem_filter,mem_range]
    constructor
    · rintro ⟨⟨_,hi⟩,hn⟩
      refine ⟨hn,?_⟩
      exact (A.same_take B (i:=i) (fun j hj => he _ (lt_of_le_of_lt hj hn)) (w:=w)
        (w':=w) (fun _ _ => rfl)).symm.trans hi
    · rintro ⟨hn,hi⟩
      exact ⟨⟨hn.trans_le hm,(A.same_take B (i:=i) (fun j hj => he _ (lt_of_le_of_lt hj hn))
        (w:=w) (w':=w) (fun _ _ => rfl)).trans hi⟩,hn⟩
  have hf : Past n (fun w => f (B.output n w)) := by
    intro i hi w a
    apply congrArg f
    apply filter_congr
    intro j hj
    have h : j+1 ≤ i := (mem_range.mp hj).trans_le hi
    rw [B.seenT j i h w a]
  simp only [ho]
  rw [← A.exact_realized,A.idealStream.past hm hf,A.exact_realized,A.same_exact B hk he]
end Gain.Stream

namespace Online
open Gain
variable {k : ℕ}
lemma match_equiv (hk : 3 ≤ k) (e : Input k) (n M) :
    (stream hk e).Opt n M ↔ Matching e.val n M := by
  refine and_congr Iff.rfl ⟨fun g i hi j hj hn => ?_,fun g i hi j hj hn => ?_⟩
  · exact (pad_disjoint (k:=k) hn).mp (g hi hj hn)
  · exact (pad_disjoint hn).mpr (g hi hj hn)

def exactAlgorithm (hk : 3 ≤ k) : Policy k where
  ev e n f := (stream hk e).exactLaw n (fun w => f ((stream hk e).output n w))
  const e n c := Mean.const _ _
  add e n f g := Mean.add _ _ _
  mul e n a f := Mean.scale _ _ _
  mono := by
    intro e n f g h
    exact Mean.mono _ (fun w => h _ ((match_equiv hk e n _).mp ((stream hk e).feasible _ w)))
  causal e d _ _ he hm f := (stream hk e).exact_causal (stream hk d) rfl
    (fun j hj => congrArg (pad k j) (he j hj)) hm f

theorem exact_positive_gain (hk : 3 ≤ k) (M : Model k) :
    ∃ ε : ℝ, 0 < ε ∧ Competitive M (exactAlgorithm hk) (1/(k:ℝ)+ε) := by
  obtain ⟨ε,hp,h⟩ := Stream.exact_gain k hk
  exact ⟨ε,hp,fun e n _ O ho => h (stream hk e) rfl n O ((match_equiv hk e _ _).mpr ho)⟩
end Online
#print axioms Online.exact_positive_gain
