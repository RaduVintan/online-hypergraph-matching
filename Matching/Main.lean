module

public import Matching.Decode

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Gain
namespace Stream
variable (A B : Stream) {m n : ℕ}
lemma restrict_decoded (hm : n ≤ m) (w) :
    (A.decoded m w).filter (· < n) = A.decoded n w := by
  ext i
  constructor
  · intro hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact (A.decoded_causal A (lt_of_lt_of_le h hm) h
      (fun _ _ => rfl) (w:=w) (w':=w) (fun _ _ => rfl)).mp hi
  · intro hi
    have h := mem_range.mp ((A.decoded_feasible n w).1 hi)
    exact mem_filter.mpr ⟨(A.decoded_causal A h (lt_of_lt_of_le h hm)
      (fun _ _ => rfl) (w:=w) (w':=w) (fun _ _ => rfl)).mp hi,h⟩

lemma decoded_past (n) (f : Finset ℕ → ℝ) :
    Past (A.input.slot n) (fun w => f (A.decoded n w)) := by
  intro i hi w a
  unfold decoded output
  apply congrArg f
  apply congrArg (fun S => image A.input.rep S)
  apply filter_congr
  intro j hj
  have h : j+1 ≤ i := (mem_range.mp hj).trans_le hi
  rw [A.uniqueStream.seenT j i h w a]

/-- Nonanticipation for the entire joint law, including the random planner.
    This holds for every test on the matching observed at an earlier horizon. -/
theorem prefix_law (hk : A.k = B.k) (he : ∀ j<n, A.e j = B.e j) (hm : n ≤ m)
    (f : Finset ℕ → ℝ) :
    A.run m (fun w => f ((A.decoded m w).filter (· < n))) =
    B.run n (fun w => f (B.decoded n w)) := by
  have hs (w) : A.decoded n w = B.decoded n w := by
    ext i
    by_cases h : i<n
    · exact A.decoded_causal B h h (fun j hj => he _ (lt_of_le_of_lt hj h)) (fun _ _ => rfl)
    · exact iff_of_false (fun hi => h (mem_range.mp ((A.decoded_feasible n w).1 hi)))
        (fun hi => h (mem_range.mp ((B.decoded_feasible n w).1 hi)))
  simp only [A.restrict_decoded hm]
  refine (A.uniqueStream.play_past (A.input.slots_mono hm) (A.decoded_past n f)).trans ?_
  change A.run n (fun w => f (A.decoded n w)) = _
  simp only [A.run_prefix B hk he,hs]

theorem work_bound (n : ℕ) :
    (∑ i ∈ range (A.input.slot n), trials i * i) ≤ n^5 :=
  (simulation_count _).trans (Nat.pow_le_pow_left (A.input.slots_le n) _)
end Stream

/-- The entire sampled policy with padding and removal of repeated uniform
    edges, for every horizon, versus every feasible comparison matching. -/
theorem sampled_bound (k : ℕ) (hk : 3 ≤ k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e : Edges, ∀ he : ∀ i, (e i).card ≤ k, ∀ n : ℕ,
    let A := uniform hk e he
    (∀ w, Matching e n (A.decoded n w)) ∧
    ∀ M, Matching e n M →
      (1/(k:ℝ)+ε)*M.card ≤ A.run n (fun w => ((A.decoded n w).card:ℝ)) := by
  obtain ⟨ε,hp,h⟩ := Stream.sampled_gain k hk
  refine ⟨ε,hp,fun e he n => ?_⟩
  let A := uniform hk e he
  have eq (M) : A.Opt n M ↔ Matching e n M := by
    refine and_congr Iff.rfl ⟨fun g i hi j hj hn => ?_,fun g i hi j hj hn => ?_⟩
    · exact (pad_disjoint (k:=k) hn).mp (g hi hj hn)
    · exact (pad_disjoint hn).mpr (g hi hj hn)
  refine ⟨fun w => (eq _).mp (A.decoded_feasible n w),fun M hm => ?_⟩
  obtain ⟨O,ho,heq⟩ := A.transfer ((eq M).mpr hm)
  have H := h A.uniqueStream rfl _ O ho (A.simple n)
  rw [heq,← A.run_size n] at H
  exact H

theorem sampled_online {k : ℕ} (hk : 3 ≤ k) (e d : Edges)
    (he : ∀ i, (e i).card ≤ k) (hd : ∀ i, (d i).card ≤ k)
    {n m : ℕ} (h : ∀ j < n,e j = d j) (hm : n ≤ m) (f : Finset ℕ → ℝ) :
    let A := uniform hk e he
    let B := uniform hk d hd
    A.run m (fun w => f ((A.decoded m w).filter (· < n))) =
    B.run n (fun w => f (B.decoded n w)) :=
  (uniform hk e he).prefix_law (uniform hk d hd) rfl
    (fun j hj => congrArg (pad k j) (h j hj)) hm f

end Gain
#print axioms Gain.sampled_bound
#print axioms Gain.sampled_online
#print axioms Gain.Stream.work_bound
