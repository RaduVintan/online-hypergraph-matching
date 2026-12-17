module

public import Matching.Silence

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Gain
lemma Mean.gram {V : Type} (P : Mean) (U : Finset V) (g : V → RV) (D : ℝ) (hp : 0 ≤ D)
    (hn : ∀ i ∈ U, ∀ j ∈ U, 0 ≤ P.ip (g i) (g j))
    (hr : ∀ i ∈ U, ∑ j ∈ U, P.ip (g i) (g j) ≤ D)
    (Y : RV) : ∑ v ∈ U, P.ip Y (g v)^2 ≤ D*P.ip Y Y := by
  let a := fun v => P.ip Y (g v)
  let H := ∑ v ∈ U, a v • g v
  let t := ∑ v ∈ U, a v ^2
  have he : P.ip Y H = t := by
    unfold H t; rw [Mean.iSumR]
    exact sum_congr rfl (fun v _ => by rw [Mean.smR]; exact (sq _).symm)
  have hleft : (∑ i ∈ U, ∑ j ∈ U, a i ^2*P.ip (g i) (g j)) ≤ D*t := by
    unfold t; rw [mul_sum]; apply sum_le_sum
    intro i hi; rw [← mul_sum,mul_comm D]
    exact mul_le_mul_of_nonneg_left (hr i hi) (sq_nonneg _)
  have hright : (∑ i ∈ U, ∑ j ∈ U, a j ^2*P.ip (g i) (g j)) ≤ D*t := by
    rw [sum_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg (a i ^2 * ·) (P.sym (g j) (g i)))) hleft
  have hH : 2*P.ip H H ≤ D*t+D*t := by
    apply le_trans _ (add_le_add hleft hright)
    unfold H
    rw [Mean.iSum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [Mean.iSumR,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j hj; rw [Mean.sm,Mean.smR]
    linarith only [mul_nonneg (sq_nonneg (a i-a j)) (hn i hi j hj)]
  have hc := P.cs Y H
  rw [he] at hc
  change t ≤ _
  by_contra! h
  have ht := lt_of_le_of_lt (mul_nonneg hp (P.nn Y)) h
  linarith only [hc,mul_lt_mul_of_pos_right h ht, mul_le_mul_of_nonneg_left hH (P.nn Y)]

namespace Stream
variable (A : Stream) (n : ℕ) (O : Finset ℕ)
def localSet (v : ℕ) := (range n).filter fun i => ∃ f ∈ O, v ∈ A.e f ∧ ¬Disjoint (A.e f) (A.e i)
def Best (J : ℕ → Finset ℕ) := ∀ v, J v ⊆ A.localSet n O v ∧ ∀ K ⊆ A.localSet n O v,
    (A.law n).ip (A.I n v) (A.signal K) ≤ (A.law n).ip (A.I n v) (A.signal (J v))
lemma best : ∃ J, A.Best n O J := by
  have h (v) := exists_max_image (A.localSet n O v).powerset
    (fun K => (A.law n).ip (A.I n v) (A.signal K)) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  choose J hJ hmax using h
  exact ⟨J,fun v => ⟨mem_powerset.mp (hJ v), fun K h => hmax v K (mem_powerset.mpr h)⟩⟩

variable {n O} {J : ℕ → Finset ℕ}
lemma times (hj : A.Best n O J) (v) : J v ⊆ range n := (hj v).1.trans (filter_subset _ _)
lemma ucard (ho : A.Opt n O) : (A.U O).card = O.card * A.k := by
  rw [U,card_biUnion ho.2]; simp [A.rank]

lemma touch (ho : A.Opt n O) (hj : A.Best n O J) (i : ℕ) :
    ((A.U O).filter fun v => i ∈ J v).card ≤ A.k^2 := by
  let T := O.filter fun f => ¬Disjoint (A.e f) (A.e i)
  have ht : T.card ≤ A.k := by
    have he (f) (hf : f ∈ T) := not_disjoint_iff.mp (mem_filter.mp hf).2
    choose! g h1 h2 using he
    have hu : Set.InjOn g ↑T := by
      intro f hf d hd eq
      by_contra ne
      exact disjoint_left.mp (ho.2 (mem_filter.mp hf).1 (mem_filter.mp hd).1 ne)
        (h1 _ hf) (eq.symm ▸ h1 _ hd)
    exact (card_le_card_of_injOn _ h2 hu).trans (A.rank i).le
  have sub : (A.U O).filter (fun v => i ∈ J v) ⊆ A.U T := by
    intro v hv
    obtain ⟨f,hf,hv',hd⟩ := (mem_filter.mp ((hj v).1 (mem_filter.mp hv).2)).2
    exact mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨hf,hd⟩,hv'⟩
  refine (card_le_card sub).trans ?_
  have he : A.Opt n T := ⟨(filter_subset _ _).trans ho.1,fun _ h _ h' ne =>
    ho.2 (mem_filter.mp h).1 (mem_filter.mp h').1 ne⟩
  rw [A.ucard he,sq]; exact Nat.mul_le_mul_right _ ht

lemma gram_row (ho : A.Opt n O) (hj : A.Best n O J) (v : ℕ) :
    (∑ u ∈ A.U O, (A.law n).ip (A.signal (J v)) (A.signal (J u))) ≤ (A.k:ℝ)^2 := by
  have bound : (∑ u ∈ A.U O, ∑ i ∈ J v ∩ J u, A.b i) ≤
      (A.k:ℝ)^2 * ∑ i ∈ J v,A.b i := by
    have eq (u) : J v ∩ J u = (J v).filter fun i => i ∈ J u := by ext; simp
    simp_rw [eq,sum_filter]
    rw [sum_comm,mul_sum]
    apply sum_le_sum; intro i _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast A.touch ho hj i) (A.bp i)
  have hh := sum_le_sum (s:=A.U O) fun u _ => (A.cov (A.times hj v) (A.times hj u)).2
  rw [←mul_sum] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left bound (A.pr_nn _))
  linarith only [hu,mul_le_mul_of_nonneg_left
    ((A.pr_charge (J v)).trans (sub_le_self 1 (A.pr_nn _))) (sq_nonneg (A.k:ℝ))]

def Y (n : ℕ) (B : Finset RV) (J : ℕ → Finset ℕ) (v : ℕ) : RV :=
  let g := (A.law n).res B (A.I n v)
  let h := A.signal (J v)
  if (A.law n).ip (A.I n v) h ≤ (A.law n).ip g g then g else h

def C : ℝ := A.D+(A.k:ℝ)^2

structure Directions (A : Stream) (n : ℕ) (O : Finset ℕ) (y : ℕ → RV) : Prop where
  mean : ∀ v, A.law n (y v) = 0
  norm : ∀ v, (A.law n).ip (y v) (y v) ≤ 1
  bessel : ∀ g, ∑ v ∈ A.U O, (A.law n).ip g (y v)^2 ≤ A.C*(A.law n).ip g g
  mass : (O.card:ℝ) - A.deficit n O - (A.k-1/20:ℝ)*A.X n - 6*A.k*A.Λ n ≤ ∑ v ∈ A.U O, (A.law n).ip (A.I n v) (y v)
  local_test : ∀ v, ∀ K ⊆ A.localSet n O v,
    (A.law n).ip (A.I n v) (A.signal K) ≤ (A.law n).ip (A.I n v) (y v)


lemma directions (ho : A.Opt n O) : ∃ y, A.Directions n O y := by
  obtain ⟨B,hB,hm,hs⟩ := A.residual ho
  obtain ⟨J,hJ⟩ := A.best n O
  let P := A.law n
  let g := fun v => P.res B (A.I n v)
  let h := fun v => A.signal (J v)
  have hg (v) : P.ip (A.I n v) (g v) = P.ip (g v) (g v) := hB.transfer _ _
  have he (v) : P.ip (A.I n v) (A.Y n B J v) =
      max (P.ip (g v) (g v)) (P.ip (A.I n v) (h v)) := by
    change P.ip _ (if P.ip (A.I n v) (h v) ≤ P.ip (g v) (g v) then g v else h v) = _
    split
    next H => rw [hg,max_eq_left H]
    next H => rw [max_eq_right (le_of_not_ge H)]
  refine ⟨A.Y n B J,?_,?_,?_,hm.trans ?_,?_⟩
  · intro v
    dsimp only [Y]
    split
    · exact hB.mean _
    · rw [signal,Mean.sub,A.law_mute (A.times hJ _),Mean.scale,Mean.one]; ring
  · intro v; dsimp only [Y]; split
    · apply (hB.res_le _).trans
      rw [Mean.ip,A.idemI]; exact A.zu _ _
    · refine (A.cov (A.times hJ v) (A.times hJ v)).2.trans ?_
      rw [inter_self]
      exact (A.pr_charge _).trans (sub_le_self 1 (A.pr_nn _))
  · intro f
    have h1 := P.gram (A.U O) h ((A.k:ℝ)^2) (sq_nonneg _)
      (fun i _ j _ => (A.cov (A.times hJ i) (A.times hJ j)).1)
      (fun i _ => A.gram_row ho hJ i) f
    rw [C,add_mul]
    apply le_trans _ (add_le_add (hs f) h1)
    rw [← sum_add_distrib]
    apply sum_le_sum; intro v _
    dsimp only [Y,h,P]; split
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  · exact sum_le_sum fun v _ => (le_max_left _ _).trans (he v).ge
  · intro v K hk; exact ((hJ v).2 K hk).trans ((le_max_right _ _).trans (he v).ge)
end Stream
end Gain
