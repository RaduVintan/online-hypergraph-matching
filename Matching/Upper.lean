module

public import Matching.Stream
public import Matching.Value

@[expose] public section


/-! All sufficiently large ranks. No edge-colouring theorem is assumed. -/
namespace Batch
noncomputable section
open Fintype
open scoped Classical

def Hard (k : ℕ) (ε : ℝ) : Prop :=
  ∃ (T q : ℕ) (P V : Type) (_ : Fintype P) (_ : Fintype V)
    (G : Game T q Unit P V), 0 < T ∧ 2 ≤ q ∧ Fintype.card P = k ∧
      (∀ w, Optimal G w T) ∧
      ∀ μ, Legal G μ →
       (∑ w, payoff μ w) / Fintype.card (Hist T q) ≤ ((1 + ε) / k) * T

variable {T q k : ℕ} {P V : Type} [Fintype P]

def labels (G : Game T q Unit P V) : Finset V :=
  Finset.univ.image fun x : Hist T q × Fin T × Fin q × P =>
    G.edge x.1 x.2.1 x.2.2.1 () x.2.2.2

def narrow (G : Game T q Unit P V) : Game T q Unit P (↥(labels G)) where
  edge := fun w i c _ u => ⟨G.edge w i c () u,
    Finset.mem_image.mpr ⟨(w,i,c,u),Finset.mem_univ _,rfl⟩⟩
  online := fun w w' i h c _ => funext fun u => Subtype.ext (congrFun (G.online w w' i h c ()) u)
  simple := fun w i j c d _ _ h =>
    G.simple w i j c d () () (funext fun u => congrArg Subtype.val (congrFun h u))
  marker := fun w i c d _ h => G.marker w i c d () (fun u e => h u (Subtype.ext e))
  within := fun _ _ _ _ _ h => (h (Subsingleton.elim ..)).elim
  future := by
    intro w i j h c d _ _
    rw [← G.future w i j h c d () ()]
    exact ⟨fun a u e => a u (Subtype.ext e),fun a u e => a u (congrArg Subtype.val e)⟩

lemma hard_game (G : Game T q Unit P V) (ht : 0 < T) (hq : 2 ≤ q)
    (hk : 0 < k) (hp : Fintype.card P = k)
    {ε : ℝ} (he : (q:ℝ)*k ≤ (1+ε)*(q-1)*T) :
    Hard k ε := by
  let F := narrow G
  refine ⟨T,q,P,↥(labels G),inferInstance,inferInstance,F,ht,hq,hp,?_,fun μ h => ?_⟩
  · intro w; simpa using optimum F w
  have : NeZero q := ⟨by omega⟩
  have hpw : (0:ℝ) < Fintype.card (Hist T q) := by exact_mod_cast Fintype.card_pos
  have hq' : 0 < (q:ℝ)-1 := by have : (2:ℝ) ≤ q := by exact_mod_cast hq
                               linarith
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ hpw,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hk']
  apply le_of_mul_le_mul_left _ hq'
  have H := expected F h
  simp only [Fintype.card_unit,Nat.cast_one,mul_one] at H
  linarith only [mul_le_mul_of_nonneg_right H hk'.le, mul_le_mul_of_nonneg_right he hpw.le]

lemma fit_rank (C K : ℕ) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∃ s z : ℕ, K ≤ s ∧
      (C+2)*s + (3*s+(2+z)) = k ∧ k ≤ (C+6)*s := by
  let D := C+5
  have hd : 0 < D := by unfold D; omega
  refine ⟨2+(K+D+2)*D, fun k hk => ?_⟩
  let s := (k-2)/D
  have hs : K+D+2 ≤ s := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hm := Nat.mod_lt (k-2) hd
  have eq : D*s+(k-2)%D = k-2 := Nat.div_add_mod _ _
  refine ⟨s,(k-2)%D,by omega,?_,?_⟩
  · rw [show (C+2)*s+(3*s+(2+(k-2)%D)) = D*s+(k-2)%D + 2 by unfold D; ring]
    omega
  · rw [show (C+6)*s = D*s+s by unfold D; ring]; omega

/-- Uniform oblivious law on simple k-partite k-uniform instances.
    The benchmark is the same positive integer on the entire support. -/
theorem upper_bound (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → Hard k ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (7/ε)
  let q := n+2
  have hq : 2 ≤ q := by unfold q; omega
  have hh : (7 : ℝ) < n*ε := (div_lt_iff₀ he).mp hn
  have hu : (q:ℝ)+6 ≤ (1+ε)*(q-1) := by unfold q; push_cast; linarith
  obtain ⟨K,hK⟩ := configs q q (by omega)
  obtain ⟨N,hN⟩ := fit_rank q K
  refine ⟨N+1,fun k hk => ?_⟩
  obtain ⟨s,z,hs,hr,hup⟩ := hN k (by omega)
  let A := (hK s hs).some
  have hp : 0 < q*s := Nat.mul_pos (by omega) A.sp
  refine hard_game (instanceGame A z) hp hq (by omega) ?_ ?_
  · simpa only [Part,Spare,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin] using hr
  · have h1 : (k:ℝ) ≤ ((q:ℝ)+6)*s := by exact_mod_cast hup
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q),
      mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ q*(s:ℝ) by positivity)]
end
end Batch
#print axioms Batch.upper_bound
