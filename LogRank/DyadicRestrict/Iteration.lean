module
public import LogRank.DyadicRestrict.Cosets

/-!
# Affine descent with a telescoping dimension budget
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

open Park

/-- No permitted quotient can reduce the objective by more than the tolerance. -/
def QuotientStable {A : Type} [Fintype A] [AddCommGroup A] (p w : Law A)
    (N T : ℕ) (ε W τ : ℝ) : Prop :=
  ∀ U : AddSubgroup A, Park.size U ≤ W →
    potential p w N T ε ≤ potential (proj U p) (proj U w) N T ε + τ

variable {G : Type} [AddCommGroup G] [Fintype G] {f : G → Bool}
    {w : Law (freq f)} {N T : ℕ} {ε W τ c : ℝ}

/-- The terminal spectrum and a charge for every lost dimension in the same inequality. -/
def Reached (f : G → Bool) (w : Law (freq f)) (N T : ℕ) (ε W τ c : ℝ) : Prop :=
  ∃ (J : Type) (_ : AddCommGroup J) (_ : Fintype J) (ι : J →+ G) (x : G),
    Function.Injective ι ∧
    (let g := fun y => f (x + ι y)
     sparsity g ≤ sparsity f ∧
       ∃ v : Law (freq g), Minimum (spectrum g) v N T ε ∧
         QuotientStable (spectrum g) v N T ε W τ ∧
         log (Nat.card G:ℝ) - log (Nat.card J:ℝ) + c * potential (spectrum g) v N T ε ≤
           c * potential (spectrum f) w N T ε)

private lemma reached_self (hm : Minimum (spectrum f) w N T ε)
    (hs : QuotientStable (spectrum f) w N T ε W τ) :
    Reached f w N T ε W τ c := by
  refine ⟨G,inferInstance,inferInstance,AddMonoidHom.id _,0,Function.injective_id,?_⟩
  dsimp only
  rw [show (fun y => f (0 + AddMonoidHom.id G y)) = f from by simp]
  exact ⟨le_rfl,w,hm,hs,by rw [sub_self,zero_add]⟩

private lemma reached_lift (U : AddSubgroup (freq f)) (a : G)
    {u : Law (freq (slice f (perp U) a))} (hc : 0 ≤ c)
    (hu : Park.size U ≤ c * τ)
    (hd : potential (spectrum (slice f (perp U) a)) u N T ε + τ ≤ potential (spectrum f) w N T ε)
    (hr : Reached (slice f (perp U) a) u N T ε W τ c) :
    Reached f w N T ε W τ c := by
  obtain ⟨J,hJ,hF,ι,x,hi,hs,v,hv,hq,he⟩ := hr
  refine ⟨J,hJ,hF,(perp U).subtype.comp ι,a + x.val,
    (perp U).subtype_injective.comp hi,?_⟩
  have heq : (fun y => f (a + x.val + ((perp U).subtype.comp ι) y)) =
      (fun y => slice f (perp U) a (x + ι y)) := by
    funext y
    rw [add_assoc]
    rfl
  dsimp only
  rw [heq]
  refine ⟨hs.trans (sparsity_slice_le f (perp U) a),v,hv,hq,?_⟩
  linarith only [he,perp_codim U,hu,mul_le_mul_of_nonneg_left hd hc]

private theorem reach_aux (hn : 1 ≤ N) (he : 0 ≤ ε)
    (hc : 0 ≤ c) (hc' : W ≤ c * τ) (n : ℕ) :
    ∀ {K : Type} [AddCommGroup K] [Fintype K], (∀ x : K, x+x = 0) →
      ∀ {g : K → Bool} {v : Law (freq g)}, Minimum (spectrum g) v N T ε →
        potential (spectrum g) v N T ε < n * τ → Reached g v N T ε W τ c := by
  induction n with
  | zero =>
    intro K _ _ _ g v hm hb
    simp only [Nat.cast_zero,zero_mul] at hb
    exact (not_lt.mpr (potential_nonneg hm.pos _ _ _ he) hb).elim
  | succ n ih =>
    intro K hK hF hbin g v hm hb
    by_cases hs : QuotientStable (spectrum g) v N T ε W τ
    · exact reached_self hm hs
    unfold QuotientStable at hs
    push Not at hs
    obtain ⟨U,hu,hq⟩ := hs
    obtain ⟨a,u,hmu,hpu⟩ := good_coset hbin U hm.pos hn T he
    have hd := (add_le_add_left hpu τ).trans hq.le
    rw [Nat.cast_succ,add_mul,one_mul] at hb
    exact reached_lift U a hc (hu.trans hc') hd
      (ih (subgroup_binary hbin (perp U)) hmu (by linarith only [hd,hb]))

theorem reach (hG : ∀ x : G, x+x = 0) (hm : Minimum (spectrum f) w N T ε)
    (hn : 1 ≤ N) (he : 0 ≤ ε) (ht : 0 < τ) (hc : 0 ≤ c) (hc' : W ≤ c * τ) :
    Reached f w N T ε W τ c := by
  obtain ⟨n,hb⟩ := exists_nat_gt (potential (spectrum f) w N T ε / τ)
  exact reach_aux hn he hc hc' n hG hm ((div_lt_iff₀ ht).mp hb)

end LogRank.Dyadic
