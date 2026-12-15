module

public import LogRank.CosetCharts.Basic
public import LogRank.CosetCharts.Spec

/-!
# Coset charts and the degree-ratio criterion
-/

@[expose] public section
noncomputable section
namespace LogRank.CosetCharts
open GroupEntropy Interaction.Clifford Chief Charts Coordinate AltSlots Finset Module
open scoped Classical Matrix

variable {G H Λ Γ ι κ : Type} [Group G] [Group H] [Group Λ] [Group Γ]
  [Fintype ι] [DecidableEq ι] {r c b : ℕ} {B : ℝ}

variable [Fintype G] {M : Subgroup G}

/-- No compatibility of a transversal with multiplication is required. -/
lemma transversal (M : Subgroup G) :
    ∃ (Ω : Type) (_ : CommGroup Ω) (_ : Fintype Ω) (t : Ω → G),
      Fintype.card Ω = M.index ∧ ∀ g : G, ∃ z : Ω, ∃ h : M, t z * h = g := by
  let _ : NeZero M.index := ⟨Subgroup.index_pos.ne'⟩
  let Ω := Multiplicative (ZMod M.index)
  have hc : Fintype.card Ω = M.index :=
    (Fintype.card_multiplicative _).trans (ZMod.card _)
  let e : Ω ≃ G ⧸ M := Fintype.equivOfCardEq (hc.trans
    ((M.index_eq_card).trans Nat.card_eq_fintype_card))
  let t := fun z => (e z).out
  refine ⟨Ω,inferInstance,inferInstance,t,hc,fun g => ?_⟩
  let z := e.symm (g : G ⧸ M)
  have hz : (t z : G ⧸ M) = g := (QuotientGroup.out_eq' (e z)).trans (e.apply_symm_apply _)
  exact ⟨z,⟨(t z)⁻¹ * g,QuotientGroup.eq.mp hz⟩,mul_inv_cancel_left _ _⟩

omit [Fintype G] in
lemma constant_action [Fintype Λ] [Nonempty ι] (U : URep G ι) (a : Λ → G)
    (h : ¬ ∃ x, U.mat x ≠ 1) : Width (U.mat ∘ a) ((Fintype.card ι)^c) := by
  have he : U.mat ∘ a = fun _ => 1 := funext fun x => not_not.mp fun hu => h ⟨a x,hu⟩
  rw [he]
  exact width_mono (AltChart.width_const _) (one_le_pow₀ Fintype.card_pos)

/-- A polynomial index paid only on nontrivial irreducibles. -/
theorem Admit.of_index (h : Profile M B) (hi : IndexBound M r c) : Admit G r (c+2) B := by
  obtain ⟨Ω,_,_,t,hc,ht⟩ := transversal M
  let a : Ω × M → G := fun z => t z.1 * z.2
  refine ⟨Ω × M,inferInstance,inferInstance,a,?_,
    profile_prod (Profile.of_small Sections.Small.solvable) h,Good.of_scalar ?_⟩
  · intro x
    obtain ⟨z,m,he⟩ := ht x
    exact ⟨(z,m),he⟩
  · intro ι _ _ _ U hs hu
    by_cases hn : ∃ x, U.mat x ≠ 1
    · have he : U.mat ∘ a = fun z : Ω × M =>
          (U.mat ∘ t) z.1 * (U.restrict M).mat z.2 := by
        ext z i j
        exact congrArg (fun A : Matrix ι ι ℂ => A i j) (map_mul U.mat _ _)
      rw [he]
      refine width_mono ((width_arbitrary (U.mat ∘ t)).mul (width_action (U.restrict M))) ?_
      rw [hc,show c+1+1 = c+2 by rfl,pow_add]
      exact Nat.mul_le_mul_right _ (hi _ hu U.mat U.inv hs hn)
    · exact constant_action U a hn

/-- A step through an arbitrary subgroup, even when it is not normal.
The dimension lost on each constituent pays for the cyclic parameter. -/
theorem Admit.of_ratio (h : Admit M r (c+2) B) (hi : RatioBound M r c) :
    Admit G r (c+2) B := by
  obtain ⟨Λ,_,_,y,hy,hp,hw⟩ := h
  obtain ⟨Ω,_,_,t,hc,ht⟩ := transversal M
  let a : Ω × Λ → G := fun z => t z.1 * (y z.2:G)
  refine ⟨Ω × Λ,inferInstance,inferInstance,a,?_,
    profile_prod (Profile.of_small Sections.Small.solvable) hp,Good.of_scalar ?_⟩
  · intro x
    obtain ⟨z,m,he⟩ := ht x
    obtain ⟨k,rfl⟩ := hy m
    exact ⟨(z,k),he⟩
  · intro ι _ _ _ U hs hu
    by_cases hn : ∃ x, U.mat x ≠ 1
    · obtain ⟨m,⟨P⟩⟩ := table_exists M
      refine Layers.step P U (n := c+1) (fun z : Ω × Λ => t z.1)
        (fun z => y z.2) ?_ ?_
      · intro u ht
        have : Nonempty (Fin (P.dim u)) := Fin.pos_iff_nonempty.mp (P.pos u)
        obtain ⟨D,hD,hd⟩ := inter_exists P (U.restrict M) ht
        have he := hi _ hu U.mat U.inv hs hn _ (P.rep u).mat (P.rep u).inv
          (scalar P u) D hd hD
        rw [Fintype.card_fin,← hc] at he
        exact ⟨_,fun j => (width_arbitrary (fun z => U.mat (t z) * (copies P U u).J j)).precomp
          (MonoidHom.fst Ω Λ),he⟩
      · intro u ht
        have he := hw _ (P.rep u) (by rw [Fintype.card_fin]; exact (type_dim_le P U ht).trans hu)
        rw [Fintype.card_fin] at he
        exact he.precomp (MonoidHom.snd Ω Λ)
    · exact constant_action U a hn

/-- The chart exponent stays fixed throughout the whole sequence. -/
theorem ascend {K : ℕ → Subgroup G} {n : ℕ}
    (h₀ : Admit (K 0) r (c+2) B)
    (h : ∀ i < n, K i ≤ K (i+1) ∧ RatioBound ((K i).subgroupOf (K (i+1))) r c) :
    Admit (K n) r (c+2) B := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    obtain ⟨hs,hr⟩ := h n (Nat.lt_succ_self _)
    let e := (Subgroup.subgroupOfEquivOfLe hs).symm
    exact ((ih fun i hi => h i (Nat.lt_succ_of_lt hi)).push e.toMonoidHom e.surjective).of_ratio hr

#print axioms Admit.of_index
#print axioms ascend

end LogRank.CosetCharts
