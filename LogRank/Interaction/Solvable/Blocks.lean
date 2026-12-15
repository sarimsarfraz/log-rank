module
public import LogRank.Interaction.Solvable.Order
public import LogRank.Nilpotent.Orbit

/-!
# A minimal orthogonal block

Among nonzero subspaces whose distinct translates are orthogonal,
choose one of minimum dimension. Its stabilizer has index at most the
ambient dimension. The action on the block admits no further split of
this kind, since such a split lifts to the original space.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Solvable
open GroupEntropy Module
open scoped Classical InnerProductSpace

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (U : Action G E) (W : Submodule ℂ E)

def Block : Prop :=
  ∀ (g : G) (x : E), x ∈ W → ∀ y ∈ W, ⟪x, U.ρ g y⟫_ℂ ≠ 0 → ∀ v ∈ W, U.ρ g v ∈ W

def Primitive : Prop :=
  ∀ W : Submodule ℂ E, W ≠ ⊥ → Block U W → W = ⊤

lemma apply_mul (g h : G) (v : E) : U.ρ (g * h) v = U.ρ g (U.ρ h v) := by
  rw [map_mul]
  rfl

lemma apply_one (v : E) : U.ρ 1 v = v := by rw [map_one]; rfl

lemma apply_ne (g : G) {v : E} (hv : v ≠ 0) : U.ρ g v ≠ 0 := by
  intro he
  exact hv (by rw [← apply_one U v, ← inv_mul_cancel g, apply_mul, he, map_zero])

variable [Finite G]

def stabilizer : Subgroup G where
  carrier := {g | ∀ v ∈ W, U.ρ g v ∈ W}
  one_mem' := fun v hv => by rwa [apply_one]
  mul_mem' := by
    intro g h hg hh v hv
    rw [apply_mul]
    exact hg _ (hh v hv)
  inv_mem' := by
    intro g hg
    refine Nilpotent.inverse_closed (P := fun k => ∀ v ∈ W, U.ρ k v ∈ W)
      (fun v hv => by rwa [apply_one]) ?_ hg
    intro a b ha hb v hv
    rw [apply_mul]
    exact ha _ (hb v hv)

def part : Action (stabilizer U W) W where
  ρ :=
    { toFun := fun g => (U.ρ g).restrict g.2
      map_one' := by
        apply LinearMap.ext
        intro x
        exact Subtype.ext (apply_one U (x : E))
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro x
        exact Subtype.ext (apply_mul U (g : G) (h : G) (x : E)) }
  adj g x y := U.adj g x y

lemma block_map (hw : Block U W) (V : Submodule ℂ W) (hv : Block (part U W) V) :
    Block U (V.map W.subtype) := by
  rintro g _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy _ ⟨v,hv',rfl⟩
  let k : stabilizer U W := ⟨g, hw g x x.2 y y.2 hxy⟩
  exact ⟨(part U W).ρ k v, hv k x hx y hy hxy v hv', rfl⟩

variable [FiniteDimensional ℂ E]

theorem exists_block [Nontrivial E] :
    ∃ W : Submodule ℂ E, W ≠ ⊥ ∧ Block U W ∧ Primitive (part U W) := by
  let P (n : ℕ) := ∃ W : Submodule ℂ E, W ≠ ⊥ ∧ Block U W ∧ finrank ℂ W = n
  have h : ∃ n, P n :=
    ⟨_, ⊤, top_ne_bot, fun _ _ _ _ _ _ _ _ => Submodule.mem_top, rfl⟩
  obtain ⟨V,hv,hb,he⟩ := Nat.find_spec h
  refine ⟨V, hv, hb, fun T ht hT => ?_⟩
  by_contra hne
  have ht' : T.map V.subtype ≠ ⊥ := by
    obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
    intro he'
    have hh : v.val ∈ T.map V.subtype := ⟨v,hv,rfl⟩
    rw [he', Submodule.mem_bot] at hh
    exact hn (Subtype.ext hh)
  have hl : finrank ℂ (T.map V.subtype) < Nat.find h := by
    rw [Submodule.finrank_map_subtype_eq, ← he]
    exact Submodule.finrank_lt hne
  exact Nat.find_min h hl ⟨_, ht', block_map U V hb T hT, rfl⟩

theorem block_index (hn : W ≠ ⊥) (hb : Block U W) :
    (stabilizer U W).index ≤ finrank ℂ E := by
  let := Fintype.ofFinite G
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let f (i : G ⧸ stabilizer U W) := U.ρ i.out v
  have hi : LinearIndependent ℂ f := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => apply_ne U i.out hne) ?_
    intro i j hij
    by_contra h
    have hs : i.out⁻¹ * j.out ∈ stabilizer U W := by
      apply hb _ v hv v hv
      rw [apply_mul, ← U.adj]
      exact h
    have he := QuotientGroup.eq.mpr hs
    exact hij ((Quotient.out_eq i).symm.trans (he.trans (Quotient.out_eq j)))
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  exact hi.fintype_card_le_finrank

end LogRank.Interaction.Solvable
