module
public import LogRank.Layers.Reconstruct

/-! Multiplication by one layer preserves a polynomial bound on translates. -/
@[expose] public section
noncomputable section
namespace LogRank.Layers
open AltChart AltSlots GroupEntropy Interaction.Clifford Chief Charts Coordinate Finset
open scoped Classical Matrix

variable {G H Γ ι A : Type} [Group G] [Group H] [Group Γ]
  [Fintype G] [Fintype H] [Fintype Γ] [Fintype ι] [DecidableEq ι] [Fintype A]

variable {r : ℕ} {N : Subgroup H} {d : Γ → H} {y : Γ → N}

/-- It suffices to propagate a bound on representations with scalar commutant. -/
def Cost (r : ℕ) (d : Γ → H) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (U : URep H ι),
    U.Scalar → Fintype.card ι ≤ r →
    Width (fun z => U.mat (d z)) ((Fintype.card ι)^(40962+1))

lemma Cost.next [N.Normal] (hy : Cost r y) (hd : Fits r N d) :
    Cost r (fun z => d z * (y z:H)) := by
  intro ι _ _ _ U hs hr
  obtain ⟨m,⟨P⟩⟩ := table_exists N
  refine step P U (n := 40962) d y ?_ ?_
  · intro u hu
    refine ⟨_,hd ι (Fin m) U hs hr P u hu (copies P U u),?_⟩
    rw [← mul_pow,ratio hs hu]
  · intro u hu
    have : Nonempty (Fin (P.dim u)) := Fin.pos_iff_nonempty.mp (P.pos u)
    have h := hy _ (P.rep u) (scalar P u) (by rw [Fintype.card_fin]; exact (type_dim_le P U hu).trans hr)
    rw [Fintype.card_fin] at h
    exact h

lemma Cost.finish (hy : Cost r y) (U : URep H ι) (hr : Fintype.card ι ≤ r) :
    Width (fun z => U.mat (y z:H)) ((Fintype.card ι)^(40962+1)) := by
  obtain ⟨m,⟨P⟩⟩ := table_exists N
  have he : (fun z => U.mat (y z:H)) = (fun z => U.mat (1 * (y z:H))) := by
    simp only [one_mul]
  rw [he]
  refine step P U (n := 40962) (fun _ => 1) y ?_ ?_
  · intro u hu
    refine ⟨1,fun j => width_const _,?_⟩
    rw [one_mul]
    exact pow_le_pow_left₀ (Nat.zero_le _) (type_dim_le P U hu) 40962
  · intro u hu
    have : Nonempty (Fin (P.dim u)) := Fin.pos_iff_nonempty.mp (P.pos u)
    have h := hy _ (P.rep u) (scalar P u) (by rw [Fintype.card_fin]; exact (type_dim_le P U hu).trans hr)
    rw [Fintype.card_fin] at h
    exact h

omit [Fintype H] in
lemma Cost.const (x : H) : Cost r (fun _ : Γ => x) := by
  intro ι _ _ _ U _ _
  refine width_mono (width_const _) ?_
  exact one_le_pow₀ (Fintype.card_pos (α := ι)) (n := 40962+1)

omit [Fintype H] [Fintype G] in
lemma pull_scalar (p : H →* G) (hp : Function.Surjective p) (U : URep G ι) (hu : U.Scalar) :
    (URep.mk (U.mat.comp p) (fun g => by simp only [MonoidHom.comp_apply,map_inv,U.inv])).Scalar := by
  intro M hM
  apply hu
  intro g
  obtain ⟨x,rfl⟩ := hp g
  exact hM x

omit [Fintype H] [Fintype G] [Fintype Γ] in
lemma Cost.push (hd : Cost r d) (p : H →* G) (hp : Function.Surjective p) :
    Cost r (p ∘ d) := by
  intro ι _ _ _ U hU hr
  exact hd ι _ (pull_scalar p hp U hU) hr

end LogRank.Layers
