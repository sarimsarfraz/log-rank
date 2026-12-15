module
public import LogRank.Fractional.Margin.Packing
public import Mathlib.GroupTheory.Index

/-!
# The period subgroup of a majority profile

Different left cosets of the subgroup have separated means. The
packing bound works equally well when only some of the cosets are
considered and all the translated sets stay in a smaller domain.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Margin
open Finset Real
open scoped Classical RealInnerProductSpace

variable {G : Type} [Group G]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def period (D : Finset G) : Subgroup G where
  carrier := {g | ∀ y, y*g ∈ D ↔ y ∈ D}
  one_mem' := fun y => by simp
  mul_mem' := by
    intro a b ha hb y
    rw [← mul_assoc]
    exact (hb (y*a)).trans (ha y)
  inv_mem' := by
    intro a ha y
    simpa using (ha (y*a⁻¹)).symm

lemma period_iff (D : Finset G) (g h : G) :
    g⁻¹*h ∈ period D ↔ ∀ y, y*g ∈ D ↔ y*h ∈ D := by
  constructor
  · intro hm y
    simpa [mul_assoc] using (hm (y*g)).symm
  intro hs y
  simpa [mul_assoc] using (hs (y*g⁻¹)).symm

structure GroupGap (T : Finset G) (u v : G → V) (N δ : ℝ) : Prop extends
    Gap (fun x y => x*y ∈ T) u v N δ where
  balance : ∀ x y z, ⟪u x,v (y*z)⟫ = ⟪u (x*y),v z⟫
  invariant : ∀ x y z, ⟪v (x*y),v (x*z)⟫ = ⟪v y,v z⟫

variable {T D S : Finset G} {u v : G → V} {N δ τ : ℝ}

def orbit (v : G → V) (S : Finset G) (g : G) :=
  avg fun s : S => v (g*s.val)

lemma GroupGap.orbit_inner (h : GroupGap T u v N δ) (x y : G) (S : Finset G) :
    ⟪u x,orbit v S y⟫ = ⟪u (x*y),avg (fun s : S => v s.val)⟫ := by
  rw [orbit,inner_avg,inner_avg]
  simp only [h.balance]

lemma Profile.separate (hp : Profile (fun x y => x*y ∈ T) S τ D)
    (h : GroupGap T u v N δ) (ht : τ ≤ δ/4) {g l : G} (hne : g⁻¹*l ∉ period D) :
    (δ/2)^2*N ≤ ‖orbit v S g - orbit v S l‖^2 := by
  have he (a b : G) (y : G) (ha : y*a ∈ D) (hb : y*b ∉ D) :
      (δ/2)^2*N ≤ ‖orbit v S a - orbit v S b‖^2 := by
    have hδ := h.dpos
    refine inner_lower_bound (h.left y) (by positivity) ?_
    rw [inner_sub_right,h.orbit_inner,h.orbit_inner]
    linarith only [hp.high h.toGap ht ha,hp.low h.toGap ht hb]
  rw [period_iff] at hne
  obtain ⟨y,hy⟩ := not_forall.mp hne
  by_cases hg : y*g ∈ D
  · exact he g l y hg (fun hl => hy (iff_of_true hg hl))
  rw [norm_sub_rev]
  exact he l g y (by_contra fun hl => hy (iff_of_false hg hl)) hg

theorem Profile.pack (hp : Profile (fun x y => x*y ∈ T) S τ D)
    (h : GroupGap T u v N δ) (ht : τ ≤ δ/4)
    {R : Type} [Fintype R] (g : R → G)
    (hg : ∀ i j, (g i)⁻¹*g j ∈ period D → i = j)
    (Ω : Finset G) (ho : ∀ i x, x ∈ S → g i*x ∈ Ω) :
    Fintype.card R * S.card^rounds δ ≤ 2 * Ω.card^rounds δ := by
  let : Nonempty S := hp.nonempty.to_subtype
  let w (i : R) (s : S) : Ω := ⟨g i * s.val,ho i _ s.property⟩
  have hw (i : R) : Function.Injective (w i) :=
    fun _ _ he => Subtype.ext (mul_left_cancel (congrArg Subtype.val he))
  have hs (i j : R) (hne : i ≠ j) :=
    hp.separate h ht (g := g i) (l := g j) (fun hh => hne (hg i j hh))
  have he := packing w hw (fun a : Ω => v a.val) (fun a => h.right a.val)
    h.pos h.dpos hs
  rwa [Fintype.card_coe,Fintype.card_coe] at he

theorem Profile.index [Fintype G] (hp : Profile (fun x y => x*y ∈ T) S τ D)
    (h : GroupGap T u v N δ) (ht : τ ≤ δ/4)
    (ht' : 0 < τ) (hs : τ^rounds δ * Fintype.card G ≤ (S.card:ℝ)) :
    ((period D).index:ℝ) ≤ 2 * (τ⁻¹)^((rounds δ)^2) := by
  let g (i : G ⧸ period D) : G := i.out
  have hg (i j : G ⧸ period D) (hc : (g i)⁻¹*g j ∈ period D) : i = j :=
    (Quotient.out_eq i).symm.trans ((QuotientGroup.eq.mpr hc).trans (Quotient.out_eq j))
  have hc := hp.pack h ht g hg univ (fun _ _ _ => mem_univ _)
  rw [card_univ,← Nat.card_eq_fintype_card,← Subgroup.index_eq_card] at hc
  have hc' : ((period D).index:ℝ) * S.card^rounds δ ≤
      2 * (Fintype.card G:ℝ)^rounds δ := by exact_mod_cast hc
  have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs (rounds δ))
    (Nat.cast_nonneg (α := ℝ) (period D).index)).trans hc'
  rw [mul_pow,← pow_mul,← pow_two,← mul_assoc] at hh
  have hn := card_pos_real G
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right hh (by positivity)

end LogRank.Fractional.Margin
