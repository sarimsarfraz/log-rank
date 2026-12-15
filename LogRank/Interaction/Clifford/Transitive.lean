module

public import LogRank.Interaction.Clifford.Projection

/-!
# Clifford transitivity

Any set of types stable under L contributes a projection commuting
with the restriction to L. A scalar commutant forces all occurring
types to lie in that set if any of them does. There is no inclusion
assumption between L and H.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Clifford
open GroupEntropy Finset
open scoped Matrix ComplexConjugate Classical

variable {G A ι : Type} [Group G] [Fintype G] {H : Subgroup G} [H.Normal]
  [Fintype A] [Fintype ι] [DecidableEq ι] (P : Table H A) (U : URep G ι)

/-- Orbit of a label under a subgroup of the ambient group. -/
def orbit (L : Subgroup G) (a : A) : Finset A :=
  univ.image fun g : L => act P g a

theorem mem_orbit (L : Subgroup G) (a b : A) :
    b ∈ orbit P L a ↔ ∃ g ∈ L, act P g a = b := by
  simp [orbit]

@[simp] theorem self_mem_orbit (L : Subgroup G) (a : A) : a ∈ orbit P L a :=
  (mem_orbit P L a a).mpr ⟨1,L.one_mem,act_one P a⟩

lemma orbit_stable (L : Subgroup G) {a b : A} {g : G} (hg : g ∈ L)
    (hb : b ∈ orbit P L a) : act P g b ∈ orbit P L a := by
  obtain ⟨k,hk,rfl⟩ := (mem_orbit P L a b).mp hb
  exact (mem_orbit P L a _).mpr ⟨g*k,L.mul_mem hg hk,act_mul P g k a⟩

lemma commute_sum (s : Finset A) (g : G)
    (hs : ∀ a ∈ s, act P g a ∈ s) (hs' : ∀ a ∈ s, act P g⁻¹ a ∈ s) :
    U.mat g * (∑ a ∈ s, projection P U a) = (∑ a ∈ s, projection P U a) * U.mat g := by
  rw [Matrix.mul_sum,Matrix.sum_mul]
  exact sum_bij' (fun a _ => act P g a) (fun a _ => act P g⁻¹ a) hs hs'
    (fun a _ => act_inv P g a) (fun a _ => act_inv' P g a)
    (fun a _ => projection_move P U g a)

lemma scalar_orbit (L : Subgroup G) (hL : (U.restrict L).Scalar) (a : A) :
    ∃ c : ℂ, (∑ b ∈ orbit P L a, projection P U b) = c • (1 : Matrix ι ι ℂ) := by
  apply hL
  rw [URep.mem_inter_iff]
  exact fun g => commute_sum P U (orbit P L a) g
    (fun _ hb => orbit_stable P L g.property hb)
    (fun _ hb => orbit_stable P L (L.inv_mem g.property) hb)

omit [H.Normal] in
lemma scalar_eq (s : Finset A) {c : ℂ}
    (hc : (∑ b ∈ s, projection P U b) = c • (1 : Matrix ι ι ℂ))
    {a : A} (ha : a ∈ types P U) : c = if a ∈ s then 1 else 0 := by
  obtain ⟨M,hM,hn⟩ := inter_exists P (U.restrict H) ha
  have hh := congrArg (fun B => B * M) hc
  simp only [Matrix.sum_mul,projection_inter P U _ hM,Matrix.smul_mul,Matrix.one_mul,
    sum_ite_eq'] at hh
  apply smul_left_injective ℂ hn
  dsimp only
  rw [ite_smul,one_smul,zero_smul]
  exact hh.symm

theorem transitive (L : Subgroup G) (hL : (U.restrict L).Scalar)
    {a b : A} (ha : a ∈ types P U) (hb : b ∈ types P U) :
    ∃ g ∈ L, act P g a = b := by
  obtain ⟨c,hc⟩ := scalar_orbit P U L hL a
  have he := (scalar_eq P U _ hc ha).symm.trans (scalar_eq P U _ hc hb)
  rw [ite_eq_left (self_mem_orbit P L a)] at he
  apply (mem_orbit P L a b).mp
  exact Classical.byContradiction fun hn => one_ne_zero (he.trans (ite_eq_right hn))

theorem transitive_full (hU : U.Scalar) {a b : A}
    (ha : a ∈ types P U) (hb : b ∈ types P U) : ∃ g : G, act P g a = b := by
  have htop : (U.restrict ⊤).Scalar := by
    intro M hM
    apply hU
    rw [URep.mem_inter_iff] at hM ⊢
    exact fun g => hM ⟨g,Subgroup.mem_top _⟩
  obtain ⟨g,_,hg⟩ := transitive P U ⊤ htop ha hb
  exact ⟨g,hg⟩

theorem orbit_eq_types (L : Subgroup G) (hL : (U.restrict L).Scalar)
    {a : A} (ha : a ∈ types P U) : orbit P L a = types P U := by
  ext b
  rw [mem_orbit]
  constructor
  · rintro ⟨g,_,rfl⟩
    exact (mem_types_act P U _ _).mpr ha
  exact transitive P U L hL ha

theorem transitive_onTypes (L : Subgroup G) (hL : (U.restrict L).Scalar)
    (a b : ↥(types P U)) : ∃ g ∈ L, onTypes P U g a = b := by
  obtain ⟨g,hg,he⟩ := transitive P U L hL a.property b.property
  exact ⟨g,hg,Subtype.ext he⟩

theorem transitive_full_onTypes (hU : U.Scalar)
    (a b : ↥(types P U)) : ∃ g : G, onTypes P U g a = b := by
  obtain ⟨g,he⟩ := transitive_full P U hU a.property b.property
  exact ⟨g,Subtype.ext he⟩

end LogRank.Interaction.Clifford
