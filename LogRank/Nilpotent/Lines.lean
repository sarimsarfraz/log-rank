module

public import LogRank.GroupEntropy.TableRestrictions
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A small projective orbit for a nilpotent unitary action

Inside a nonzero invariant subspace take a nonscalar element as low as
possible in the upper central series. It commutes up to scalars with the
action on this subspace. Its distinct eigenspaces are orthogonal, so the
problem reduces to any one eigenspace and its stabilizer. No hypothesis
of irreducibility is needed for this part.
-/
@[expose] public section
noncomputable section
open scoped Classical Matrix ComplexOrder commutatorElement
open Finset Matrix LogRank.GroupEntropy
namespace LogRank.Nilpotent

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]

def act (U : URep G ι) (g : G) : Module.End ℂ (ι → ℂ) := (U.mat g).mulVecLin

variable {U : URep G ι} {u v : ι → ℂ} {g x : G}

lemma act_eq (U : URep G ι) (g : G) (v : ι → ℂ) : act U g v = U.mat g *ᵥ v := rfl

@[simp] lemma act_one (U : URep G ι) (v : ι → ℂ) : act U 1 v = v := by
  rw [act_eq, map_one, one_mulVec]

lemma act_mul (U : URep G ι) (g h : G) (v : ι → ℂ) :
    act U (g*h) v = act U g (act U h v) := by
  rw [act_eq, act_eq, act_eq, map_mul, mulVec_mulVec]

lemma act_ne (U : URep G ι) (g : G) (hv : v ≠ 0) : act U g v ≠ 0 := by
  intro he
  exact hv (by rw [← act_one U v, ← inv_mul_cancel g, act_mul, he, map_zero])

lemma unitary (U : URep G ι) (g : G) (u v : ι → ℂ) :
    star (act U g u) ⬝ᵥ act U g v = star u ⬝ᵥ v := by
  rw [act_eq, act_eq, star_mulVec, ← dotProduct_mulVec, ← U.inv, mulVec_mulVec, ← map_mul,
    inv_mul_cancel, map_one, one_mulVec]

lemma eigen_mul_eq {s t : ℂ} (hu : act U g u = s • u) (hv : act U g v = t • v)
    (h : star u ⬝ᵥ v ≠ 0) : star s * t = 1 := by
  have he := unitary U g u v
  rw [hu, hv, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc] at he
  exact mul_right_cancel₀ h (he.trans (one_mul _).symm)

lemma eigen_eq {s t : ℂ} (hu : act U g u = s • u) (hv : act U g v = t • v)
    (h : star u ⬝ᵥ v ≠ 0) : s = t := by
  have hn : u ≠ 0 := by intro he; simp [he] at h
  have hs := eigen_mul_eq hu hu (mt dotProduct_star_self_eq_zero.mp hn)
  have hs' : star s ≠ 0 := left_ne_zero_of_mul_eq_one hs
  exact mul_left_cancel₀ hs' (hs.trans (eigen_mul_eq hu hv h).symm)

def Stable (U : URep G ι) (H : Subgroup G) (W : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ g ∈ H, ∀ v ∈ W, act U g v ∈ W

def Scalar (U : URep G ι) (W : Submodule ℂ (ι → ℂ)) (g : G) : Prop :=
  ∃ z : ℂ, ∀ v ∈ W, act U g v = z • v

variable {H : Subgroup G} {W : Submodule ℂ (ι → ℂ)}

/-- Commute the chosen element past the subgroup action, up to a scalar. -/
lemma find_scalar_commutators {c : ℕ} (hn : Subgroup.upperCentralSeries G c = ⊤)
    (h : ¬ ∀ g ∈ H, Scalar U W g) :
    ∃ x ∈ H, ¬ Scalar U W x ∧ ∀ g ∈ H, Scalar U W ⁅x,g⁆ := by
  let P (i : ℕ) := ∃ x ∈ H, x ∈ Subgroup.upperCentralSeries G i ∧ ¬ Scalar U W x
  have he : ∃ i, P i := by
    push Not at h
    obtain ⟨x,hx,hns⟩ := h
    exact ⟨c,x,hx,by rw [hn]; trivial,hns⟩
  obtain ⟨x,hx,hxc,hns⟩ := Nat.find_spec he
  refine ⟨x,hx,hns,?_⟩
  have hpos : 0 < Nat.find he := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, Subgroup.upperCentralSeries_zero,
      Subgroup.mem_bot] at hxc
    exact hns ⟨1, fun v _ => by rw [hxc, act_one, one_smul]⟩
  intro g hg
  by_contra hns'
  refine Nat.find_min he (Nat.sub_lt hpos (by decide : 0 < 1)) ⟨⁅x,g⁆, ?_, ?_, hns'⟩
  · rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem hx hg) (H.inv_mem hx)) (H.inv_mem hg)
  exact Subgroup.mem_upperCentralSeries_succ_iff.mp
    (by rwa [Nat.sub_add_cancel hpos]) g

lemma eigenspace_smaller (hW : W ≠ ⊥) (hs : Stable U H W) (hx : x ∈ H)
    (hns : ¬ Scalar U W x) :
    ∃ z : ℂ, W ⊓ (act U x).eigenspace z ≠ ⊥ ∧ W ⊓ (act U x).eigenspace z < W := by
  let := Submodule.nontrivial_iff_ne_bot.mpr hW
  let A : Module.End ℂ W := (act U x).restrict (hs x hx)
  obtain ⟨z,hz⟩ := A.exists_eigenvalue
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  refine ⟨z, ?_, inf_le_left, ?_⟩
  · intro he
    have h : v.val ∈ W ⊓ (act U x).eigenspace z :=
      ⟨v.property, Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hv.apply_eq_smul)⟩
    rw [he, Submodule.mem_bot] at h
    exact hv.2 (Subtype.ext h)
  intro hh
  exact hns ⟨z, fun v hv => Module.End.mem_eigenspace_iff.mp (hh hv).2⟩

lemma eigen_translate (hs : Stable U H W) (hx : x ∈ H) (hg : g ∈ H)
    (hh : Scalar U W ⁅x,g⁆) (z : ℂ) :
    ∃ t : ℂ, ∀ v ∈ W ⊓ (act U x).eigenspace z,
      act U x (act U g v) = t • act U g v := by
  obtain ⟨c,hc⟩ := hh
  refine ⟨c * z, fun v hv => ?_⟩
  have he : ⁅x,g⁆ * (g * x) = x * g := by
    rw [commutatorElement_def, ← mul_assoc, inv_mul_cancel_right, inv_mul_cancel_right]
  rw [← act_mul, ← he, act_mul, hc _ (hs _ (H.mul_mem hg hx) v hv.1), act_mul,
    Module.End.mem_eigenspace_iff.mp hv.2, map_smul, mul_smul]

variable [Finite G]

lemma inverse_closed {P : G → Prop} (h1 : P 1) (hm : ∀ x y, P x → P y → P (x*y))
    {g : G} (hg : P g) : P g⁻¹ := by
  have hp (n : ℕ) : P (g ^ n) := by
    induction n with
    | zero => rwa [pow_zero]
    | succ n ih => rw [pow_succ]; exact hm _ _ ih hg
  have he : g ^ (orderOf g - 1) = g⁻¹ := by
    apply mul_right_cancel (b := g)
    rw [inv_mul_cancel, ← pow_succ, Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one]
  rw [← he]
  exact hp _

def stabilizer (U : URep G ι) (V : Submodule ℂ (ι → ℂ)) : Subgroup G where
  carrier := {g | ∀ v ∈ V, act U g v ∈ V}
  one_mem' v hv := by rwa [act_one]
  mul_mem' := by
    intro x y hx hy v hv
    rw [act_mul]
    exact hx _ (hy v hv)
  inv_mem' := by
    intro g hg
    refine inverse_closed (P := fun x => ∀ v ∈ V, act U x v ∈ V)
      (fun v hv => by rwa [act_one]) ?_ hg
    intro x y hx hy v hv
    rw [act_mul]
    exact hx _ (hy v hv)

def line (U : URep G ι) (v : ι → ℂ) : Subgroup G where
  carrier := {g | ∃ c : ℂ, act U g v = c • v}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro x y ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨d*c, by rw [act_mul, hd, map_smul, hc, mul_smul]⟩
  inv_mem' := by
    intro g hg
    refine inverse_closed (P := fun x => ∃ c : ℂ, act U x v = c • v)
      ⟨1,by simp⟩ ?_ hg
    rintro x y ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨d*c, by rw [act_mul, hd, map_smul, hc, mul_smul]⟩

lemma mem_line : g ∈ line U v ↔ ∃ c : ℂ, act U g v = c • v := Iff.rfl

lemma choose_line_aux {c : ℕ} (hn : Subgroup.upperCentralSeries G c = ⊤) (U : URep G ι)
    (n : ℕ) : ∀ (H : Subgroup G) (W : Submodule ℂ (ι → ℂ)), W ≠ ⊥ → Stable U H W →
      Module.finrank ℂ W = n →
      ∃ v ∈ W, v ≠ 0 ∧ ∀ g ∈ H, star v ⬝ᵥ act U g v ≠ 0 → g ∈ line U v := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H W hW hs hdim
    by_cases hall : ∀ g ∈ H, Scalar U W g
    · obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      refine ⟨v,hv,hne,?_⟩
      intro g hg _
      obtain ⟨c,hc⟩ := hall g hg
      exact ⟨c,hc v hv⟩
    obtain ⟨x,hx,hns,hsc⟩ := find_scalar_commutators hn hall
    obtain ⟨z,hz,hlt⟩ := eigenspace_smaller hW hs hx hns
    let V := W ⊓ (act U x).eigenspace z
    let K := H ⊓ stabilizer U V
    have hK : Stable U K V := fun _ hg => hg.2
    have hdim' : Module.finrank ℂ V < n :=
      (Submodule.finrank_lt_finrank_of_lt hlt).trans_eq hdim
    obtain ⟨v,hv,hne,hv'⟩ := ih _ hdim' K V hz hK rfl
    refine ⟨v,hv.1,hne,?_⟩
    intro g hg hp
    obtain ⟨t,ht⟩ := eigen_translate hs hx hg (hsc g hg) z
    have he : z = t := eigen_eq (Module.End.mem_eigenspace_iff.mp hv.2) (ht v hv) hp
    subst t
    have hstab : g ∈ stabilizer U V := fun y hy =>
      ⟨hs g hg y hy.1,Module.End.mem_eigenspace_iff.mpr (ht y hy)⟩
    exact hv' g ⟨hg,hstab⟩ hp

lemma choose_line [Nonempty ι] {c : ℕ} (hn : Subgroup.upperCentralSeries G c = ⊤)
    (U : URep G ι) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ g, star v ⬝ᵥ act U g v ≠ 0 → g ∈ line U v := by
  obtain ⟨v,_,hv,h⟩ := choose_line_aux hn U _ ⊤ ⊤ top_ne_bot
    (fun _ _ _ _ => Submodule.mem_top) rfl
  exact ⟨v,hv,fun g => h g (Subgroup.mem_top _)⟩

lemma index_line_le (hv : v ≠ 0)
    (h : ∀ g, star v ⬝ᵥ act U g v ≠ 0 → g ∈ line U v) :
    (line U v).index ≤ Fintype.card ι := by
  let _ := Fintype.ofFinite G
  let w (i : G ⧸ line U v) := act U i.out v
  have ho (i j : G ⧸ line U v) (hij : i ≠ j) : star (w i) ⬝ᵥ w j = 0 := by
    by_contra hn
    have hm : i.out⁻¹ * j.out ∈ line U v := by
      apply h
      rw [← unitary U i.out v, ← act_mul, mul_inv_cancel_left]
      exact hn
    have he := QuotientGroup.eq.mpr hm
    exact hij ((Quotient.out_eq i).symm.trans (he.trans (Quotient.out_eq j)))
  have hi : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have he := congrArg (fun x => star (w i) ⬝ᵥ x) hc
    change star (w i) ⬝ᵥ (∑ j, c j • w j) = star (w i) ⬝ᵥ 0 at he
    rw [dotProduct_sum, sum_eq_single i, dotProduct_smul, smul_eq_mul, dotProduct_zero] at he
    · exact (mul_eq_zero.mp he).resolve_right
        (mt dotProduct_star_self_eq_zero.mp (act_ne U _ hv))
    · intro j _ hj
      rw [dotProduct_smul, ho i j (Ne.symm hj), smul_zero]
    · simp
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  simpa only [Module.finrank_pi] using hi.fintype_card_le_finrank

end LogRank.Nilpotent
