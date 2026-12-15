module

public import LogRank.Interaction.Transport
public import LogRank.Interaction.Clifford.Spectrum
public import LogRank.Interaction.Tensor.Image

/-!
# Testing a large abelian normal section

Restriction of characters to the stable detecting subgroup is an
equivariant map. On a jointly faithful section, a common singleton
after restriction bounds the section order by the product of the
detecting index and one character order.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Tensor
open GroupEntropy Finset Clifford
open Real (log exp)
open scoped Matrix ComplexConjugate Classical

variable {G N : Type} [Group G] [AddCommGroup N]
  (ρ : G →* AddMonoid.End N) (D : AddSubgroup N)

def induced (hd : Stable ρ D) : G →* AddMonoid.End D where
  toFun g := {
    toFun n := ⟨ρ g n,hd g _ n.property⟩
    map_zero' := Subtype.ext (map_zero _)
    map_add' n n' := Subtype.ext (map_add (ρ g) n.val n'.val) }
  map_one' := AddMonoidHom.ext fun n => Subtype.ext (Interaction.act_one ρ n)
  map_mul' g k := AddMonoidHom.ext fun n => Subtype.ext (Interaction.act_mul ρ g k n)

def res (x : AddChar N ℂ) : AddChar D ℂ := x.compAddMonoidHom D.subtype

lemma res_move (hd : Stable ρ D) (g : G) (x : AddChar N ℂ) :
    res D (dualAction ρ g x) = dualAction (induced ρ D hd) g (res D x) := rfl

variable [Fintype G] [Fintype N]
  {H : Subgroup G} {A α β : Type} [Fintype A] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] (P : Table H A) (π : H →* Multiplicative N)
  (a : URep G α) (b : URep G β)

def JointlyFaithful : Prop := ∀ h : H, a.mat (h:G) = 1 → b.mat (h:G) = 1 → π h = 1

def OrderBound (R : ℕ) : Prop :=
  ∀ g : G, ∀ z : ℂ, ∀ v : α → ℂ, v ≠ 0 → a.mat g *ᵥ v = z • v →
    IsOfFinOrder z ∧ orderOf z ≤ R

lemma trivial_on {x : AddChar N ℂ} {h : H}
    (hπ : Function.Surjective π) (ha : Factors π a)
    (he : ∀ y ∈ spectrum P π a, res D y = res D x)
    (hn : (π h).toAdd ∈ D) (hx : x (π h).toAdd = 1) : a.mat (h:G) = 1 := by
  have hh (y) (hy : y ∈ spectrum P π a) : y (π h).toAdd = 1 :=
    (congrArg (fun c : AddChar D ℂ => c ⟨(π h).toAdd,hn⟩) (he y hy)).trans hx
  rw [scalar_of_spectrum P π a hπ ha h 1 hh,one_smul]

theorem singleton_size (hπ : Function.Surjective π) (hf : JointlyFaithful π a b)
    (ha : Factors π a) (hb : Factors π b) {x : AddChar N ℂ}
    (hX : ∀ y ∈ spectrum P π a, res D y = res D x)
    (hZ : ∀ y ∈ spectrum P π b, res D y = res D x) :
    Nat.card N ≤ D.index * addOrderOf x := by
  let L := AddSubgroup.zmultiples x
  have he : D ⊓ annihilator L = ⊥ := by
    refine eq_bot_iff.mpr fun n hn => ?_
    obtain ⟨h,hh⟩ := hπ (Multiplicative.ofAdd n)
    have h' : (π h).toAdd = n := congrArg Multiplicative.toAdd hh
    have ha' : (π h).toAdd ∈ D := h'.symm ▸ (show n ∈ D from hn.1)
    have hx : x (π h).toAdd = 1 := by
      rw [h']
      exact (mem_annihilator L n).mp hn.2 _ (AddSubgroup.mem_zmultiples x)
    have h₀ := hf h (trivial_on D P π a hπ ha hX ha' hx) (trivial_on D P π b hπ hb hZ ha' hx)
    exact AddSubgroup.mem_bot.mpr (h'.symm.trans (congrArg Multiplicative.toAdd h₀))
  have h := AddSubgroup.index_inf_le (H := D) (K := annihilator L)
  rw [he,AddSubgroup.index_bot,annihilator_index,Nat.card_eq_fintype_card (α := ↥L),
    Fintype.card_zmultiples] at h
  exact h

variable [H.Normal]

theorem orbit_of_scalar [Nonempty α]
    (hπ : Function.Surjective π) (ha : Factors π a) (hs : a.Scalar)
    (he : ∀ g h, (π (conjH H g h)).toAdd = ρ g (π h).toAdd) :
    SingleOrbit (dualAction ρ) (spectrum P π a) :=
  ⟨spectrum_nonempty P π a hπ ha,
    fun g x => (mem_spectrum_move P π a ρ (MonoidHom.id G) he g x).mpr,
    fun _ hx _ hy => spectrum_transitive P π a ρ (MonoidHom.id G) he hπ hs hx hy⟩

end LogRank.Interaction.Tensor
