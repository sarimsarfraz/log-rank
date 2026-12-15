module
public import LogRank.AltTuple.Moving
public import LogRank.AltTuple.Blocks
public import LogRank.AltProjective.Basic

/-! Subgroups supported on one coordinate of a product of alternating groups. -/
@[expose] public section
noncomputable section
namespace LogRank.AltTuple
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open GroupEntropy Sections Interaction.Clifford Matrix Subgroup Real
open scoped Matrix ComplexOrder commutatorElement

variable {I : Type} {α : I → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

open AltProjective

abbrev Product (α : I → Type) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] :=
  ∀ i, alternatingGroup (α i)

def piece (α : I → Type) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (i : I) (s : Finset (α i)) : Subgroup (Product α) :=
  (AA s).map (MonoidHom.mulSingle (fun i => alternatingGroup (α i)) i)

lemma piece_commute {i j : I} (h : i ≠ j) (s : Finset (α i)) (t : Finset (α j)) :
    piece α i s ≤ centralizer (piece α j t : Set (Product α)) := by
  rintro _ ⟨x,_,rfl⟩
  refine mem_centralizer_iff.mpr ?_
  rintro _ ⟨y,_,rfl⟩
  exact (Pi.mulSingle_commute (f := fun i => alternatingGroup (α i)) h.symm y x).eq

lemma piece_disjoint {i : I} {s t : Finset (α i)} (h : _root_.Disjoint s t) :
    piece α i s ≤ centralizer (piece α i t : Set (Product α)) := by
  rintro _ ⟨x,hx,rfl⟩
  refine mem_centralizer_iff.mpr ?_
  rintro _ ⟨y,hy,rfl⟩
  rw [← map_mul,← map_mul,mem_centralizer_iff.mp (AA_disjoint h hx) y hy]

lemma piece_perfect {i : I} {s : Finset (α i)} (h : 5 ≤ s.card) :
    ⁅piece α i s,piece α i s⁆ = piece α i s := by
  rw [piece,← map_commutator,AA_perfect h]

lemma piece_conj (g : Product α) {i : I} {s : Finset (α i)} {x : Product α}
    (hx : x ∈ piece α i s) : g*x*g⁻¹ ∈ piece α i (g i • s) := by
  obtain ⟨y,hy,rfl⟩ := hx
  refine ⟨g i*y*(g i)⁻¹,?_,?_⟩
  · rw [← AA_conj]
    exact smul_mem_pointwise_smul y (MulAut.conj (g i)) (AA s) hy
  funext j
  by_cases h : j = i
  · subst j
    simp
  simp [Pi.mulSingle_eq_of_ne h]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def fixedBy (U : URep (Product α) ι) (v : ι → ℂ) : Subgroup (Product α) where
  carrier := {g | U.mat g *ᵥ v = v}
  one_mem' := by change U.mat 1 *ᵥ v = v; rw [map_one,one_mulVec]
  mul_mem' {g h} hg hh := by
    change U.mat g *ᵥ v = v at hg
    change U.mat h *ᵥ v = v at hh
    change U.mat (g*h) *ᵥ v = v
    rw [map_mul,← mulVec_mulVec,hh,hg]
  inv_mem' {g} hg := by
    change U.mat g *ᵥ v = v at hg
    change U.mat g⁻¹ *ᵥ v = v
    conv_lhs => rw [← hg]
    rw [mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,one_mulVec]

lemma fixed_off [Fintype I] {U : URep (Product α) ι} {v : ι → ℂ}
    (S : ∀ i, Finset (α i))
    (hcard : ∀ i, 5 ≤ (S i)ᶜ.card)
    (hf : ∀ i (t : Finset (α i)), t ⊆ (S i)ᶜ → t.card = 5 → piece α i t ≤ fixedBy U v)
    (g : Product α) (hg : ∀ i x, x ∈ S i → (g i : Perm (α i)) x = x) :
    U.mat g *ᵥ v = v := by
  let H := fun i => AA (S i)ᶜ
  have h : Subgroup.pi Set.univ H ≤ fixedBy U v := by
    rw [pi_le_iff]
    intro i
    refine map_le_iff_le_comap.mpr (AA_generated (hcard i) fun t ht hc => ?_)
    exact map_le_iff_le_comap.mp (hf i t ht hc)
  apply h
  refine (Subgroup.mem_pi _).mpr fun i _ => mem_AA.mpr ?_
  intro x hx
  exact mem_compl.mpr fun h => notMem_support.mpr (hg i x h) hx

end LogRank.AltTuple
