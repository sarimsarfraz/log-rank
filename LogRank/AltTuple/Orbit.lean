module
public import LogRank.AltTuple.Family
public import LogRank.AltTuple.Pool

/-! Orthogonal translates of a vector with a maximal active family. -/
@[expose] public section
noncomputable section
namespace LogRank.AltTuple
open Equiv Equiv.Perm Finset
open scoped Classical Pointwise

open GroupEntropy Sections Interaction.Clifford Matrix Subgroup Real
open scoped Matrix ComplexOrder commutatorElement

variable {I : Type} {α : I → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

open AltProjective

variable [Fintype I] {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : URep (Product α) ι} {S : ∀ i, Finset (Finset (α i))} {v : ι → ℂ}

lemma MaxFamily.fixed_image (h : MaxFamily U S v) (g : Product α) {i : I} {t : Finset (α i)}
    (hc : t.card = 5) (ht : ∀ s ∈ S i, _root_.Disjoint t (g i • s)) :
    ∀ a ∈ piece α i t, U.mat a *ᵥ U.mat g *ᵥ v = U.mat g *ᵥ v := by
  intro a ha
  have ht' : ∀ s ∈ S i, _root_.Disjoint (g⁻¹ i • t) s := by
    intro s hs
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_smul_finset.mp hx
    apply Finset.disjoint_left.mp (ht s hs) hy
    exact mem_smul_finset.mpr ⟨_,hx',smul_inv_smul _ _⟩
  have h₀ := h.fixed_disjoint (by rwa [card_smul_finset]) ht'
  have he : U.mat (g⁻¹*a*(g⁻¹)⁻¹) *ᵥ v = v := h₀ (piece_conj _ ha)
  have hh := congrArg ((U.mat g).mulVec) he
  rw [mulVec_mulVec,← map_mul,inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
    map_mul,← mulVec_mulVec] at hh
  exact hh

lemma MaxFamily.separate (h : MaxFamily U S v) (g g' : Product α) {i : I}
    {s : Finset (α i)} (hs : s ∈ S i)
    (hd : ∀ t ∈ S i, _root_.Disjoint (g' i • s) (g i • t)) :
    star (U.mat g *ᵥ v) ⬝ᵥ U.mat g' *ᵥ v = 0 := by
  have ha := (h.active i s hs).translate g' (K := piece α i (g' i • s))
    (fun _ hg => piece_conj _ hg)
  exact ha.orthogonal (h.fixed_image g (by rw [card_smul_finset,h.card i s hs]) hd)

theorem MaxFamily.orbit (h : MaxFamily U S v) {r : ℕ}
    (hN : ∀ i, 5 * ((S i).card * r) ≤ Fintype.card (α i)) :
    r ^ count S ≤ Fintype.card ι := by
  have pool (i : I) :
      ∃ g : (S i → Fin r) → alternatingGroup (α i),
        ∀ f f' s t, (s,f s) ≠ (t,f' t) →
          _root_.Disjoint (g f • s.val) (g f' • t.val) := by
    refine place_blocks (fun s : S i => s.val) ?_ (fun s => h.card i _ s.2) (by decide) ?_
    · intro s t hst
      exact h.disjoint i s.2 t.2 (mt Subtype.ext hst)
    rw [Fintype.card_coe]
    exact hN i
  choose p hp using pool
  let G := fun f : (Σ i, S i) → Fin r => fun i => p i (fun s => f ⟨i,s⟩)
  let e := fun f => U.mat (G f) *ᵥ v
  have hh : ∀ f g, f ≠ g → star (e f) ⬝ᵥ e g = 0 := by
    intro f g hn
    obtain ⟨⟨i,s,hs⟩,hn⟩ := Function.ne_iff.mp hn
    refine h.separate (G f) (G g) hs (fun t ht => ?_)
    apply hp i (fun s => g ⟨i,s⟩) (fun t => f ⟨i,t⟩) ⟨s,hs⟩ ⟨t,ht⟩
    intro he
    have hst : s=t := congrArg (fun b : S i × Fin r => b.1.val) he
    subst t
    exact hn (congrArg Prod.snd he.symm)
  have he := independent_card e (fun f => mat_nonzero U h.ne (G f)) hh
  rwa [Fintype.card_fun,Fintype.card_fin,count_eq] at he

end LogRank.AltTuple
