module
public import LogRank.Stretched.Exchange

/-! A common coarse list for every output observed with one input erased. -/
@[expose] public section
noncomputable section
namespace LogRank.Stretched
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

def neighbors (η : Law G) (L : ℝ) (i : I) : (I → G) → Finset G :=
  pages η L i (univ.erase i)

theorem neighbors_eq (η : Law G) (L : ℝ) (i : I) (x y : I → G)
    (h : ∀ k, k ≠ i → x k = y k) :
    neighbors η L i x = neighbors η L i y := by
  have he : (fun k : ↥(univ.erase i) => x k) = (fun k : ↥(univ.erase i) => y k) :=
    funext fun k => h k (mem_erase.mp k.property).1
  rw [neighbors,pages,pages,he]

theorem neighbors_card (η : Law G) (L : ℝ) (i : I) (x : I → G) :
    ((neighbors η L i x).card : ℝ) ≤ exp L := choices_card _ _ _ _ _

theorem neighbors_miss (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : WeakBound η K d) (i j : I) :
    (Rows.draw η I).prob (fun t =>
      i ∉ Rows.J η K t.1 (t.2 j) ∧ t.2 j ∉ neighbors η L i t.1) ≤ 2 * exp (-L/2) := by
  let P (x : I → G) (a : G) := i ∉ Rows.J η K x a ∧ a ∉ neighbors η L i x
  have he : (Rows.draw η I).prob (fun t => P t.1 (t.2 j)) =
      (Rows.draw η I).prob (fun t => P t.1 (t.2 i)) := by
    let mark (p : Prop) : ℝ := if p then 1 else 0
    let f (x : I → G) (a : G) : ℝ := mark (P x a)
    rw [prob_E,prob_E]
    exact (Rows.E_p η j f).trans (Rows.E_p η i f).symm
  refine le_trans he.le ?_
  refine le_trans ?_ (tail_view h (Rows.coupling η I) hs hb le_rfl
    (by linarith only [h.L1]) (univ.erase i) i)
  refine prob_mono_on _ fun t ht hx => ⟨?_,?_⟩
  · intro k hk
    have he' : k = i := by simpa using hk
    subst k
    exact (erase_weak (erase_law η I) K i i ht).mpr hx.1
  exact lt_of_not_ge (mt (mem_choices (Rows.draw η I) (view Prod.fst (univ.erase i))
    (fun y => y.2 i) L t (t.2 i)).mpr hx.2)

end LogRank.Stretched
