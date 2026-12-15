module
public import LogRank.Park.Basic
public import LogRank.Heat.Asymmetric

/-! Quotient statistics and iterated pushforwards. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

section

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A) {f : A → B} {g : A → C}

lemma H_push_mono (h : ∀ x y, g x = g y → f x = f y) :
    (p.push f).H ≤ (p.push g).H := by
  obtain ⟨x,_⟩ := p.exists_pos
  let s (c : C) : A := if hc : ∃ a, g a = c then hc.choose else x
  have he : (f ∘ s) ∘ g = f := by
    ext a
    apply h
    have hc : ∃ y, g y = g a := ⟨a,rfl⟩
    change g (s (g a)) = g a
    unfold s
    rw [dite_eq_left hc]
    exact hc.choose_spec
  have hh := (p.push g).H_push_le (f ∘ s)
  rwa [push_comp,he] at hh

lemma H_push_eq (h : ∀ x y, f x = f y ↔ g x = g y) :
    (p.push f).H = (p.push g).H :=
  le_antisymm (H_push_mono p (fun x y => (h x y).mpr))
    (H_push_mono p (fun x y => (h x y).mp))

lemma push_id : p.push id = p := by
  apply ext_E
  intro f
  exact p.E_push _ _

lemma H_of_inj (h : Function.Injective f) : (p.push f).H = p.H :=
  (H_push_eq p (f := f) (g := id) (fun _ _ => h.eq_iff)).trans (by rw [push_id])

end

variable (p : Law G) {U V : AddSubgroup G}

lemma proj_mono (h : U ≤ V) : (proj V p).H ≤ (proj U p).H := by
  refine H_push_mono p (fun x y hxy => ?_)
  simp only [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_iff_sub_mem] at *
  exact h hxy

@[simp] lemma proj_bot : (proj ⊥ p).H = p.H := by
  apply H_of_inj
  intro x y h
  simpa only [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_iff_sub_mem,
    AddSubgroup.mem_bot,sub_eq_zero] using h

def pre (U : AddSubgroup G) (W : AddSubgroup (G ⧸ U)) :=
  W.comap (QuotientAddGroup.mk' U)

lemma proj_proj (U : AddSubgroup G) (W : AddSubgroup (G ⧸ U)) :
    (proj W (proj U p)).H = (proj (pre U W) p).H := by
  rw [proj,proj,push_comp,proj]
  apply H_push_eq
  intro x y
  change ((↑((QuotientAddGroup.mk' U) x) : (G ⧸ U) ⧸ W) = ↑((QuotientAddGroup.mk' U) y)) ↔
    ((↑x : G ⧸ pre U W) = ↑y)
  rw [QuotientAddGroup.eq_iff_sub_mem,QuotientAddGroup.eq_iff_sub_mem,← map_sub]
  rfl

end LogRank.Park
