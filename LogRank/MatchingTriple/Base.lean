module

public import LogRank.Matching.Spec

/-!
# Perfect matching rank under removal of unused edges
-/

@[expose] public section
noncomputable section
namespace LogRank.Matching
open Finset Module
open scoped Classical

variable {V E V' E' : Type}

namespace Triple

variable {G : Network V E} {P Q A : Finset E} {M : Fin 3 → Finset E}

def palette (M : Fin 3 → Finset E) := univ.biUnion M

lemma palette_iff {e : E} : e ∈ palette M ↔ ∃ i, e ∈ M i := by
  simp [palette]

lemma used (M : Fin 3 → Finset E) (i : Fin 3) : M i ⊆ palette M :=
  fun _ he => palette_iff.mpr ⟨i,he⟩

/-- Restrict a matching to a chosen subset of its edge labels. -/
def pull (Q A : Finset E) : Finset Q := univ.filter fun e => e.val ∈ A

lemma mem_pull {e : Q} : e ∈ pull Q A ↔ e.val ∈ A := by simp [pull]

lemma pull_palette (Q : Finset E) (M : Fin 3 → Finset E) :
    palette (fun i => pull Q (M i)) = pull Q (palette M) := by
  ext e
  simp only [palette_iff,mem_pull]

lemma pull_image (A : Finset Q) : pull Q (A.image Subtype.val) = A := by
  ext e
  rw [mem_pull]
  exact ⟨fun h => by
    obtain ⟨r,hr,he⟩ := mem_image.mp h
    exact Subtype.val_injective he ▸ hr,mem_image_of_mem _⟩

lemma image_sub (A : Finset Q) : A.image Subtype.val ⊆ Q := by
  intro e he
  obtain ⟨r,_,rfl⟩ := mem_image.mp he
  exact r.property

lemma other {e : E} {v : V} (hv : v ∈ G.ends e) :
    ∃ w, v ≠ w ∧ G.ends e = {v,w} := by
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp (G.two e)
  rw [he] at hv
  rcases mem_insert.mp hv with rfl|hv
  · exact ⟨y,hxy,he⟩
  obtain rfl := mem_singleton.mp hv
  exact ⟨x,hxy.symm,he.trans (pair_comm ..)⟩

variable [Fintype E]

lemma incident_iff {v : V} {e : E} : e ∈ incident G v ↔ v ∈ G.ends e := by
  simp [incident]

lemma at_most_one (h : IsPerfect G A) {e e' : E} {v : V}
    (he : e ∈ A) (he' : e' ∈ A) (hv : v ∈ G.ends e) (hv' : v ∈ G.ends e') :
    e = e' := card_le_one.mp (h v).le e (mem_inter.mpr ⟨he,incident_iff.mpr hv⟩)
      e' (mem_inter.mpr ⟨he',incident_iff.mpr hv'⟩)

lemma disjoint_of_ne (h : IsPerfect G A) {e e' : E}
    (he : e ∈ A) (he' : e' ∈ A) (hn : e ≠ e') : Disjoint (G.ends e) (G.ends e') :=
  disjoint_left.mpr fun _ hv hv' => hn (at_most_one h he he' hv hv')

/-- The projected incidence vectors contain all reduced matchings.
Thus the rank of their span cannot increase. -/
theorem rank_le (G : Network V E) (Q : Finset E) (H : Network V' Q)
    (h : ∀ A, IsPerfect H A → ∃ B, IsPerfect G B ∧ pull Q B = A) : rank H ≤ rank G := by
  let L : (E → ℝ) →ₗ[ℝ] (Q → ℝ) := {
    toFun := fun v e => v e.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine le_trans ?_ (Submodule.finrank_map_le L (Submodule.span ℝ (points G)))
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨A,hA,rfl⟩
  obtain ⟨B,hB,rfl⟩ := h A hA
  refine Submodule.mem_map.mpr ⟨vec B,Submodule.subset_span ⟨B,hB,rfl⟩,?_⟩
  funext e
  change vec B e.val = _
  simp [vec,mem_pull]

/-- Discard edges unused by all three colors. -/
def sub (G : Network V E) (Q : Finset E) : Network V Q where
  ends e := G.ends e.val
  two e := G.two e.val

def count (G : Network V E) (A : Finset E) (v : V) := (A ∩ incident G v).card

lemma sub_card (G : Network V E) (Q : Finset E) (v : V) (ha : A ⊆ Q) :
    count (sub G Q) (pull Q A) v = count G A v := by
  unfold count
  rw [← card_image_of_injective _ (Subtype.val_injective (p := (· ∈ Q)))]
  congr 1
  ext e
  constructor
  · intro he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    simpa [mem_pull,incident_iff,sub] using hr
  intro he
  refine mem_image.mpr ⟨⟨e,ha (mem_inter.mp he).1⟩,?_,rfl⟩
  simpa [mem_pull,incident_iff,sub] using he

lemma sub_rank (G : Network V E) (Q : Finset E) : rank (sub G Q) ≤ rank G := by
  refine rank_le G Q _ fun A hA => ⟨A.image Subtype.val,?_,pull_image A⟩
  intro v
  change count G _ v = 1
  rw [← sub_card G Q _ (image_sub A),pull_image]
  exact hA v

lemma all [Fintype V] (hc : CubicBound) (hm : ∀ i, IsPerfect G (M i))
    (hr : ∀ v, v ∈ rainbow G M) :
    (rainbow G M).card ≤ 20 * rank G := by
  let P := palette M
  let H := sub G P
  have hp : Cubic H := by
    refine ⟨?_,fun i => pull P (M i),?_,?_⟩
    · intro v
      have hv : count G P v = 3 := (mem_filter.mp (hr v)).2
      rw [← sub_card G P v Subset.rfl] at hv
      have he : pull P P = univ := eq_univ_of_forall fun e => mem_pull.mpr e.property
      rw [he] at hv
      unfold count at hv
      simp only [univ_inter] at hv
      exact hv
    · intro i v
      change count (sub G P) (pull P (M i)) v = 1
      rw [sub_card G P _ (used M i)]
      exact hm i v
    · intro e
      obtain ⟨i,hi⟩ := palette_iff.mp (show e.val ∈ palette M from e.property)
      exact ⟨i,mem_pull.mpr hi⟩
  exact (card_le_univ _).trans ((hc H hp).trans (Nat.mul_le_mul_left 20 (sub_rank G P)))

#print axioms rank_le
#print axioms all

end Triple

end LogRank.Matching
