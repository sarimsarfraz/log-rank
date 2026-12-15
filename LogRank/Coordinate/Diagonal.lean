module
public import LogRank.Coordinate.Span

/-! Width under diagonal restriction and sums of unequal dimensions. -/
@[expose] public section
noncomputable section
namespace LogRank.Charts
open Finset Module Coordinate
open scoped Classical

variable {G H X ι κ τ : Type} [Group G] [Group H] [Fintype G]
  {d e : ℕ} {M : G → Matrix ι κ ℂ}

lemma Width.precomp (h : Width M d) (p : H →* G) :
    Width (M ∘ p) d := by
  obtain ⟨W,hw,hW⟩ := h
  refine ⟨W.map (pre p),?_,(Submodule.finrank_map_le _ _).trans hW⟩
  intro a i j
  refine ⟨_,hw (p a) i j,?_⟩
  ext x
  change M (p a * p x) i j = M (p (a*x)) i j
  rw [map_mul]

lemma Width.same_mul [Fintype κ] {N : G → Matrix κ τ ℂ}
    (hm : Width M d) (hn : Width N e) :
    Width (fun g => M g * N g) (d*e) :=
  (hm.mul hn).precomp ((MonoidHom.id G).prod (MonoidHom.id G))

omit [Fintype G] in
lemma Width.right [Fintype κ] (h : Width M d) (D : Matrix κ τ ℂ) :
    Width (fun g => M g * D) d := by
  obtain ⟨W,hw,hW⟩ := h
  exact ⟨W,hw.right D,hW⟩

omit [Fintype G] in
lemma Width.left [Fintype ι] (h : Width M d) (D : Matrix τ ι ℂ) :
    Width (fun g => D * M g) d := by
  obtain ⟨W,hw,hW⟩ := h
  exact ⟨W,hw.left D,hW⟩

/-- Each summand may have a different dimension budget. -/
lemma Width.sum (s : Finset X) (T : X → G → Matrix ι κ ℂ) (c : X → ℕ)
    (h : ∀ x ∈ s, Width (T x) (c x)) :
    Width (fun g => ∑ x ∈ s, T x g) (∑ x ∈ s, c x) := by
  have ht (x : s) : ∃ V : Space G, Within V (T x) ∧ finrank ℂ V ≤ c x :=
    h x x.property
  choose V hV hv using ht
  refine ⟨univ.sup V,?_,(sup_dim V univ).trans ?_⟩
  · intro a i j
    have he : (fun g => (∑ x ∈ s, T x (a*g)) i j) =
        ∑ x : s, (fun g => T x (a*g) i j) := by
      ext g
      rw [Matrix.sum_apply,Finset.sum_apply]
      exact (Finset.sum_attach s (fun x => T x (a*g) i j)).symm
    rw [he]
    exact Submodule.sum_mem _ fun x hx =>
      (Finset.le_sup (f := V) hx : V x ≤ univ.sup V) (hV x a i j)
  · exact (sum_le_sum fun x _ => hv x).trans_eq (Finset.sum_attach s c)

end LogRank.Charts
