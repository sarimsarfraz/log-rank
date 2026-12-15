module
public import LogRank.Charts.Tensor
public import LogRank.GroupEntropy.Unitary

/-! Translation spaces of rectangular matrices of functions. -/
@[expose] public section
noncomputable section
namespace LogRank.Charts
open Finset Matrix Module
open scoped Classical

variable {X Y G H ι κ τ : Type}

def entries (M : X → Matrix ι κ ℂ) : Space X :=
  Submodule.span ℂ (Set.range fun p : ι × κ => fun x => M x p.1 p.2)

lemma entry (M : X → Matrix ι κ ℂ) (i : ι) (j : κ) :
    (fun x => M x i j) ∈ entries M :=
  Submodule.subset_span ⟨(i,j),rfl⟩

lemma entries_le {M : X → Matrix ι κ ℂ} {W : Space X}
    (h : ∀ i j, (fun x => M x i j) ∈ W) : entries M ≤ W := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p,rfl⟩
  exact h p.1 p.2

lemma entries_dim [Fintype ι] [Fintype κ] (M : X → Matrix ι κ ℂ) :
    finrank ℂ (entries M) ≤ Fintype.card ι * Fintype.card κ :=
  (finrank_range_le_card _ (R := ℂ)).trans (Fintype.card_prod _ _).le

lemma compose {M : X → Matrix ι κ ℂ} {u : X → ℂ} (hu : u ∈ entries M) (a : Y → X) :
    (u ∘ a) ∈ entries (M ∘ a) := by
  induction hu using Submodule.span_induction with
  | mem _ hp =>
    rcases hp with ⟨p,rfl⟩
    exact entry (M ∘ a) p.1 p.2
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => exact Submodule.add_mem _ hi hj
  | smul r _ _ hi => exact Submodule.smul_mem _ r hi

variable [Group G] [Group H]

/-- The entries of all left translates lie in a single space W. -/
def Within (W : Space G) (M : G → Matrix ι κ ℂ) : Prop :=
  ∀ (a : G) (i : ι) (j : κ), (fun x => M (a*x) i j) ∈ W

def Width (M : G → Matrix ι κ ℂ) (d : ℕ) : Prop :=
  ∃ W : Space G, Within W M ∧ finrank ℂ W ≤ d

lemma Within.left [Fintype ι] {W : Space G} {M : G → Matrix ι κ ℂ}
    (h : Within W M) (D : Matrix τ ι ℂ) : Within W (fun g => D * M g) := by
  intro a i j
  have he : (fun x => (D * M (a*x)) i j) =
      ∑ k, D i k • (fun x => M (a*x) k j) := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
  rw [he]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h a k j)

lemma Within.right [Fintype κ] {W : Space G} {M : G → Matrix ι κ ℂ}
    (h : Within W M) (D : Matrix κ τ ℂ) : Within W (fun g => M g * D) := by
  intro a i j
  have he : (fun x => (M (a*x) * D) i j) =
      ∑ k, D k j • (fun x => M (a*x) i k) := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h a i k)

lemma Within.mul [Fintype κ] [Fintype G] [Fintype H]
    {U : Space G} {V : Space H} {M : G → Matrix ι κ ℂ} {N : H → Matrix κ τ ℂ}
    (hm : Within U M) (hn : Within V N) :
    Within (tensor U V) (fun z => M z.1 * N z.2) := by
  intro a i j
  have he : (fun z : G × H => (M ((a*z).1) * N ((a*z).2)) i j) =
      ∑ k, outer (fun x => M (a.1*x) i k) (fun y => N (a.2*y) k j) := by
    ext z
    simp only [Finset.sum_apply, outer, Matrix.mul_apply, Prod.fst_mul, Prod.snd_mul]
  rw [he]
  exact Submodule.sum_mem _ fun k _ => tensor_mem (hm a.1 i k) (hn a.2 k j)

lemma Width.mul [Fintype κ] [Fintype G] [Fintype H]
    {M : G → Matrix ι κ ℂ} {N : H → Matrix κ τ ℂ} {d e : ℕ}
    (hm : Width M d) (hn : Width N e) :
    Width (fun z : G × H => M z.1 * N z.2) (d*e) := by
  obtain ⟨U,hu,hU⟩ := hm
  obtain ⟨V,hv,hV⟩ := hn
  exact ⟨_,hu.mul hv,(tensor_dim _ _).trans (Nat.mul_le_mul hU hV)⟩

end LogRank.Charts
