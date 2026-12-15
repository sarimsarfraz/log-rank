module
public import LogRank.AltProjective.Basic
public import LogRank.Chief.Residual
public import LogRank.Coordinate.Observe

/-! The perfect residual above the pointwise stabilizer of a set of marks. -/
@[expose] public section
noncomputable section
namespace LogRank.AltChart
open AltProjective Chief Coordinate Finset Subgroup Equiv
open scoped Classical Pointwise commutatorElement

variable {I α T G H : Type} [Fintype α] [DecidableEq α] [Group T] [Group G] [Group H]

abbrev Alt (I α : Type) [Fintype α] [DecidableEq α] := I → alternatingGroup α

abbrev Marks (I α : Type) := I → Finset α

def move (g : Alt I α) (S : Marks I α) : Marks I α := fun i => g i • S i

def fixed (S : Marks I α) : Subgroup (Alt I α) :=
  Subgroup.pi Set.univ fun i => AA (S i)ᶜ

lemma mem_fixed {S : Marks I α} {g : Alt I α} :
    g ∈ fixed S ↔ ∀ i x, x ∈ S i → (g i : Perm α) x = x := by
  constructor
  · intro h i x hx
    apply Perm.notMem_support.mp
    intro hs
    exact mem_compl.mp (mem_AA.mp (h i (Set.mem_univ i)) hs) hx
  intro h i _
  refine mem_AA.mpr fun x hx => mem_compl.mpr fun h' => ?_
  exact Perm.mem_support.mp hx (h i x h')

lemma fixes {S : Marks I α} {g h : Alt I α} (hf : g⁻¹*h ∈ fixed S) :
    ∀ i x, x ∈ S i → (g i : Perm α) x = (h i : Perm α) x := by
  intro i x hx
  have he := mem_fixed.mp hf i x hx
  change (g i : Perm α)⁻¹ ((h i : Perm α) x) = x at he
  exact ((g i : Perm α).symm_apply_eq.mp he).symm

lemma move_equal {S : Marks I α} {g h : Alt I α} (hf : g⁻¹*h ∈ fixed S) :
    move g S = move h S := by
  funext i
  ext x
  simp only [move,mem_smul_finset]
  exact exists_congr fun y => and_congr_right fun hy => by
    change (g i : Perm α) y = x ↔ (h i : Perm α) y = x
    rw [fixes hf i y hy]

def away (p : T →* Alt I α) (S : Marks I α) := residual ((fixed S).comap p)

variable {p : T →* Alt I α} {S : Marks I α}

lemma away_fixed {t : T} (ht : t ∈ away p S) : p t ∈ fixed S :=
  mem_comap.mp (residual_le ((fixed S).comap p) ht)

lemma away_move {u v : T} (h : u⁻¹*v ∈ away p S) :
    move (p u) S = move (p v) S := by
  apply move_equal
  simpa only [map_mul,map_inv] using away_fixed h

lemma conj_back (p : T →* Alt I α) (S : Marks I α) (d : T) :
    (away p (move (p d) S)).map (MulAut.conj d⁻¹).toMonoidHom ≤ away p S := by
  unfold away
  rw [residual_conj]
  apply residual_mono
  rintro _ ⟨g,hg,rfl⟩
  rw [mem_comap,mem_fixed]
  intro i x hx
  have he := mem_fixed.mp (mem_comap.mp hg) i ((p d i:Perm α) x)
    (mem_smul_finset.mpr ⟨x,hx,rfl⟩)
  change (p (d⁻¹ * g * (d⁻¹)⁻¹) i:Perm α) x = x
  rw [inv_inv,map_mul,map_mul,map_inv]
  change (p d i:Perm α)⁻¹ ((p g i:Perm α) ((p d i:Perm α) x)) = x
  rw [he]
  exact (p d i:Perm α).symm_apply_apply x

lemma compose {a b u v : T} (h₁ : u⁻¹*a ∈ away p (move (p v) S))
    (h₂ : v⁻¹*b ∈ away p S) : (u*v)⁻¹*(a*b) ∈ away p S := by
  have h := conj_back p S v (mem_map_of_mem (MulAut.conj v⁻¹).toMonoidHom h₁)
  change v⁻¹*(u⁻¹*a)*(v⁻¹)⁻¹ ∈ away p S at h
  have he := (away p S).mul_mem h h₂
  simpa only [inv_inv,mul_assoc,mul_inv_cancel_left,mul_inv_rev] using he

end LogRank.AltChart
