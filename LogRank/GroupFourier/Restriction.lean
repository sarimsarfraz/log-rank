module

public import LogRank.GroupFourier.ImageIndex
public import LogRank.GroupFourier.Mixture
import Mathlib.Tactic.Group

/-!
# Translated restriction

Each restricted matrix coefficient has total weight at most its original
weight, and each of its active image sizes is at most the size of the
restricted image. Both translations are allowed independently.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

variable {A' : Type} [Fintype A'] {H : Subgroup G} (Q : Table H A')

def cut (H : Subgroup G) (u v : G) : (G → ℂ) →ₗ[ℂ] H → ℂ where
  toFun f x := f (u * x * v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype G] in
lemma cut_apply (H : Subgroup G) (u v : G) (f : G → ℂ) (x : H) :
    cut H u v f x = f (u * x * v) := rfl

def cutVec (H : Subgroup G) (u v : G) (a : A) (x : H) : P.Space a :=
  P.feat a (u * x * v)

lemma cut_component (u v : G) (a : A) (f : G → ℂ) :
    cut H u v (P.component a f) = readout (P.cutVec H u v a) (P.hat a f) := rfl

lemma cut_gram (u v : G) (a : A) :
    Q.HasGram (P.cutVec H u v a) (Q.mixture ((P.rep a).restrict H)) := by
  apply Q.gram_of_rep
  intro g t
  rw [cutVec,cutVec,feat_inner,theta,Fintype.card_fin]
  have he : u * (g:G) * v * (u * (t:G) * v)⁻¹ = u * ((g:G) * (t:G)⁻¹) * u⁻¹ := by group
  rw [he, chi, URep.chi_conj]
  rfl

theorem magnitude_cut_component (f : G → ℂ) (u v : G) (a : A) :
    Q.magnitude (cut H u v (P.component a f)) ≤ P.weight f a := by
  have : Nonempty (Fin (P.dim a)) := ⟨⟨0,P.pos a⟩⟩
  exact (P.cut_gram Q u v a).contract (Q.mixture_law _) _

theorem imageSize_cut_component {f : G → ℂ} {u v : G} {a : A} {b : A'}
    (hb : b ∈ Q.active (cut H u v (P.component a f))) :
    Q.imageSize b ≤ ((P.rep a).restrict H).ker.index := by
  refine (P.cut_gram Q u v a).image_le ((P.rep a).restrict H) ?_ hb
  intro g hg
  rw [cutVec,cutVec,feat_eq_iff]
  simp only [URep.restrict_mat] at hg
  simp only [map_mul, hg,Subgroup.coe_one,map_one]

theorem decomposition (f : G → ℂ) : ∑ a ∈ P.active f, P.component a f = f := by
  rw [active,sum_filter_of_ne]
  · funext g
    rw [Finset.sum_apply,sum_component]
  intro a _ hh h
  apply hh
  rw [component_apply,h,map_zero]

lemma active_of_sum {I : Type} (s : Finset I) (t : I → G → ℂ)
    {a : A} (ha : a ∈ P.active (∑ i ∈ s, t i)) : ∃ i ∈ s, a ∈ P.active (t i) := by
  by_contra! hn
  apply (P.mem_active _ _).mp ha
  rw [map_sum]
  exact sum_eq_zero fun i hi => by simpa using hn i hi

theorem magnitude_cut (f : G → ℂ) (u v : G) :
    Q.magnitude (cut H u v f) ≤ P.magnitude f := by
  conv_lhs => rw [← P.decomposition f,map_sum]
  exact (Q.magnitude_sum_le _ _).trans ((sum_le_sum fun a _ =>
    P.magnitude_cut_component Q f u v a).trans_eq (P.magnitude_active f).symm)

lemma imageSize_pos (a : A) : 0 < P.imageSize a := by
  rw [P.imageSize_eq]
  exact Subgroup.index_pos

lemma image_cut_le {f : G → ℂ} {u v : G} {b : A'}
    (hb : b ∈ Q.active (cut H u v f)) :
    ∃ a ∈ P.active f, Q.imageSize b ≤ P.imageSize a := by
  rw [← P.decomposition f,map_sum] at hb
  obtain ⟨a,ha,h⟩ := Q.active_of_sum _ _ hb
  refine ⟨a,ha,?_⟩
  rw [P.imageSize_eq]
  exact (P.imageSize_cut_component Q h).trans ((P.rep a).index_restrict_le H)

theorem images_cut {f : G → ℂ} (u v : G) {B : ℝ} (h : P.SmallImages (P.active f) B) :
    Q.SmallImages (Q.active (cut H u v f)) B := by
  intro b hb
  obtain ⟨a,ha,he⟩ := P.image_cut_le Q hb
  exact (bits_mono (Q.imageSize_pos b) he).trans (h a ha)

end LogRank.GroupEntropy.Table
