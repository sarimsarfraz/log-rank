module
public import LogRank.Sections.Double

/-! Which commuting subgroups are detected by an irreducible representation? -/
@[expose] public section
noncomputable section
namespace LogRank.Sections
open Subgroup Finset Real
open scoped Classical commutatorElement

variable {G H Q : Type} [Group G] [Group H] [Group Q] {B : ℝ}

open GroupEntropy Module
open scoped Matrix ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : URep G ι}
  {X Y Z P D R : Matrix ι ι ℂ}

variable {p : G →* Q} {L K : Subgroup Q} {s t : Finset (Subgroup Q)}

lemma mat_congr (hk : p.ker ≤ U.ker) {x y : G} (he : p x = p y) :
    U.mat x = U.mat y := by
  rw [← U.chi_eq_mat_iff,U.chi_id_iff,← U.mem_ker]
  apply hk
  rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]

lemma mat_comm (hk : p.ker ≤ U.ker) {x y : G} (he : p x * p y = p y * p x) :
    U.mat x * U.mat y = U.mat y * U.mat x := by
  rw [← map_mul,← map_mul]
  apply mat_congr hk
  rw [map_mul,map_mul,he]

def Visible (p : G →* Q) (U : URep G ι) (L : Subgroup Q) : Prop := ¬ L.comap p ≤ U.ker

lemma Visible.pair (h : Visible p U L) (hk : p.ker ≤ U.ker) (hl : L ≤ p.range)
    (hp : ⁅L,L⁆ = L) :
    ∃ x ∈ L.comap p, ∃ y ∈ L.comap p, U.mat x * U.mat y ≠ U.mat y * U.mat x := by
  by_contra! he
  apply h
  have hL : L ≤ U.ker.map p := by
    rw [← hp,commutator_le]
    intro x hx y hy
    obtain ⟨x,rfl⟩ := hl hx
    obtain ⟨y,rfl⟩ := hl hy
    refine ⟨⁅x,y⁆,?_,map_commutatorElement _ _ _⟩
    rw [SetLike.mem_coe,U.mem_ker,commutatorElement_def,map_mul,map_mul,map_mul,he x hx y hy,
      ← map_mul,← map_mul,← map_mul,mul_inv_cancel_right,mul_inv_cancel,map_one]
  exact (comap_mono hL).trans (comap_map_eq_self hk).le

lemma split_of_range (hk : p.ker ≤ U.ker) (hc : Commutes s)
    (hp : p.range = Joined s) (hl : L ∈ s) : Split U (L.comap p) := by
  let t := s.erase L
  have hL : L ≤ p.range := hp.symm ▸ le_joined hl
  have ht : Joined t ≤ centralizer L :=
    hc.outside (erase_subset _ _) hl (notMem_erase _ _)
  have hsup : p.range = Joined t ⊔ L := by
    rw [hp,sup_comm]
    simpa only [Joined,t,Finset.sup_insert,id_eq] using congrArg Joined (insert_erase hl).symm
  intro g
  obtain ⟨z,hz,y,hy,he⟩ := mem_sup ht (show p g ∈ Joined t ⊔ L from
    by rw [← hsup]; exact ⟨g,rfl⟩)
  obtain ⟨a,rfl⟩ := hL hy
  refine ⟨a,hy,U.mat (g*a⁻¹),?_,by rw [← map_mul,inv_mul_cancel_right]⟩
  apply mem_end.mpr
  intro x hx
  apply mat_comm hk
  rw [map_mul,map_inv,← he,mul_inv_cancel_right]
  exact mem_centralizer_iff.mp (ht hz) _ hx

def commonEnd (p : G →* Q) (U : URep G ι) (t : Finset (Subgroup Q)) :
    Submodule ℂ (Matrix ι ι ℂ) := ⨅ K ∈ t, EndOn U (K.comap p)

lemma mem_common :
    R ∈ commonEnd p U t ↔ ∀ K ∈ t, ∀ x ∈ K.comap p, U.mat x * R = R * U.mat x := by
  simp only [commonEnd,Submodule.mem_iInf,mem_end]

lemma end_le (ht : t ⊆ s) : commonEnd p U s ≤ commonEnd p U t :=
  fun _ hr => mem_common.mpr fun K hK => mem_common.mp hr K (ht hK)

lemma end_positive [Nonempty ι] : 1 ≤ finrank ℂ (commonEnd p U t) := by
  have hm : (1 : Matrix ι ι ℂ) ∈ commonEnd p U t :=
    mem_common.mpr fun _ _ _ _ => by rw [Matrix.mul_one,Matrix.one_mul]
  refine Nat.one_le_iff_ne_zero.mpr fun he => ?_
  exact one_ne_zero ((Submodule.eq_bot_iff _).mp (Submodule.finrank_eq_zero.mp he) _ hm)

lemma end_close (hk : p.ker ≤ U.ker) (hc : Commutes s) (ht : t ⊆ s) (hl : L ∈ s)
    (hn : L ∉ t) {x : G} (hx : x ∈ L.comap p) (hr : R ∈ commonEnd p U t) :
    U.mat x * R ∈ commonEnd p U t := by
  refine mem_common.mpr fun K hK y hy => ?_
  have hcomm := hc K (ht hK) L hl (fun e => hn (e ▸ hK))
  have hh := mat_comm hk (x := x) (y := y) (mem_centralizer_iff.mp (hcomm hy) _ hx)
  rw [← Matrix.mul_assoc,← hh,Matrix.mul_assoc,mem_common.mp hr K hK y hy,Matrix.mul_assoc]

end LogRank.Sections
