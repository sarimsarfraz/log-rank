module

public import LogRank.GroupEntropy.Images
public import LogRank.GroupEntropy.TableFusion

/-!
# Independent images force exact tensor products

If a retains its full image on a subgroup D in the kernel of x,
then x ⊗ a has character norm one and has only a single constituent.
At an overlap of two such products, restricting to the common kernel
recovers the other factors. Cancellation on the larger subgroup uses
the full image to move each element within its D-coset to one on which
the common character is nonzero.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy.Table

open Entropy Entropy.Law Finset
open scoped Matrix ComplexConjugate Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

theorem energy_one (a : A) :
    ∑ g, P.chi a g * conj (P.chi a g) = (Fintype.card G : ℂ) := by
  simpa [chi] using P.orth a a

variable {D H : Subgroup G} {x y a b z : A}

theorem full_energy (ha : (P.rep a).Full D) :
    ∑ h : D, P.chi a h * conj (P.chi a h) = (Fintype.card D : ℂ) :=
  ha.calibrate (fun z => z * conj z) (P.energy_one a)

theorem full_tensor (hx : D ≤ (P.rep x).ker) (ha : (P.rep a).Full D)
    (hz : 0 < P.transition x a z) :
    ∀ g : G, P.chi x g * P.chi a g = P.chi z g := by
  let U := (P.rep x).tensor (P.rep a)
  have h : ∑ g, U.chi g * conj (U.chi g) = (Fintype.card G : ℂ) := by
    let w := fun g => P.chi x g * conj (P.chi x g)
    have hw (g h : G) (hh : h ∈ D) : w (g*h) = w g := by
      have he := ((P.rep x).mem_ker h).mp (hx hh)
      simp only [w,chi,URep.chi,map_mul,he,Matrix.mul_one]
    calc
      _ = ∑ g, w g * (P.chi a g * conj (P.chi a g)) := by
        refine sum_congr rfl fun g _ => ?_
        simp only [U,URep.chi_tensor,w,chi,map_mul]
        ring
      _ = ∑ g, w g := ha.average (fun z => z * conj z) (P.energy_one a) w hw
      _ = _ := P.energy_one x
  have hm : 0 < P.multiplicity U z := (P.transition_pos x a z).mp hz
  intro g
  exact (URep.chi_tensor _ _ _).symm.trans (congrFun (P.constituent U h hm) g)

theorem full_extend (hD : D ≤ H) (hk : D ≤ (P.rep x).ker) (hx : (P.rep x).Full H)
    (ha : (P.rep a).Full D) (hz : 0 < P.transition x a z) : (P.rep z).Full H := by
  intro g
  obtain ⟨h,hh,he⟩ := hx g
  obtain ⟨k,hk',he'⟩ := ha (h⁻¹*g)
  refine ⟨h*k,H.mul_mem hh (hD hk'),?_⟩
  have hkx := ((P.rep x).mem_ker k).mp (hk hk')
  have ex : (P.rep x).mat (h*k) = (P.rep x).mat g := by
    rw [map_mul,hkx,Matrix.mul_one,he]
  have ea : (P.rep a).mat (h*k) = (P.rep a).mat g := by
    rw [map_mul,he',← map_mul,mul_inv_cancel_left]
  have hx' := ((P.rep x).chi_eq_mat_iff (h*k) g).mpr ex
  have ha' := ((P.rep a).chi_eq_mat_iff (h*k) g).mpr ea
  apply ((P.rep z).chi_eq_mat_iff _ _).mp
  change P.chi z ((h*k)⁻¹*g) = P.chi z 1
  rw [← P.full_tensor hk ha hz,← P.full_tensor hk ha hz 1]
  exact congrArg₂ (· * ·) hx' ha'

theorem full_scaled (hx : D ≤ (P.rep x).ker) (hy : D ≤ (P.rep y).ker)
    (ha : (P.rep a).Full D) (hb : (P.rep b).Full D)
    (hxz : 0 < P.transition x a z) (hyz : 0 < P.transition y b z) (g : G) (hg : g ∈ D) :
    P.dim x * P.chi a g = P.dim y * P.chi b g := by
  have h := (P.full_tensor hx ha hxz g).trans (P.full_tensor hy hb hyz g).symm
  have he (v : A) (hv : D ≤ (P.rep v).ker) : P.chi v g = P.dim v := by
    rw [← P.chi_one]
    exact ((P.rep v).chi_id_iff g).mpr (((P.rep v).mem_ker g).mp (hv hg))
  rwa [he x hx,he y hy] at h

theorem full_scale_energy (x : A) (ha : (P.rep a).Full D) :
    ∑ h : D, (P.dim x * P.chi a h) * conj (P.dim x * P.chi a h) =
      (P.dim x : ℂ)^2 * Fintype.card D := by
  rw [← P.full_energy ha,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [map_mul,map_natCast]; ring

theorem full_dim_eq (hx : D ≤ (P.rep x).ker) (hy : D ≤ (P.rep y).ker)
    (ha : (P.rep a).Full D) (hb : (P.rep b).Full D)
    (hxz : 0 < P.transition x a z) (hyz : 0 < P.transition y b z) :
    P.dim x = P.dim y := by
  have he : (P.dim x : ℂ)^2 * Fintype.card D = (P.dim y : ℂ)^2 * Fintype.card D := by
    rw [← P.full_scale_energy x ha,← P.full_scale_energy y hb]
    exact sum_congr rfl fun h _ => by
      rw [P.full_scaled hx hy ha hb hxz hyz h h.property]
  have h : P.dim x ^ 2 = P.dim y ^ 2 := by
    exact_mod_cast (mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) he)
  nlinarith

theorem full_recover (hD : D ≤ H) (hx : D ≤ (P.rep x).ker) (hy : D ≤ (P.rep y).ker)
    (ha : (P.rep a).Full D) (hb : (P.rep b).Full D)
    (hxz : 0 < P.transition x a z) (hyz : 0 < P.transition y b z) :
    (∀ g ∈ D, P.chi a g = P.chi b g) ∧
    ((∀ g ∈ H, P.chi a g = P.chi b g) → ∀ g ∈ H, P.chi x g = P.chi y g) := by
  constructor
  · intro g hg
    have hh := P.full_scaled hx hy ha hb hxz hyz g hg
    rw [P.full_dim_eq hx hy ha hb hxz hyz] at hh
    exact mul_left_cancel₀ (P.dim_ne y) hh
  intro he g hg
  obtain ⟨h,hh,he'⟩ := ha g
  have ha' : P.chi a (h⁻¹*g) ≠ 0 := by
    have h₁ := ((P.rep a).chi_eq_mat_iff _ _).mpr he'
    change P.chi a (h⁻¹*g) = P.chi a 1 at h₁
    rw [h₁,chi_one]
    exact P.dim_ne a
  have e (v : A) (hv : D ≤ (P.rep v).ker) : P.chi v (h⁻¹*g) = P.chi v g := by
    have hk := ((P.rep v).mem_ker h⁻¹).mp (hv (D.inv_mem hh))
    simp only [chi,URep.chi,map_mul,hk,Matrix.one_mul]
  have h := (P.full_tensor hx ha hxz (h⁻¹*g)).trans (P.full_tensor hy hb hyz (h⁻¹*g)).symm
  rw [e x hx,e y hy,← he _ (H.mul_mem (H.inv_mem (hD hh)) hg)] at h
  exact mul_right_cancel₀ ha' h

end LogRank.GroupEntropy.Table
