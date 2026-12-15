module
public import LogRank.InverseProduct.Encoding

/-! Use a short idempotent orbit to avoid the rank inflation altogether. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise

variable {S : Type} [Semigroup S] [StarMul S] [IsInverse S] [Fintype S]


omit [IsInverse S] [Fintype S] in
theorem point_necessary {f : S → Bool} {C : ℕ} (h : Protocol (fun x y => f (x*y)) C) :
    PointBudget f C := by
  intro e c u w
  simpa only [mul_assoc] using h.precomp
    (fun g : MaxGroup e => u*g.val*c.val) (fun k : MaxGroup e => k.val*w)

def shifted (f : S → Bool) (u w : S) {e : Idem S} (g : MaxGroup e) : Bool :=
  f (u*g.val*w)

theorem shifted_rank (a : Bool → ℝ) (f : S → Bool) (u w : S) (e : Idem S) :
    (encoded a (shifted f u w (e := e))).rank ≤ (encoded a f).rank := by
  have hm : encoded a (shifted f u w (e := e)) = (encoded a f).submatrix
      (fun g : MaxGroup e => u*g.val) (fun h : MaxGroup e => h.val*w) := by
    ext g k
    simp only [encoded,Matrix.of_apply,shifted,MaxGroup.mul_val,
      Matrix.submatrix_apply,mul_assoc]
  rw [hm]
  exact Matrix.rank_submatrix_le _ _ _

omit [Fintype S] in
lemma push_factor {e : Idem S} (g : MaxGroup e) (c : Idem S) :
    g.val * c.val * star g.val * g.val = g.val * c.val := by
  rw [mul_assoc _ (star g.val),g.src,mul_assoc,c.comm,← mul_assoc,g.right]

theorem orbit_points (a : Bool → ℝ) (f : S → Bool) (b C : ℕ)
    (ho : ∀ e c : Idem S,
      (univ.image (fun g : MaxGroup e => g.val * c.val * star g.val)).card ≤ 2^b)
    (hb : ∀ (e : Idem S) (φ : MaxGroup e → Bool),
      (encoded a φ).rank ≤ (encoded a f).rank → Protocol (fun x y => φ (x*y)) C) :
    PointBudget f (C+b) := by
  intro e c u w
  let p (g : MaxGroup e) := g.val * c.val * star g.val
  let O := univ.image p
  let y (g : MaxGroup e) : O := ⟨p g,mem_image_of_mem _ (mem_univ _)⟩
  let n := Fintype.card O
  let t := Fintype.equivFin O
  let F (i : Fin n) (g h : MaxGroup e) := shifted f (u*(t.symm i).val) w (g*h)
  have hF (i) : Protocol (F i) C :=
    hb e (shifted f _ _) (shifted_rank a f _ _ e)
  have he (g h : MaxGroup e) : F (t (y g)) g h = f (u*g.val*c.val*h.val*w) := by
    simp only [F,Equiv.symm_apply_apply,y,p,shifted,MaxGroup.mul_val]
    rw [mul_assoc u,← mul_assoc _ g.val,push_factor]
    simp only [mul_assoc]
  have ht : Nat.clog 2 n ≤ b := Nat.clog_le_of_le_pow (by
    rw [show n = O.card from Fintype.card_coe O]
    exact ho e c)
  simpa only [he] using (Protocol.select (fun g => t (y g)) F hF).mono
    (Nat.add_le_add_left ht C)

theorem orbit_reduction (hp : PointReduction) : OrbitReduction := by
  intro a ha S _ _ _ _ f b C r ho hb
  exact encoded_points hp ha f (orbit_points a f b C ho hb)

theorem central_reduction (hr : OrbitReduction) : CentralReduction := by
  intro a ha S _ _ _ _ f C r hc hb
  apply hr a ha S f 0 C _ hb
  intro e c
  rw [pow_zero]
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨g,_,rfl⟩ := mem_image.mp hx
  obtain ⟨k,_,rfl⟩ := mem_image.mp hy
  rw [← hc,← hc c k.val,mul_assoc,mul_assoc,g.dst,k.dst]

end LogRank.InverseProduct
