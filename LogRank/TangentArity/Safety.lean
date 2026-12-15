module
public import LogRank.TangentArity.Extract

/-! Retaining a specified singleton as the first coordinate of an output factor. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


open Prune ScaleTransfer.Coord

variable {A I B X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype B] [Fintype X] {μ : Law X} {u : Signal μ I} {t : ℕ}
  {S : Finset A} {F : Matrix (A → I) I ℝ}
  {g : Words I S → Fin t → I × B} {y : Words I Sᶜ → ℝ}
  {i : Fin t} {j : A}

abbrev Rem (Y : Type) {D : Type} (i : D) := Rest i → Y

def record (S : Finset A) (g : Words I S → Fin t → I × B) (i : Fin t) (a : A → I) :
    B × Rem (I × B) i × Words I Sᶜ :=
  let x := (cutWords I S) a
  ((g x.1 i).2,(fun l => g x.1 l.val),x.2)

def Safe (S : Finset A) (g : Words I S → Fin t → I × B) (i : Fin t) (j : A) : Prop :=
  (∀ a, (g ((cutWords I S) a).1 i).1 = a j) ∧
    (∀ a b : A → I, (∀ l, l ≠ j → a l = b l) → record S g i a = record S g i b)

omit [Fintype I] [DecidableEq I] [Fintype B] in
lemma Safe.det (h : Safe S g i j) (hg : Function.Injective g)
    {a b : A → I} (he : a j = b j) (hr : record S g i a = record S g i b) : a = b := by
  apply (cutWords I S).injective
  refine Prod.ext (hg ?_) (congrArg (fun p => p.2.2) hr)
  funext l
  by_cases hl : l = i
  · subst l
    exact Prod.ext (by rw [h.1,h.1,he]) (congrArg Prod.fst hr)
  exact congrFun (congrArg (fun p => p.2.1) hr) ⟨l,hl⟩

omit [Fintype I] [DecidableEq I] [Fintype B] in
lemma Safe.rest (h : Safe S g i j) (hg : Function.Injective g) (u₀ : I) :
    ∃ r : Rem I j → B × Rem (I × B) i × Words I Sᶜ,
      Function.Injective r ∧ ∀ a : A → I, record S g i a = r (fun l => a l.val) := by
  let e := Equiv.piSplitAt j (fun _ => I)
  let w : Rem I j → A → I := fun x => e.symm (u₀,x)
  have hw (x : Rem I j) : e (w x) = (u₀,x) := e.apply_symm_apply _
  have he (x) : w x j = u₀ := congrArg Prod.fst (hw x)
  have hr (x) (l : Rest j) : w x l.val = x l := congrFun (congrArg Prod.snd (hw x)) l
  refine ⟨fun x => record S g i (w x),?_,fun a => h.2 _ _ fun l hl =>
    (hr (fun b => a b.val) ⟨l,hl⟩).symm⟩
  intro x y hxy
  have ht := h.det hg ((he x).trans (he y).symm) hxy
  exact Prod.mk.inj ((hw x).symm.trans ((congrArg e ht).trans (hw y))) |>.2



omit [DecidableEq I] in
lemma face_single (F : Matrix (A → I) I ℝ) (j : A) (x z : I → ℝ)
    (w : Rem I j → ℝ) :
    test (face F j) x z ⬝ᵥ w = (F *ᵥ x) ⬝ᵥ
      (fun a => z (a j) * w (fun i => a i.val)) := by
  rw [test_pair,face,← mulVec_mulVec,dotProduct_comm,mv_dot,push_tr,dotProduct_comm]
  rfl

lemma test_dual {Y : Type} [Fintype Y] (v : Y → ℝ) {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ w, vnorm w ≤ 1 → |v ⬝ᵥ w| ≤ R) : vnorm v ≤ R := by
  rcases (vnorm_nn v).eq_or_lt with hv|hv
  · rwa [← hv]
  have ht := h ((vnorm v)⁻¹ • v) (by
    rw [vnorm_scale,abs_of_pos (by positivity),inv_mul_cancel₀ hv.ne'])
  rwa [dotProduct_smul,smul_eq_mul,← vnorm_sq,sq,inv_mul_cancel_left₀ hv.ne',
    abs_of_pos hv] at ht

lemma Safe.bound (h : Safe S g i j) (hg : Function.Injective g)
    (u₀ : I) (hy : vnorm y ≤ 1)
    (F : Matrix (A → I) I ℝ) (x z : I → ℝ) {b : B → ℝ} (hb : vnorm b ≤ 1) :
    vnorm (test (face (extract F S g y) i) x (prodVec z b)) ≤
      vnorm (test (face F j) x z) := by
  obtain ⟨r,hr,he⟩ := h.rest hg u₀
  refine test_dual _ (vnorm_nn _) fun w hw => ?_
  let v := (push r)ᵀ *ᵥ prodVec b (prodVec w y)
  have hv : vnorm v ≤ 1 := by
    refine ((Op.push hr).transpose.apply _).trans ?_
    rw [one_mul,vnorm_prod,vnorm_prod]
    exact (mul_le_of_le_one_right (vnorm_nn _) ((mul_le_of_le_one_right
      (vnorm_nn _) hy).trans hw)).trans hb
  suffices test (face (extract F S g y) i) x (prodVec z b) ⬝ᵥ w =
      test (face F j) x z ⬝ᵥ v by
    rw [this]
    exact (dot_bound _ _).trans (mul_le_of_le_one_right (vnorm_nn _) hv)
  rw [test_pair,face,← mulVec_mulVec,dotProduct_comm,mv_dot,push_tr,dotProduct_comm,
    extract_pair,face_single]
  congr 1
  funext a
  have ha : v (fun b => a b.val) = prodVec b (prodVec w y) (record S g i a) := by
    rw [he]
    exact push_tr_apply _ _ _
  rw [ha]
  change (z (g ((cutWords I S a).1) i).1 * b (g ((cutWords I S a).1) i).2) *
    w (fun l => g ((cutWords I S a).1) l.val) * y ((cutWords I S a).2) = _
  rw [h.1]
  simp only [record,prodVec,mul_assoc]

end LogRank.TangentArity.Cut
