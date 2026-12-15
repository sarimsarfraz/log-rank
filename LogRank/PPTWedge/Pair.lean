module
public import LogRank.PPTWedge.Orientation

/-! Expansion in two exterior coordinates, holding the remaining ones fixed. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {S B F I : Type} [DecidableEq S] {i j : S} (h : i ≠ j)

def put (r : Rest h → B) (a b : B) : S → B := pair B h ((a,b), r)

lemma put_eval (r : Rest h → B) (a b : B) :
    put h r a b i = a ∧ put h r a b j = b ∧ (fun p : Rest h => put h r a b p.1.1) = r := by
  have he := (pair B h).symm_apply_apply ((a,b),r)
  rw [pair_symm, Prod.mk.injEq, Prod.mk.injEq, and_assoc] at he
  exact he

lemma put_left (r : Rest h → B) (a b : B) : put h r a b i = a := (put_eval h r a b).1

lemma put_right (r : Rest h → B) (a b : B) : put h r a b j = b := (put_eval h r a b).2.1

lemma put_other (r : Rest h → B) (a b : B) (p : Rest h) : put h r a b p.1.1 = r p :=
  congrFun (put_eval h r a b).2.2 p

lemma put_inj {r : Rest h → (F → B)} {a b : F → B}
    (hp : Function.Injective (Function.uncurry (put h r a b))) :
    Function.Injective a ∧ Function.Injective b := by
  constructor
  · intro x y e
    exact (Prod.mk.inj (hp (show Function.uncurry (put h r a b) (i,x) =
      Function.uncurry (put h r a b) (i,y) by simp [put_left, e]))).2
  · intro x y e
    exact (Prod.mk.inj (hp (show Function.uncurry (put h r a b) (j,x) =
      Function.uncurry (put h r a b) (j,y) by simp [put_right, e]))).2

lemma put_perm (r : Rest h → (F → B)) (a b : F → B) (π σ : Perm F) :
    Function.uncurry (put h r (a ∘ π) (b ∘ σ)) =
      Function.uncurry (put h r a b) ∘ (Perm.prodExtendRight i π * Perm.prodExtendRight j σ) := by
  funext ⟨s,t⟩
  by_cases hi : s = i
  · subst s
    simp [Perm.prodExtendRight_apply_ne _ h, put_left]
  by_cases hj : s = j
  · subst s
    simp [Perm.prodExtendRight_apply_ne _ hi, put_right]
  · simp only [Function.comp_apply, Perm.mul_apply, Perm.prodExtendRight_apply_ne _ hi,
      Perm.prodExtendRight_apply_ne _ hj, Function.uncurry_apply_pair]
    let p : Rest h := ⟨⟨s, hi⟩, fun e => hj (congrArg Subtype.val e)⟩
    exact congrFun ((put_other h r (a ∘ π) (b ∘ σ) p).trans (put_other h r a b p).symm) t

lemma put_map (r : Rest h → B) (a b : B) (f : B → I) :
    put h (f ∘ r) (f a) (f b) = f ∘ put h r a b := by
  apply (pair I h).symm.injective
  rw [pair_symm, pair_symm, put_left, put_right, Function.comp_apply, put_left, Function.comp_apply,
    put_right]
  exact Prod.ext rfl (funext fun p => (put_other h _ _ _ p).trans (congrArg f (put_other h _ _ _ p)).symm)

variable [Fintype S] [Fintype F] [DecidableEq F]

def restWords (r : Rest h → Cells S F) (p : Rest h) := order (r p) 1

lemma pair_volume (r : Rest h → Cells S F) (a b : Cells S F) (π σ : Perm F) :
    volume (Function.uncurry (put h (restWords h r) (order a π) (order b σ))) =
      phase π * phase σ * orientation (put h r a b) := by
  have hp := volume_comp _ (put_perm h (restWords h r) (order a 1) (order b 1) π σ)
  have he : (put h (restWords h r) (order a 1) (order b 1)) =
      (fun c : Cells S F => order c 1) ∘ put h r a b := put_map h r a b (fun c : Cells S F => order c 1)
  have hπ : phase (Perm.prodExtendRight i π) = phase π := by
    rw [phase, phase, Perm.sign_prodExtendRight]
  have hσ : phase (Perm.prodExtendRight j σ) = phase σ := by
    rw [phase, phase, Perm.sign_prodExtendRight]
  rw [phase_mul, hπ, hσ, he] at hp
  exact hp

end LogRank.PPT.Wedge
