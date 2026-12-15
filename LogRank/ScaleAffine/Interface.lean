module

public import LogRank.ScaleAffine.Spec
public import LogRank.ScaleModel.NumericStep
public import LogRank.ScaleModel.Covariance

/-!
# Real and formal families for the affine comparison
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix

set_option genCtorIdx false in
/-- A word may contain two distinguished variables, evaluations of a linear
map on fixed vectors, and any number of previously constructed variables. -/
inductive Role (D V : Type) where
  | F
  | G
  | fixed (y : V → ℝ)
  | old (i : D)

/-- A proof-level constructor index for disjointness of the four cases. -/
protected noncomputable def Role.ctorIdx {D V : Type} : Role D V → ℕ
  | .F => 0
  | .G => 1
  | .fixed _ => 2
  | .old _ => 3

structure Fields (D V X Z : Type) where
  F : X → Z → ℝ
  G : X → Z → ℝ
  L : X → Matrix Z V ℝ
  d : D → X → Z → ℝ

structure Formal (D V W Z : Type) where
  F : Z → MvPolynomial W ℝ
  G : Z → MvPolynomial W ℝ
  L : (V → ℝ) →ₗ[ℝ] (Z → MvPolynomial W ℝ)
  d : D → Z → MvPolynomial W ℝ

variable {D V W X Z U : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype W]

def Role.valid : Role D V → Prop
  | .fixed y => vnorm y ≤ 1
  | _ => True

def Role.active : Role D V → Prop
  | .F | .G => True
  | _ => False

def Role.partner (t : Role D V) (r w : V → ℝ) : V → ℝ :=
  match t with
  | .F => r + w
  | _ => w

def Fields.eval (H : Fields D V X Z) : Role D V → X → Z → ℝ
  | .F => H.F
  | .G => H.G
  | .fixed y => fun x => H.L x *ᵥ y
  | .old i => H.d i

def Formal.eval (P : Formal D V W Z) : Role D V → Z → MvPolynomial W ℝ
  | .F => P.F
  | .G => P.G
  | .fixed y => P.L y
  | .old i => P.d i

def Formal.renameL (P : Formal D V W Z) (U : Type) :
    (V → ℝ) →ₗ[ℝ] (Z → MvPolynomial (W ⊕ U) ℝ) where
  toFun y z := rename Sum.inl (P.L y z)
  map_add' x y := by ext z : 1; simp
  map_smul' r x := by ext z : 1; simp [MvPolynomial.smul_eq_C_mul]

/-- A linear combination of fresh Gaussian coordinates with polynomial coefficients. -/
def fresh [Fintype U] (P : Formal D V W Z) (a : U → V → ℝ) (b : ℝ)
    (z : Z) : MvPolynomial (W ⊕ U) ℝ :=
  C b * ∑ i, MvPolynomial.X (.inr i) * rename Sum.inl (P.L (a i) z)

def gaussian (P : Formal D V W Z) {Γ : Mat V} (hΓ : Γ.PosSemidef)
    (b : ℝ) : Formal D V (W ⊕ V) Z where
  F z := rename Sum.inl (P.G z) + fresh P (root hΓ).col b z
  G z := rename Sum.inl (P.G z)
  L := P.renameL V
  d i z := rename Sum.inl (P.d i z)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def observed (ν : Law X) (H : Fields D V X Z) (A : Matrix (J → Z) (I → Z) ℝ)
    (f : I → Role D V) (g : J → Role D V) : ℝ :=
  ν.E fun x => product (fun j => H.eval (g j) x) ⬝ᵥ
    (A *ᵥ product (fun i => H.eval (f i) x))

def predicted (P : Formal D V W Z) (A : Matrix (J → Z) (I → Z) ℝ)
    (f : I → Role D V) (g : J → Role D V) : ℝ :=
  test A (P.eval ∘ f) (P.eval ∘ g)

/-- The allowed tests can constrain old labels. At a position carrying
a high or base variable they permit every replacement, including a fixed vector. -/
structure Guard (D V Z : Type) where
  ok : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J],
    Matrix (J → Z) (I → Z) ℝ → (I → Role D V) → (J → Role D V) → Prop
  flip : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix (J → Z) (I → Z) ℝ} {f : I → Role D V} {g : J → Role D V},
      ok A f g → ok Aᵀ g f
  update : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix (J → Z) (I → Z) ℝ} {f : I → Role D V} {g : J → Role D V},
      ok A f g → ∀ i, (f i).active → ∀ t, ok A (Function.update f i t) g

def comparison (guard : Guard D V Z) (ν : Law X) (H : Fields D V X Z) (P : Formal D V W Z)
    (m : ℕ) (excluded : Role D V) (δ : ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J],
    Fintype.card I + Fintype.card J ≤ m →
    ∀ (f : I → Role D V) (g : J → Role D V), (∀ i, (f i).valid) → (∀ j, (g j).valid) →
      (∀ i, f i ≠ excluded) → (∀ j, g j ≠ excluded) →
      ∀ A : Matrix (J → Z) (I → Z) ℝ, SongZhang.Gram.Small A →
        guard.ok A f g → |observed ν H A f g - predicted P A f g| ≤ δ

def Stein (μ ν : Law X) (H : Fields D V X Z) (r w : X → V → ℝ)
    (b : ℝ) (m : ℕ) (ε : ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J],
    Fintype.card I + Fintype.card J ≤ m →
    ∀ (f : I → Role D V) (g : J → Role D V), (∀ i, (f i).valid) → (∀ j, (g j).valid) →
      ∀ A : Matrix (J → Z) (I → Z) ℝ, SongZhang.Gram.Small A → ∀ i, f i = .F →
      |observed ν H A f g - (observed ν H A (Function.update f i .G) g +
        b^2 * ∑ j with (g j).active, μ.E fun y =>
          observed ν H A (Function.update f i (.fixed (r y)))
            (Function.update g j (.fixed ((g j).partner (r y) (w y)))))| ≤ ε

end LogRank.ScaleAffine
