module
public import LogRank.ScaleBridge.Algebra

/-! Independent statement-equivalence checks for the scale theorem. -/
@[expose] public section
noncomputable section
namespace LogRank.PaperAudit
open Entropy Fractional PowersPeel TwoThirds Matrix Finset Real
open scoped Classical Matrix

variable {X Y : Type}

set_option genCtorIdx false in
/-- An ordinary finite binary tree with a common labelled leaf and a
private-input Boolean function at each internal node. -/
inductive Tree (X Y : Type) where
  | stop (answer : Bool)
  | row (bit : X → Bool) (child : Bool → Tree X Y)
  | col (bit : Y → Bool) (child : Bool → Tree X Y)

/-- Constructor disjointness by direct elimination. -/
protected noncomputable def Tree.ctorIdx : Tree X Y → ℕ
  | .stop _ => 0
  | .row _ _ => 1
  | .col _ _ => 2

namespace Tree

def height : Tree X Y → ℕ
  | .stop _ => 0
  | .row _ t | .col _ t => max (height (t false)) (height (t true)) + 1

def run : Tree X Y → X → Y → Bool
  | .stop b, _, _ => b
  | .row bit t, x, y => run (t (bit x)) x y
  | .col bit t, x, y => run (t (bit y)) x y

theorem sound (t : Tree X Y) (n : ℕ) (h : t.height ≤ n) : Protocol t.run n := by
  induction t generalizing n with
  | stop b => exact Protocol.leaf b n
  | row bit t ih =>
    rw [height] at h
    cases n with
    | zero => omega
    | succ n =>
      apply Protocol.alice bit (fun a => (t a).run)
      rintro (_|_) <;> apply ih <;> omega
  | col bit t ih =>
    rw [height] at h
    cases n with
    | zero => omega
    | succ n =>
      apply Protocol.bob bit (fun a => (t a).run)
      rintro (_|_) <;> apply ih <;> omega

theorem realize {f : X → Y → Bool} {n : ℕ} (h : Protocol f n) :
    ∃ t : Tree X Y, t.run = f ∧ t.height ≤ n := by
  induction h with
  | leaf b n => exact ⟨.stop b,rfl,Nat.zero_le _⟩
  | alice bit F n child ih =>
    choose t ht hh using ih
    exact ⟨.row bit t,funext fun x => funext fun y => congrFun (congrFun (ht _) x) y,
      Nat.succ_le_succ (max_le (hh false) (hh true))⟩
  | bob bit F n child ih =>
    choose t ht hh using ih
    exact ⟨.col bit t,funext fun x => funext fun y => congrFun (congrFun (ht _) x) y,
      Nat.succ_le_succ (max_le (hh false) (hh true))⟩

theorem budget_iff {f : X → Y → Bool} {n : ℕ} :
    Protocol f n ↔ ∃ t : Tree X Y, t.run = f ∧ t.height ≤ n :=
  ⟨realize, by rintro ⟨t,rfl,h⟩; exact t.sound n h⟩


/-- The actual depth for an input pair can ignore unreachable branches. -/
def cost : Tree X Y → X → Y → ℕ
  | .stop _, _, _ => 0
  | .row bit t, x, y => cost (t (bit x)) x y + 1
  | .col bit t, x, y => cost (t (bit y)) x y + 1

theorem cost_le_height (t : Tree X Y) (x : X) (y : Y) : t.cost x y ≤ t.height := by
  induction t with
  | stop b => exact le_rfl
  | row bit t ih =>
    rw [cost,height]
    cases bit x
    · exact Nat.succ_le_succ ((ih false).trans (le_max_left _ _))
    · exact Nat.succ_le_succ ((ih true).trans (le_max_right _ _))
  | col bit t ih =>
    rw [cost,height]
    cases bit y
    · exact Nat.succ_le_succ ((ih false).trans (le_max_left _ _))
    · exact Nat.succ_le_succ ((ih true).trans (le_max_right _ _))

def trim : ℕ → Tree X Y → Tree X Y
  | _, .stop b => .stop b
  | 0, _ => .stop false
  | n+1, .row bit t => .row bit fun a => trim n (t a)
  | n+1, .col bit t => .col bit fun a => trim n (t a)

lemma trim_height (n : ℕ) (t : Tree X Y) : (trim n t).height ≤ n := by
  induction n generalizing t with
  | zero => cases t <;> exact le_rfl
  | succ n ih =>
    cases t with
    | stop b => exact Nat.zero_le _
    | row bit t | col bit t => exact Nat.succ_le_succ (max_le (ih _) (ih _))

lemma trim_run (n : ℕ) (t : Tree X Y) (x : X) (y : Y) (h : t.cost x y ≤ n) :
    (trim n t).run x y = t.run x y := by
  induction n generalizing t with
  | zero =>
    cases t with
    | stop b => rfl
    | row bit t | col bit t => simp [cost] at h
  | succ n ih =>
    cases t with
    | stop b => rfl
    | row bit t => exact ih (t (bit x)) (Nat.le_of_succ_le_succ h)
    | col bit t => exact ih (t (bit y)) (Nat.le_of_succ_le_succ h)

theorem budget_iff_cost {f : X → Y → Bool} {n : ℕ} :
    Protocol f n ↔ ∃ t : Tree X Y, t.run = f ∧ ∀ x y, t.cost x y ≤ n := by
  rw [budget_iff]
  constructor
  · rintro ⟨t,rfl,ht⟩
    exact ⟨t,rfl,fun x y => (cost_le_height t x y).trans ht⟩
  · rintro ⟨t,rfl,ht⟩
    exact ⟨trim n t,funext fun x => funext fun y => trim_run n t x y (ht x y),trim_height n t⟩

end Tree

def bit (b : Bool) : ℝ := if b then 1 else 0

lemma bit_injective : Function.Injective bit := by
  rintro (_|_) (_|_) <;> simp [bit]

variable [Fintype X] [Fintype Y]

lemma attainable (f : X → Y → Bool) :
    ∃ n, ∃ t : Tree X Y, t.run = f ∧ t.height ≤ n := by
  obtain ⟨g,hg,he⟩ := direct bit bit_injective f univ univ
  have h : g = f := funext fun x => funext fun y => he x (mem_univ _) y (mem_univ _)
  exact ⟨_,Tree.realize (h ▸ hg : Protocol f _)⟩

def D (f : X → Y → Bool) : ℕ := Nat.find (attainable f)

lemma optimal {f : X → Y → Bool} {n : ℕ} : Protocol f n ↔ D f ≤ n := by
  constructor
  · exact fun h => Nat.find_min' (attainable f) (Tree.realize h)
  · intro hn
    obtain ⟨t,ht,he⟩ := Nat.find_spec (attainable f)
    exact Tree.budget_iff.mpr ⟨t,ht,he.trans hn⟩


def code (g : Bool → ℝ) (f : X → Y → Bool) := Matrix.of fun x y => g (f x y)

def readBit (M : Matrix X Y ℝ) : X → Y → Bool := fun x y => decide (M x y = 1)

omit [Fintype X] [Fintype Y] in
lemma read_bit (f : X → Y → Bool) : readBit (code bit f) = f := by
  funext x y
  cases he : f x y <;> simp [readBit,code,bit,he]

omit [Fintype X] [Fintype Y] in
lemma code_read {M : Matrix X Y ℝ} (hM : ∀ x y, M x y = 0 ∨ M x y = 1) :
    code bit (readBit M) = M := by
  ext x y
  rcases hM x y with h|h <;> simp [code,readBit,bit,h]

omit [Fintype X] [Fintype Y] in
lemma code_bit (f : X → Y → Bool) (x : X) (y : Y) :
    code bit f x y = 0 ∨ code bit f x y = 1 := by
  cases he : f x y <;> simp [code,bit,he]

theorem rank_le_succ (f : X → Y → Bool) {g : Bool → ℝ} (hg : Function.Injective g)
    (k : Bool → ℝ) : (code k f).rank ≤ (code g f).rank + 1 := by
  let a := (k true-k false)/(g true-g false)
  let b := k false-a*g false
  have h₀ : g true-g false ≠ 0 := sub_ne_zero.mpr (hg.ne (by decide))
  have he : code k f = Matrix.of (fun x y => a*g (f x y)+b) := by
    ext x y
    rw [code,of_apply,of_apply]
    cases f x y
    · unfold b; ring
    · have h : a*(g true-g false) = k true-k false := div_mul_cancel₀ _ h₀
      unfold b
      linarith only [h]
  rw [he]
  exact (((Factors.full (fun x y => g (f x y))).scale a).add (Factors.const b)).rank_le

lemma log_shift {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r ≤ s+1) :
    log (2+r) ≤ 2*log (2+s) := by
  rw [two_mul,← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (by nlinarith)

theorem rate_shift {C c r s : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s+1) (hsr : s ≤ r+1) :
    scaleRate C c r ≤ scaleRate (2*C) (c/2) s := by
  have ht := log_shift hr hs hrs
  have ht' : log (2+s) ≤ log (2+r)+log 2 := by
    rw [← log_mul (by positivity) (by norm_num)]
    exact log_le_log (by positivity) (by linarith only [hr,hsr])
  have hL : log (2+s) ≤ log (2+r)+1 := by linarith only [ht',ScaleBridge.log_two_le]
  have h₁ := Real.log_nonneg (show 1 ≤ 2+r by linarith)
  have h₂ := Real.log_nonneg (show 1 ≤ 2+s by linarith)
  have h₃ := Real.log_nonneg (show 1 ≤ 2+log (2+r) by linarith)
  have h₄ := Real.log_nonneg (show 1 ≤ 2+log (2+s) by linarith)
  have h₅ := log_shift h₂ h₁ hL
  have h₆ : √(log (2+log (2+s))) ≤ 2*√(log (2+log (2+r))) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt h₃]
    linarith
  unfold scaleRate
  apply Real.exp_le_exp.mpr
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  · linarith only [mul_le_mul_of_nonneg_left ht hC.le]
  · linarith only [mul_le_mul_of_nonneg_left h₆ hc.le]

lemma empty_cases (g : Bool → ℝ) (f : X → Y → Bool) (h : IsEmpty (X × Y)) :
    (code g f).rank = 0 ∧ D f = 0 ∧ ∀ B : ℝ, JointRectangle f B := by
  have he : code g f = 0 := by ext x y; exact isEmptyElim (x,y)
  have hf : f = fun _ _ => false := by funext x y; exact isEmptyElim (x,y)
  refine ⟨he ▸ Matrix.rank_zero, Nat.eq_zero_of_le_zero (optimal.mp ?_), ?_⟩
  · rw [hf]
    exact Protocol.leaf _ _
  · intro B μ _ hμ
    simp at hμ

lemma rank_zero {g : Bool → ℝ} (hg : Function.Injective g) (f : X → Y → Bool)
    (hr : (code g f).rank = 0) : D f = 0 :=
  Nat.eq_zero_of_le_zero (optimal.mp (SongZhang.zero_protocol hg f hr))


/-- The manuscript formulation uses a minimum, literal zero-one real
matrices, probabilities on pairs and rectangles with nonempty sides. -/
def Paper : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ), (∀ x y, M x y = 0 ∨ M x y = 1) →
    let r := (M.rank:ℝ)
    let B := exp (C * log (2+r) * exp (-c*√(log (2+log (2+r)))))
    (D (readBit M):ℝ) ≤ B ∧ ∀ μ : Law (X × Y),
      ∃ (S : Finset X) (T : Finset Y) (d : ℝ), S.Nonempty ∧ T.Nonempty ∧
        (d = 0 ∨ d = 1) ∧ (∀ x ∈ S, ∀ y ∈ T, M x y = d) ∧
        (2:ℝ)^(-B) ≤ ∑ z ∈ S ×ˢ T, μ z

theorem to_paper : ScaleBound → Paper := by
  rintro ⟨C,c,hC,hc,h⟩
  refine ⟨C,c,hC,hc,?_⟩
  intro X Y _ _ M hm r B
  have ht := h bit bit_injective (readBit M)
  dsimp only at ht
  change (∃ n : ℕ, Protocol (readBit M) n ∧
    (n:ℝ) ≤ scaleRate C c (code bit (readBit M)).rank) ∧
    JointRectangle (readBit M) (scaleRate C c (code bit (readBit M)).rank) at ht
  rw [code_read hm] at ht
  obtain ⟨⟨n,hn,hn'⟩,hj⟩ := ht
  refine ⟨(Nat.cast_le.mpr (optimal.mp hn)).trans hn', ?_⟩
  intro μ
  obtain ⟨S,T,b,hmono,hprob⟩ := hj μ μ.nn μ.total
  have hp := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _).trans_le hprob
  refine ⟨S,T,bit b,?_,?_,?_,?_,hprob⟩
  · by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hp
    simp at hp
  · by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hp
    simp at hp
  · cases b <;> simp [bit]
  · intro x hx y hy
    calc M x y = code bit (readBit M) x y := congrArg (fun A => A x y) (code_read hm).symm
         _ = bit b := congrArg bit (hmono x hx y hy)

/-- Even this version, which asks solely for communication on
nonempty matrices, implies the full public statement. -/
def NonemptyClaim : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (M : Matrix X Y ℝ), (∀ x y, M x y = 0 ∨ M x y = 1) →
    let r := (M.rank:ℝ)
    (D (readBit M):ℝ) ≤ exp (C * log (2+r) * exp (-c*√(log (2+log (2+r)))))

theorem restrict_nonempty : Paper → NonemptyClaim := by
  rintro ⟨C,c,hC,hc,h⟩
  exact ⟨C,c,hC,hc,fun M hm => (h M hm).1⟩


theorem extend_nonempty : NonemptyClaim → ScaleBound := by
  rintro ⟨C,c,hC,hc,h⟩
  refine ⟨2*C,c/2,by positivity,by positivity,?_⟩
  intro X Y _ _ g hg f r
  have hb : (D f:ℝ) ≤ scaleRate (2*C) (c/2) r := by
    rcases isEmpty_or_nonempty (X × Y) with he|he
    · rw [(empty_cases g f he).2.1,Nat.cast_zero]
      exact (exp_pos _).le
    · let : Nonempty X := he.map Prod.fst
      let : Nonempty Y := he.map Prod.snd
      have ht := h (code bit f) (code_bit f)
      rw [read_bit] at ht
      apply le_trans ht
      apply rate_shift hC hc (by positivity) (by positivity)
      · exact_mod_cast rank_le_succ f hg bit
      · exact_mod_cast rank_le_succ f bit_injective g
  have ht : Protocol f (D f) := optimal.mpr le_rfl
  exact ⟨⟨D f,ht,hb⟩,ht.joint hb⟩

theorem equivalence : ScaleBound ↔ Paper :=
  ⟨to_paper, extend_nonempty ∘ restrict_nonempty⟩

theorem equivalence_nonempty : ScaleBound ↔ NonemptyClaim :=
  ⟨restrict_nonempty ∘ to_paper,extend_nonempty⟩


theorem optimal_semantics (f : X → Y → Bool) (n : ℕ) :
    D f ≤ n ↔ ∃ t : Tree X Y, t.run = f ∧ ∀ x y, t.cost x y ≤ n :=
  optimal.symm.trans Tree.budget_iff_cost

def PaperSubpower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ), (∀ x y, M x y = 0 ∨ M x y = 1) →
    (D (readBit M):ℝ) ≤ C * (M.rank : ℝ)^ε

theorem subpower_equivalence : GeneralSubpower ↔ PaperSubpower := by
  constructor
  · intro h ε hε
    obtain ⟨C,hC,h⟩ := h ε hε
    refine ⟨C,hC,?_⟩
    intro X Y _ _ M hm
    obtain ⟨n,hn,hb⟩ := h bit bit_injective (readBit M)
    change (n:ℝ) ≤ C * ((code bit (readBit M)).rank : ℝ)^ε at hb
    rw [code_read hm] at hb
    exact (Nat.cast_le.mpr (optimal.mp hn)).trans hb
  · intro h ε hε
    obtain ⟨C,hC,h⟩ := h ε hε
    refine ⟨C*2^ε,by positivity,?_⟩
    intro X Y _ _ g hg f r
    refine ⟨D f,optimal.mpr le_rfl,?_⟩
    rcases Nat.eq_zero_or_pos r with hz|hr
    · rw [rank_zero hg f hz,Nat.cast_zero]
      positivity
    have hb := h (code bit f) (code_bit f)
    rw [read_bit] at hb
    have hs : (code bit f).rank ≤ 2 * r :=
      (rank_le_succ f hg bit).trans (show r+1 ≤ 2*r by omega)
    calc
      _ ≤ C * ((code bit f).rank:ℝ)^ε := hb
      _ ≤ C * (2 * (r:ℝ))^ε := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hs) hε.le) hC.le
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity),mul_assoc]

end LogRank.PaperAudit
