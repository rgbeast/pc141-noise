module

public import JetBounds
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# A positive inverse on the actual four-dimensional SU(2) Wilson torus

The main statements are Periodic.bare_formula, Periodic.resolved,
Periodic.one_more and Periodic.uniform. They prove pointwise positivity
of the simultaneous inverse with the Wilson plaquettes spelled out.
The passage to the sampling representation is explained in the paper.
-/

open Set Filter Topology Real
noncomputable section
namespace TraceOverlap.WilsonJets

/-! ## 1. Smooth functions of a finite quaternion field -/

section QjSmooth

open scoped ContDiff Quaternion
open TraceOverlap.Resolve
variable {E : Type} [Fintype E]

abbrev Config (E : Type) := E → ℍ

def smooth (E : Type) [Fintype E] : Subalgebra ℝ (Config E → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  algebraMap_mem' r := by
    change ContDiff ℝ ∞ (fun _ : Config E => r)
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ ∞ f from hf).add hg
  mul_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ ∞ f from hf).mul hg

abbrev Funct (E : Type) [Fintype E] := ↥(smooth E)

def atField (x : Config E) : Funct E →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ _ x).comp (smooth E).val

lemma regular (f : Funct E) : ContDiff ℝ ∞ (f.val : Config E → ℝ) := f.property

lemma diff (f : Funct E) (x : Config E) : DifferentiableAt ℝ f.val x :=
  (regular f).differentiable (by simp) x

lemma smooth_ext {f g : Funct E} (h : ∀ x, f.val x = g.val x) : f = g :=
  Subtype.ext (funext h)

def axis (i : Fin 3) : ℍ := ![⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩] i

lemma axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by
  have hs : Quaternion.normSq (axis i) = 1 := by
    fin_cases i <;> norm_num [axis, Quaternion.normSq_def]
  rw [Quaternion.normSq_eq_norm_mul_self] at hs
  nlinarith [norm_nonneg (axis i)]

variable [DecidableEq E]

def turn (e : E) (i : Fin 3) : Config E →L[ℝ] Config E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => Pi.single e (x e * axis i)
    map_add' := by
      intro x y
      simp only [Pi.add_apply, add_mul, Pi.single_add]
    map_smul' := by
      intro r x
      simp only [Pi.smul_apply, smul_mul_assoc, Pi.single_smul, RingHom.id_apply] }

@[simp] lemma turn_here (e : E) (i : Fin 3) (x : Config E) :
    turn e i x e = x e * axis i := Pi.single_eq_same _ _

lemma turn_away {e j : E} (hj : j ≠ e) (i : Fin 3) (x : Config E) :
    turn e i x j = 0 := Pi.single_eq_of_ne hj _

def D (e : E) (i : Fin 3) : Funct E →ₗ[ℝ] Funct E where
  toFun f :=
    ⟨_, ((regular f).fderiv_right (m:=∞) (by simp)).clm_apply (turn e i).contDiff⟩
  map_add' := by
    intro f g
    apply smooth_ext
    intro x
    change fderiv ℝ (f.val + g.val) x (turn e i x) = _
    rw [fderiv_add (diff _ x) (diff _ x)]
    rfl
  map_smul' := by
    intro r f
    apply smooth_ext
    intro x
    change fderiv ℝ (r • f.val) x (turn e i x) = _
    rw [fderiv_const_smul (diff _ x)]
    rfl

lemma D_apply (f : Funct E) (e : E) (i : Fin 3) (x : Config E) :
    (D e i f).val x = fderiv ℝ f.val x (turn e i x) := rfl

lemma product_rule (e : E) (i : Fin 3) (f g : Funct E) :
    D e i (f*g) = D e i f * g + f * D e i g := by
  apply smooth_ext
  intro x
  change fderiv ℝ (f.val * g.val) x (turn e i x) =
    fderiv ℝ f.val x (turn e i x) * g.val x + f.val x * fderiv ℝ g.val x (turn e i x)
  rw [fderiv_mul (diff _ x) (diff _ x), add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

end QjSmooth

/-! ## 2. Quaternion Lie brackets of the link derivatives -/

section QjBracket

open scoped ContDiff Quaternion
open TraceOverlap.Resolve
variable {E : Type} [Fintype E] [DecidableEq E]

lemma mixed_derivative (e j : E) (i k : Fin 3) (f : Funct E) (x : Config E) :
    (D e i (D j k f)).val x - (D j k (D e i f)).val x =
    fderiv ℝ f.val x (turn j k (turn e i x) - turn e i (turn j k x)) := by
  have hf : ContDiffAt ℝ 2 f.val x := (regular f).contDiffAt.of_le (by simp)
  have hm := VectorField.fderiv_apply_lieBracket_of_isSymmSndFDerivAt
    hf (hf.isSymmSndFDerivAt (by simp))
    (turn j k).differentiableAt (turn e i).differentiableAt
  rw [VectorField.lieBracket, (turn j k).fderiv, (turn e i).fderiv] at hm
  exact hm.symm

lemma commute_distinct {e j : E} (h : e ≠ j) (i k : Fin 3) (f : Funct E) :
    D e i (D j k f) = D j k (D e i f) := by
  apply smooth_ext
  intro x
  apply sub_eq_zero.mp
  rw [mixed_derivative]
  have zero {u v : E} (hu : v ≠ u) (a b : Fin 3) : turn v b (turn u a x) = 0 := by
    change (Pi.single v (turn u a x v * axis b) : Config E) = 0
    rw [turn_away hu, zero_mul, Pi.single_zero]
  rw [zero h.symm, zero h,sub_self,map_zero]

lemma table (i : Fin 3) :
    axis i * axis (i+1) - axis (i+1) * axis i = (2:ℝ) • axis (i+2) := by
  fin_cases i <;> ext <;> norm_num [axis, Fin.add_def, Fin.reduceFinMk]

lemma bracket (e : E) (i : Fin 3) (f : Funct E) :
    D e i (D e (i+1) f) - D e (i+1) (D e i f) = (2:ℝ) • D e (i+2) f := by
  apply smooth_ext
  intro x
  have h : turn e (i+1) (turn e i x) - turn e i (turn e (i+1) x)
     = (2:ℝ) • turn e (i+2) x := by
    funext j
    rw [Pi.sub_apply, Pi.smul_apply]
    by_cases hj : j = e
    · subst j
      simp only [turn_here, mul_assoc, ← mul_sub, table, mul_smul_comm]
    · rw [turn_away hj,turn_away hj,turn_away hj,sub_self,smul_zero]
  change (D e i (D e (i+1) f)).val x - (D e (i+1) (D e i f)).val x =
     (2:ℝ) • fderiv ℝ f.val x (turn e (i+2) x)
  rw [mixed_derivative,h,map_smul]

end QjBracket

/-! ## 3. The nonpositive Laplacian commutes with every link derivative -/

section QjCasimir

open scoped ContDiff Quaternion
open TraceOverlap.Resolve
variable {E : Type} [Fintype E] [DecidableEq E]

lemma back (e : E) (i : Fin 3) (f : Funct E) :
    D e (i+2) (D e i f) - D e i (D e (i+2) f) = (2:ℝ) • D e (i+1) f := by
  have h1 : i+2+1=i := by fin_cases i <;> rfl
  have h2 : i+2+2=i+1 := by fin_cases i <;> rfl
  simpa only [h1,h2] using bracket e (i+2) f

lemma forward (e : E) (i : Fin 3) (f : Funct E) :
    D e i (D e (i+1) f) =
      D e (i+1) (D e i f) + (2:ℝ) • D e (i+2) f := by
  rw [← bracket e i f]
  abel

lemma reverse_order (e : E) (i : Fin 3) (f : Funct E) :
    D e i (D e (i+2) f) =
      D e (i+2) (D e i f) - (2:ℝ) • D e (i+1) f := by
  rw [← back e i f]
  abel

def lap (e : E) : Funct E →ₗ[ℝ] Funct E :=
  ∑ i, (D e i).comp (D e i)

lemma lap_sum (e : E) (f : Funct E) : lap e f = ∑ i, D e i (D e i f) := by
  simp only [lap,LinearMap.sum_apply,LinearMap.comp_apply]

lemma lap_three (e : E) (i : Fin 3) (f : Funct E) :
    lap e f = D e i (D e i f) + D e (i+1) (D e (i+1) f) +
       D e (i+2) (D e (i+2) f) := by
  rw [lap_sum,Fin.sum_univ_three]
  fin_cases i <;> norm_num [Fin.add_def, Fin.reduceFinMk] <;> abel

lemma lap_commute (e j : E) (i : Fin 3) (f : Funct E) :
    D e i (lap j f) = lap j (D e i f) := by
  by_cases he : e = j
  · subst j
    rw [lap_three e i, lap_three e i, map_add,map_add,
       forward e i, forward e i, reverse_order e i, reverse_order e i]
    simp only [map_add, map_sub, map_smul]
    abel
  · rw [lap_sum,lap_sum,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [commute_distinct he, commute_distinct he]

def invFactor (t : ℝ) (e : E) : Funct E →ₗ[ℝ] Funct E :=
  LinearMap.id - t • lap e

lemma inv_apply (t : ℝ) (e : E) (f : Funct E) :
    invFactor t e f = f - t • ∑ i, D e i (D e i f) := by
  rw [← lap_sum]
  rfl

lemma inv_commute (t : ℝ) (e j : E) (i : Fin 3) (f : Funct E) :
    D e i (invFactor t j f) = invFactor t j (D e i f) := by
  change D e i (f - t • lap j f) = D e i f - t • lap j (D e i f)
  rw [map_sub,map_smul,lap_commute]

end QjCasimir

/-! ## 4. Separate linearity on the links of one face -/

section QjMulti

open scoped ContDiff Quaternion
open TraceOverlap.Resolve
variable {E : Type} [DecidableEq E]

def UnitField (x : Config E) := ∀ e, ‖x e‖ = 1

def line (x : Config E) (e : E) (t : ℝ) (v : ℍ) : Config E :=
  x + t • (Pi.single e v : Config E)

def changeAt (x : Config E) (e : E) (v : ℍ) : Config E := Function.update x e v

@[simp] lemma line_at (x : Config E) (e : E) (t : ℝ) (v : ℍ) :
    line x e t v e = x e + t • v := by simp [line]

lemma line_off (x : Config E) {e j : E} (h : j ≠ e) (t : ℝ) (v : ℍ) :
    line x e t v j = x j := by simp [line, Pi.single_eq_of_ne h]

@[simp] lemma change_at (x : Config E) (e : E) (v : ℍ) :
    changeAt x e v e = v := by simp [changeAt]

lemma change_off (x : Config E) {e j : E} (h : j ≠ e) (v : ℍ) :
    changeAt x e v j = x j := Function.update_of_ne h _ _

structure Multi {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Finset E) (f : Config E → Y) : Prop where
  small : ∀ x, UnitField x → ‖f x‖ ≤ 1
  onAxis : ∀ e ∈ S, ∀ x t v, f (line x e t v) = f x + t • f (changeAt x e v)
  offAxis : ∀ e ∉ S, ∀ x t v, f (line x e t v) = f x

def twist (e : E) (i : Fin 3) (x : Config E) := changeAt x e (x e * axis i)

def rotateOne (e j : E) (i : Fin 3) (v : ℍ) := if j = e then v * axis i else v

lemma twist_unit (e : E) (i : Fin 3) {x : Config E} (hu : UnitField x) :
    UnitField (twist e i x) := by
  intro j
  by_cases h : j=e
  · subst j
    simp only [twist,change_at,norm_mul,hu e,axis_norm,mul_one]
  · rw [twist,change_off x h]
    exact hu j

lemma twist_line (e j : E) (i : Fin 3) (x : Config E) (t : ℝ) (v : ℍ) :
    twist e i (line x j t v) =
      line (twist e i x) j t (rotateOne e j i v) := by
  funext b
  by_cases he : b=e
  · subst b
    by_cases hj : e=j
    · subst j
      simp [twist,rotateOne,add_mul]
    · rw [line_off _ hj,twist,twist,change_at,change_at,line_off _ hj]
  · unfold twist
    rw [change_off _ he]
    by_cases hj : b=j
    · subst b
      rw [line_at,line_at,change_off x he,rotateOne,ite_eq_right he]
    · rw [line_off _ hj,line_off _ hj,change_off x he]

lemma twist_change (e j : E) (i : Fin 3) (x : Config E) (v : ℍ) :
    twist e i (changeAt x j v) =
      changeAt (twist e i x) j (rotateOne e j i v) := by
  funext b
  by_cases he : b=e
  · subst b
    by_cases hj : e=j
    · subst j
      simp [twist,rotateOne]
    · rw [change_off _ hj,twist,twist,change_at,change_at,change_off _ hj]
  · unfold twist
    rw [change_off _ he]
    by_cases hj : b=j
    · subst b
      simp [rotateOne,he]
    · rw [change_off _ hj,change_off _ hj,change_off x he]

end QjMulti

/-! ## 5. Bounded face jets are closed under the left-invariant fields -/

section QjJets

open scoped ContDiff Quaternion
open TraceOverlap.Resolve
variable {E : Type} [Fintype E] [DecidableEq E]

lemma on_curve (f : Funct E) (e : E) (i : Fin 3) (x : Config E) :
    HasDerivAt (fun t => f.val (line x e t (x e * axis i))) ((D e i f).val x) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • turn e i x) (turn e i x) 0 := by
    simpa only [id,one_smul] using
      (((hasDerivAt_id (0:ℝ)).smul_const (turn e i x)).const_add x)
  have ht : HasFDerivAt f.val (fderiv ℝ f.val x) (x + (0:ℝ) • turn e i x) := by
    rw [zero_smul,add_zero]
    exact (diff _ _).hasFDerivAt
  exact ht.comp_hasDerivAt _ h

variable {f : Funct E} {S : Finset E} {e : E}

lemma D_inside (hf : Multi S f.val) (he : e ∈ S) (i : Fin 3) (x : Config E) :
    (D e i f).val x = f.val (twist e i x) := by
  apply (on_curve f e i x).unique
  simp only [hf.onAxis e he]
  have h := ((hasDerivAt_id (0:ℝ)).smul_const
               (f.val (twist e i x))).const_add (f.val x)
  rw [one_smul] at h
  exact h

lemma D_outside (hf : Multi S f.val) (he : e ∉ S) (i : Fin 3) : D e i f = 0 := by
  apply smooth_ext
  intro x
  apply (on_curve f e i x).unique
  simp only [hf.offAxis e he]
  exact hasDerivAt_const _ _

lemma zero_multi (S : Finset E) : Multi S (0 : Funct E).val := by
  change Multi S (fun _ => (0:ℝ))
  constructor
  · intro x h; norm_num
  · intro _ _ _ _ _; simp
  · intro _ _ _ _ _; rfl

lemma D_stable (hf : Multi S f.val) (e : E) (i : Fin 3) :
    Multi S (D e i f).val := by
  by_cases he : e ∈ S
  · constructor
    · intro x hu
      rw [D_inside hf he]
      exact hf.small _ (twist_unit _ _ hu)
    · intro j hj x t v
      rw [D_inside hf he,twist_line,hf.onAxis j hj,D_inside hf he,D_inside hf he,twist_change]
    · intro j hj x t v
      rw [D_inside hf he,twist_line,hf.offAxis j hj,D_inside hf he]
  · rw [D_outside hf he]
    exact zero_multi S

end QjJets

/-! ## 6. Quaternion edge factors, fixed factors and products -/

section QjSide

open scoped ContDiff Quaternion
open TraceOverlap.Resolve
variable {E : Type} [Fintype E] [DecidableEq E]

def conjQ : ℍ →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap {
    toFun := star
    map_add' := star_add
    map_smul' := by intro r x; simp }

inductive Side (E : Type)
  | straight (e : E)
  | back (e : E)
  | held (q : ℍ) (hq : ‖q‖ = 1)

namespace Side

def asFn : Side E → Config E → ℍ
  | straight e => fun x => x e
  | back e => fun x => star (x e)
  | held q _ => fun _ => q

def vars : Side E → Finset E
  | straight e | back e => {e}
  | held .. => ∅

omit [DecidableEq E] in
lemma regular_side (s : Side E) : ContDiff ℝ ∞ s.asFn := by
  cases s with
  | held q h => exact contDiff_const
  | straight e => exact contDiff_apply ℝ (fun _ : E => ℍ) e
  | back e =>
    exact conjQ.contDiff.comp
      (contDiff_apply ℝ (fun _ : E => ℍ) e)

omit [Fintype E] in
lemma multi (s : Side E) : Multi s.vars s.asFn := by
  cases s with
  | held q h =>
    constructor
    · intro _ _; exact h.le
    · intro _ he; simp [vars] at he
    · intro _ _ _ _ _; rfl
  | straight e =>
    constructor
    · intro x hx; exact (hx e).le
    · intro j hj x t v
      have := Finset.mem_singleton.mp hj
      subst j
      simp [asFn]
    · intro j hj x t v
      simp only [vars,Finset.mem_singleton] at hj
      exact line_off _ (Ne.symm hj) t v
  | back e =>
    constructor
    · intro x hx
      rw [asFn,Quaternion.norm_star,hx e]
    · intro j hj x t v
      have := Finset.mem_singleton.mp hj
      subst j
      simp [asFn]
    · intro j hj x t v
      simp only [vars,Finset.mem_singleton] at hj
      simp only [asFn,line_off _ (Ne.symm hj)]

end Side

omit [Fintype E] in
lemma mul_multi {S T : Finset E} {f g : Config E → ℍ}
    (hf : Multi S f) (hg : Multi T g) (ht : Disjoint S T) :
    Multi (S ∪ T) (fun x => f x * g x) := by
  constructor
  · intro x hx
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.small _ hx)).trans (hg.small _ hx)
  · intro e he x t v
    rcases Finset.mem_union.mp he with hs|hs
    · have h : e ∉ T := Finset.disjoint_left.mp ht hs
      have H := hg.offAxis e h x 1 (v - x e)
      have eq : line x e 1 (v - x e) = changeAt x e v := by
        funext u
        by_cases hu : u=e
        · subst u; simp
        · rw [line_off _ hu,change_off _ hu]
      rw [eq] at H
      rw [hf.onAxis e hs,hg.offAxis e h,H,add_mul,smul_mul_assoc]
    · have h : e ∉ S := Finset.disjoint_right.mp ht hs
      have H := hf.offAxis e h x 1 (v - x e)
      have eq : line x e 1 (v - x e) = changeAt x e v := by
        funext u
        by_cases hu : u=e
        · subst u; simp
        · rw [line_off _ hu,change_off _ hu]
      rw [eq] at H
      rw [hg.onAxis e hs,hf.offAxis e h,H,mul_add,mul_smul_comm]
  · intro e he x t v
    rw [hf.offAxis e (fun h => he (Finset.mem_union_left _ h)),
        hg.offAxis e (fun h => he (Finset.mem_union_right _ h))]

end QjSide

/-! ## 7. The actual four-factor Wilson plaquette and its support -/

section QjFace

open scoped ContDiff Quaternion
open TraceOverlap.Resolve
variable {E : Type} [Fintype E] [DecidableEq E]

def realQ : ℍ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (QuaternionAlgebra.reₗ _ _ _)

lemma real_le (q : ℍ) : ‖q.re‖ ≤ ‖q‖ := by
  have h := norm_inner_le_norm (𝕜:=ℝ) q (1:ℍ)
  simpa only [Quaternion.inner_def, star_one, mul_one, norm_one] using h

def hol (w : List (Side E)) : Config E → ℍ :=
  fun x => w.foldr (fun s z => s.asFn x * z) 1

def links (w : List (Side E)) : Finset E :=
  w.foldr (fun s z => s.vars ∪ z) ∅

def distinct : List (Side E) → Prop :=
  List.rec (motive:=fun _ : List (Side E) => Prop) True
    (fun s w ok => Disjoint s.vars (links w) ∧ ok)

omit [Fintype E] in
lemma links_cons (s : Side E) (w : List (Side E)) :
    links (s::w) = s.vars ∪ links w := rfl

omit [Fintype E] in
lemma links_le (w : List (Side E)) : (links w).card ≤ w.length := by
  induction w with
  | nil => simp [links]
  | cons s w ih =>
    have hs : s.vars.card ≤ 1 := by cases s <;> simp [Side.vars]
    rw [links_cons, List.length_cons]
    have he := Finset.card_union_le s.vars (links w)
    omega

omit [DecidableEq E] in
lemma regular_hol (w : List (Side E)) : ContDiff ℝ ∞ (hol w) := by
  induction w with
  | nil => exact contDiff_const
  | cons s w ih => exact s.regular_side.mul ih

omit [Fintype E] in
lemma hol_multi (w : List (Side E)) (h : distinct w) : Multi (links w) (hol w) := by
  induction w with
  | nil =>
    constructor
    · intro _ _; simp [hol]
    · intro _ hb; simp [links] at hb
    · intro _ _ _ _ _; rfl
  | cons s w ih => exact mul_multi s.multi (ih h.2) h.1

structure Face (E : Type) [DecidableEq E] where
  path : List (Side E)
  four : path.length = 4
  simple : distinct path

def Face.support (q : Face E) : Finset E := links q.path

omit [Fintype E] in
lemma Face.few (q : Face E) : q.support.card ≤ 4 := (links_le q.path).trans q.four.le

def Face.halfTrace (q : Face E) : Funct E :=
  ⟨_, realQ.contDiff.comp (regular_hol q.path)⟩

lemma Face.apply (q : Face E) (x : Config E) :
    q.halfTrace.val x = (hol q.path x).re := rfl

lemma Face.in_jet (q : Face E) : Multi q.support q.halfTrace.val := by
  have h := hol_multi q.path q.simple
  constructor
  · intro x hx
    rw [q.apply]
    exact (real_le _).trans (h.small _ hx)
  · intro e he x t v
    rw [q.apply,q.apply,q.apply,h.onAxis e he]
    rfl
  · intro e he x t v
    rw [q.apply,q.apply,h.offAxis e he]

end QjFace

/-! ## 8. The Wilson density and a six-term derivative formula -/

section QjAction

open scoped ContDiff Quaternion
open TraceOverlap.Resolve
variable {E : Type} [Fintype E] [DecidableEq E]

lemma pad {A X : Type} [AddCommMonoid X] (s : Finset A) (f : A → X)
    (n : ℕ) (hs : s.card ≤ n) :
    ∃ g : Fin n → X, (∀ i, g i = 0 ∨ ∃ a ∈ s, g i = f a) ∧
      ∑ a ∈ s, f a = ∑ i, g i := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    exact ⟨fun _ => 0, fun _ => Or.inl rfl, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hs
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨u,hu,hq⟩ := ih m (by omega)
      refine ⟨Fin.cons (α:=fun _ => X) (f a) u, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact Or.inr ⟨a,Finset.mem_insert_self _ _,rfl⟩
        | succ j =>
          rw [Fin.cons_succ]
          rcases hu j with hj|⟨b,hb,he⟩
          · exact Or.inl hj
          · exact Or.inr ⟨b,Finset.mem_insert_of_mem hb,he⟩
      · rw [Finset.sum_insert ha,Fin.sum_univ_succ,hq]
        simp

structure Box (E P : Type) [DecidableEq E] [Fintype P] where
  face : P → Face E
  sparse : ∀ e : E, (Finset.univ.filter fun q => e ∈ (face q).support).card ≤ 6

variable {P : Type} [Fintype P]

def exponential (u : Funct E) : Funct E := ⟨_, (regular u).exp⟩

lemma D_exp (e : E) (i : Fin 3) (u : Funct E) :
    D e i (exponential u) = D e i u * exponential u := by
  apply smooth_ext
  intro x
  change fderiv ℝ (fun x => exp (u.val x)) x (turn e i x) =
       fderiv ℝ u.val x (turn e i x) * exp (u.val x)
  rw [fderiv_exp (diff _ _), smul_apply,smul_eq_mul,mul_comm]

namespace Box
variable (L : Box E P)

/-- Haar density up to a positive scalar. Allow any additive constant in the exponent. -/
def weight (β C : ℝ) : Funct E :=
  exponential (algebraMap ℝ (Funct E) C + β • ∑ q, (L.face q).halfTrace)

lemma weight_pos (β C : ℝ) (x : Config E) : 0 < (L.weight β C).val x :=
  Real.exp_pos _

lemma logDeriv (β C : ℝ) (e : E) (i : Fin 3) :
    ∃ g : Fin 6 → Funct E, (∀ j, ∃ S : Finset E, S.card ≤ 4 ∧ Multi S (g j).val) ∧
      D e i (L.weight β C) = β • ∑ j, g j * L.weight β C := by
  classical
  let s := Finset.univ.filter fun q => e ∈ (L.face q).support
  let f (q : P) := D e i (L.face q).halfTrace
  obtain ⟨g,hg,hs⟩ := pad s f 6 (L.sparse e)
  refine ⟨g,?_,?_⟩
  · intro j
    rcases hg j with h|⟨q,_,h⟩
    · rw [h]
      exact ⟨∅, by simp, zero_multi ∅⟩
    · rw [h]
      exact ⟨_,(L.face q).few, D_stable (L.face q).in_jet _ _⟩
  · have h0 : D e i (algebraMap ℝ (Funct E) C) = 0 := by
      apply smooth_ext
      intro x
      change fderiv ℝ (Function.const (Config E) C) x (turn e i x) = 0
      rw [fderiv_const]
      rfl
    have h1 : ∑ q, f q = ∑ j, g j := by
      rw [← hs]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hn
      exact D_outside (L.face q).in_jet (fun he => hn (Finset.mem_filter.mpr ⟨hq,he⟩)) i
    unfold weight
    rw [D_exp,map_add,h0,zero_add,map_smul,map_sum]
    unfold f at h1
    rw [h1,smul_mul_assoc,Finset.sum_mul]

end Box

end QjAction

/-! ## 9. Specialization of the algebraic data to Wilson plaquettes -/

section QjParam

open scoped ContDiff Quaternion
open TraceOverlap.Resolve
variable {E : Type} [Fintype E] [DecidableEq E]

structure Parameters where
  β : ℝ
  B : ℝ
  eps : ℝ
  Bpos : 8 ≤ B
  beta : 0 ≤ β
  betaMax : β ≤ B
  small : eps ≤ 1/800
  ep : 0 < eps

def Parameters.t (r : Parameters) := r.eps/r.B^2

variable {P : Type} [Fintype P] (L : Box E P) (r : Parameters) (C : ℝ)
    {x : Config E} (hx : UnitField x)

def data : Model E (Funct E) where
  B := r.B
  β := r.β
  eps := r.eps
  Bpos := r.Bpos
  beta := r.beta
  betaMax := r.betaMax
  small := r.small
  ep := r.ep
  val := atField x
  p := L.weight r.β C
  pos := L.weight_pos _ _ x
  d := D
  a := invFactor r.t
  deriv := product_rule
  inverse := inv_apply r.t
  commute := inv_commute r.t
  jets S := {f : Funct E | Multi S f.val}
  bound := by
    intro S f hf
    change Multi S f.val at hf
    change |f.val x| ≤ 1
    rw [← Real.norm_eq_abs]
    exact hf.small x hx
  stable := by
    intro S f hf e i
    exact D_stable hf e i
  outside := by
    intro S f hf e he i
    exact D_outside hf he i
  logDeriv := L.logDeriv _ _

def stepWord (u : List E) : Word E := u.map Letter.take

omit [Fintype E] [DecidableEq E] in
lemma step_deg (u : List E) : deg (stepWord u) = 0 := by
  induction u with
  | nil => rfl
  | cons e u ih => rw [show stepWord (e::u) = Letter.take e :: stepWord u from rfl,
      deg_cons,Letter.order,ih]

omit [Fintype E] in
lemma step_count (S : Finset E) (u : List E) :
    work S (stepWord u) = ∑ e ∈ S, 2 * u.count e := by
  induction u with
  | nil => simp [stepWord]
  | cons e u ih =>
    rw [show stepWord (e::u) = Letter.take e :: stepWord u from rfl,
        work_cons, ih]
    by_cases he : e ∈ S
    · rw [hit_take S he]
      simp [List.count_cons,mul_add,Finset.sum_add_distrib,he,add_comm]
    · rw [Letter.hit_no S (x:=Letter.take e) he, zero_add]
      apply Finset.sum_congr rfl
      intro j hj
      have hne : e ≠ j := by rintro rfl; contradiction
      simp [hne]

lemma step_fits (u : List E) (hu : ∀ e : E, 2*(u.count e : ℝ) ≤ r.B) :
    (data L r C hx).fits (stepWord u) := by
  intro S hS
  rw [step_count]
  push_cast
  change (∑ e ∈ S, 2 * (u.count e : ℝ)) ≤ 4*r.B
  apply (Finset.sum_le_sum (fun e _ => hu e)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by linarith only [r.Bpos])

end QjParam

/-! ## 10. Simultaneous inverse on arbitrary four-link complexes -/

section QjBox

open scoped ContDiff Quaternion
open TraceOverlap.Resolve
variable {E : Type} [Fintype E] [DecidableEq E]

variable {P : Type} [Fintype P] (L : Box E P) (r : Parameters) (C : ℝ)
    {x : Config E} (hx : UnitField x)

/-- Apply the factors in order, head first. -/
def undo (t : ℝ) (u : List E) (f : Funct E) : Funct E :=
  u.foldl (fun g e => invFactor t e g) f

lemma data_run (u : List E) (f : Funct E) :
    (data L r C hx).run (stepWord u) f = undo r.t u f := by
  induction u generalizing f with
  | nil => rfl
  | cons e u ih => exact ih (invFactor r.t e f)

/-- Each real part is half the real trace. The constant accommodates any
normalization of the Haar density independent of the field. -/
lemma wilson_at (x : Config E) (β : ℝ) :
    (L.weight β C).val x = exp (C + β * ∑ q, (hol (L.face q).path x).re) := by
  let h := atField x
  change exp (h (algebraMap ℝ (Funct E) C + β • ∑ q, (L.face q).halfTrace)) = _
  rw [map_add, map_smul, map_sum]
  rfl

include hx in
theorem positive (u : List E) (hu : ∀ e, 2*(u.count e : ℝ) ≤ r.B) :
    0 < (undo r.t u (L.weight r.β C)).val x := by
  have h := (data L r C hx).density (step_fits L r C hx u hu) (step_deg _)
  rw [data_run] at h
  exact h

include hx in
theorem ratio (e : E) (u : List E)
    (hu : ∀ j, 2*((e::u).count j : ℝ) ≤ r.B) :
    |(undo r.t (e::u) (L.weight r.β C)).val x /
       (undo r.t u (L.weight r.β C)).val x - 1| ≤ 300*r.eps ∧
      300*r.eps ≤ 3/8 := by
  have ok : (data L r C hx).fits (Letter.take e::stepWord u) :=
    step_fits L r C hx (e::u) hu
  have h := (data L r C hx).ratio ok (step_deg _)
  rw [← show stepWord (e::u) = Letter.take e::stepWord u from rfl, data_run, data_run] at h
  exact h

end QjBox

/-! ## 11. The four-dimensional oriented periodic faces -/

section QjGeometry

open scoped ContDiff Quaternion
open TraceOverlap.Resolve
namespace Periodic
variable {V : Type} [AddCommGroup V] [DecidableEq V]

abbrev Link (V : Type) := V × Fin 4
abbrev Tile (V : Type) := { q : V × Fin 4 × Fin 4 // q.2.1 < q.2.2 }

structure Axes (V : Type) [AddCommGroup V] where
  step : Fin 4 → V
  live : ∀ i, step i ≠ 0

open Side

variable (a : Axes V)

def square (z : V) (i j : Fin 4) : List (Side (Link V)) :=
  [straight (z,i), straight (z+a.step i,j), Side.back (z+a.step j,i), Side.back (z,j)]

lemma simple_square (z : V) (i j : Fin 4) (h : i < j) :
    distinct (square a z i j) := by
  have hi : z+a.step i ≠ z := by simpa using a.live i
  have hj : z+a.step j ≠ z := by simpa using a.live j
  simp [square,distinct,links,Side.vars,hi,hj,Ne.symm hi,Ne.symm hj,h.ne,h.ne']

def sheet (q : Tile V) : Face (Link V) where
  path := square a q.val.1 q.val.2.1 q.val.2.2
  four := rfl
  simple := simple_square a _ _ _ q.property

lemma hit_square (y : V) (i : Fin 4) (q : Tile V)
    (h : (y,i) ∈ (sheet a q).support) :
    ∃ j : Fin 4, j ≠ i ∧
        (q.val = (y,min i j,max i j) ∨
         q.val = (y-a.step j,min i j,max i j)) := by
  obtain ⟨⟨z,k,l⟩,hk⟩ := q
  change k < l at hk
  simp only [sheet,Face.support,square,links,List.foldr_cons,List.foldr_nil,Side.vars,Finset.mem_union,
    Finset.mem_singleton, Prod.mk.injEq, Finset.notMem_empty, or_false] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨l,hk.ne',Or.inl (by simp [min_eq_left hk.le, max_eq_right hk.le])⟩
  · exact ⟨k,hk.ne,Or.inr (by simp [min_eq_right hk.le, max_eq_left hk.le])⟩
  · exact ⟨l,hk.ne',Or.inr (by simp [min_eq_left hk.le, max_eq_right hk.le])⟩
  · exact ⟨k,hk.ne,Or.inl (by simp [min_eq_right hk.le, max_eq_left hk.le])⟩

variable [Fintype V]

lemma incidence (e : Link V) :
    (Finset.univ.filter (fun q : Tile V => e ∈ (sheet a q).support)).card ≤ 6 := by
  obtain ⟨y,i⟩ := e
  let A := Finset.univ.erase i
  let s := Finset.univ.filter (fun q : Tile V => (y,i) ∈ (sheet a q).support)
  let L := A.image (fun j => (y,min i j,max i j))
  let R := A.image (fun j => (y-a.step j,min i j,max i j))
  have ha : A.card = 3 := by simp [A]
  have h : s.image Subtype.val ⊆ L ∪ R := by
    intro b hb
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨j,hj,hu⟩ := hit_square a y i q (Finset.mem_filter.mp hq).2
    have hm : j ∈ A := by simp [A,hj]
    apply Finset.mem_union.mpr
    rcases hu with hu|hu
    · exact Or.inl (Finset.mem_image.mpr ⟨j,hm,hu.symm⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨j,hm,hu.symm⟩)
  have he := Finset.card_le_card h
  rw [Finset.card_image_of_injective s Subtype.val_injective] at he
  have hL : L.card ≤ A.card := Finset.card_image_le
  have hR : R.card ≤ A.card := Finset.card_image_le
  change s.card ≤ _
  exact (he.trans (Finset.card_union_le _ _)).trans (by omega)

def box : Box (Link V) (Tile V) := ⟨sheet a, incidence a⟩

end Periodic

end QjGeometry

/-! ## 12. Positive inverse factors on the periodic four-dimensional Wilson law -/

section QjTorus

open scoped ContDiff Quaternion
open TraceOverlap.Resolve
namespace Periodic

abbrev Sites (J : ℕ) := Fin 4 → ZMod J

def axes (J : ℕ) [Fact (1 < J)] : Axes (Sites J) where
  step i := Pi.single i 1
  live i := by
    intro h
    have hi := congrFun h i
    simp at hi

variable (J : ℕ) [NeZero J] [Fact (1 < J)]

def plaquette (q : Tile (Sites J)) (x : Config (Link (Sites J))) : ℍ :=
  let z := q.val.1
  let i := q.val.2.1
  let j := q.val.2.2
  x (z,i) * x (z+(axes J).step i,j) *
      star (x (z+(axes J).step j,i)) * star (x (z,j))

lemma trace_word (q : Tile (Sites J)) (x : Config (Link (Sites J))) :
    hol ((box (axes J)).face q).path x = plaquette J q x := by
  simp only [box,sheet,square,hol,List.foldr_cons,List.foldr_nil,Side.asFn,plaquette,mul_one,mul_assoc]

def bare (β : ℝ) : Funct (Link (Sites J)) :=
  (box (axes J)).weight β (-β * Fintype.card (Tile (Sites J)))

lemma bare_formula (β : ℝ) (x : Config (Link (Sites J))) :
    (bare J β).val x =
     exp (-β * ∑ q : Tile (Sites J), (1 - (plaquette J q x).re)) := by
  rw [bare,wilson_at,Finset.sum_sub_distrib]
  simp only [trace_word,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  congr 1
  ring

theorem resolved (r : Parameters) (x : Config (Link (Sites J))) (hx : UnitField x)
    (u : List (Link (Sites J))) (hu : ∀ e, 2*(u.count e : ℝ) ≤ r.B) :
    0 < (undo r.t u (bare J r.β)).val x :=
  positive (box (axes J)) r _ hx u hu

theorem one_more (r : Parameters) (x : Config (Link (Sites J))) (hx : UnitField x)
    (e : Link (Sites J)) (u : List (Link (Sites J)))
    (hu : ∀ j, 2*((e::u).count j : ℝ) ≤ r.B) :
    |(undo r.t (e::u) (bare J r.β)).val x / (undo r.t u (bare J r.β)).val x - 1|
               ≤ 300*r.eps ∧ 300*r.eps ≤ 3/8 :=
  ratio (box (axes J)) r _ hx _ _ hu

def canonical (β : ℝ) (hp : 0 ≤ β) (N : ℕ) (hn : 4 ≤ N) (hb : β ≤ 2*N) :
    Parameters where
  β := β
  B := 2*N
  eps := 1/800
  Bpos := by exact_mod_cast (show 8 ≤ 2*N by omega)
  beta := hp
  betaMax := hb
  small := le_rfl
  ep := by norm_num

/-- A genuine product of inverse resolvent factors on the Wilson density. -/
theorem uniform (β : ℝ) (hp : 0 ≤ β) (N : ℕ) (hn : 4 ≤ N) (hb : β ≤ 2*N)
    (x : Config (Link (Sites J))) (hx : UnitField x)
    (u : List (Link (Sites J))) (hu : ∀ e, u.count e ≤ N) :
    0 < (undo (1/800/(2*(N:ℝ))^2) u (bare J β)).val x := by
  apply resolved J (canonical β hp N hn hb) _ hx u
  intro e
  change 2*(u.count e : ℝ) ≤ 2*N
  gcongr
  exact hu e

end Periodic

end QjTorus

end TraceOverlap.WilsonJets
