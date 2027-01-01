module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Positive simultaneous inverse factors from the bounded-jet hypotheses

The algebraic proof of the paper does not use a cluster expansion.
Instead it propagates a pointwise bound on arbitrary differential words
and derivatives of marked coefficients. See LEAN.md for the dictionary.
-/

open Set Filter Topology Real
noncomputable section
namespace TraceOverlap.Resolve

/-! ## 1. Algebraic jet data and inverse factors -/

section DvInput

/-- The bounds are deliberately stated for a real commutative algebra.
The intended elements of F are smooth functions, evaluated at any point.
The data include product rules, the Casimir commutation and bounded jets
on a face, but no sign constraint on any differentiated density. -/
structure Model (E F : Type) [CommRing F] [Algebra ℝ F] where
  B : ℝ
  β : ℝ
  eps : ℝ
  Bpos : 8 ≤ B
  beta : 0 ≤ β
  betaMax : β ≤ B
  small : eps ≤ 1 / 800
  ep : 0 < eps
  val : F →ₐ[ℝ] ℝ
  p : F
  pos : 0 < val p
  d : E → Fin 3 → F →ₗ[ℝ] F
  a : E → F →ₗ[ℝ] F
  deriv : ∀ e i x y, d e i (x*y) = d e i x * y + x * d e i y
  inverse : ∀ e x, a e x = x - (eps / B^2) • ∑ i, d e i (d e i x)
  commute : ∀ e f i x, d e i (a f x) = a f (d e i x)
  jets : Finset E → Set F
  bound : ∀ S x, x ∈ jets S → |val x| ≤ 1
  stable : ∀ S x, x ∈ jets S → ∀ e i, d e i x ∈ jets S
  outside : ∀ S x, x ∈ jets S → ∀ e, e ∉ S → ∀ i, d e i x = 0
  logDeriv : ∀ e i, ∃ g : Fin 6 → F,
    (∀ k, ∃ S, S.card ≤ 4 ∧ g k ∈ jets S) ∧
      d e i p = β • ∑ k, g k * p

variable {E F : Type} [CommRing F] [Algebra ℝ F] (M : Model E F)

namespace Model

def step : ℝ := M.eps / M.B^2
def size : ℝ := 10 * M.B
def fee : ℝ := 1 + 1/M.size

lemma B_pos : 0 < M.B := lt_of_lt_of_le (by norm_num) M.Bpos
lemma step_pos : 0 < M.step := div_pos M.ep (pow_pos M.B_pos _)
lemma size_pos : 0 < M.size := mul_pos (by norm_num) M.B_pos
lemma fee_one : 1 ≤ M.fee := le_add_of_nonneg_right (div_pos one_pos M.size_pos).le
lemma fee_pos : 0 < M.fee := lt_of_lt_of_le one_pos M.fee_one

lemma both (e f : E) (x : F) : M.a e (M.a f x) = M.a f (M.a e x) := by
  rw [M.inverse e, M.inverse e x, map_sub, map_smul, map_sum]
  simp only [M.commute]

lemma second (e : E) (i : Fin 3) (x y : F) :
    M.d e i (M.d e i (x*y)) =
    x * M.d e i (M.d e i y) +
      (M.d e i (M.d e i x) * y + (2:ℝ) • (M.d e i x * M.d e i y)) := by
  rw [M.deriv, map_add, M.deriv, M.deriv, two_smul]
  ring

lemma pair (e : E) (x y : F) :
    M.a e (x*y) = x * M.a e y - M.step •
       ∑ i, (M.d e i (M.d e i x) * y + (2:ℝ) • (M.d e i x * M.d e i y)) := by
  rw [M.inverse, M.inverse, mul_sub, mul_smul_comm, Finset.mul_sum]
  simp only [M.second, Finset.sum_add_distrib, smul_add, step]
  abel

end Model

end DvInput

/-! ## 2. Operator words and their local loads -/

section DvWord

inductive Letter (E : Type)
  | delta (e : E) (i : Fin 3)
  | take (e : E)

abbrev Word (E : Type) := List (Letter E)

variable {E : Type}

namespace Letter

def code : Letter E → E
  | delta e _ => e
  | take e => e

def cost : Letter E → ℕ
  | delta .. => 1
  | take .. => 2

def order : Letter E → ℕ
  | delta .. => 1
  | take .. => 0

def hit (S : Finset E) (x : Letter E) : ℕ := by
  classical
  exact if x.code ∈ S then x.cost else 0

lemma hit_yes (S : Finset E) {x : Letter E} (h : x.code ∈ S) : hit S x = x.cost := by
  classical
  exact ite_eq_left h

lemma hit_no (S : Finset E) {x : Letter E} (h : x.code ∉ S) : hit S x = 0 := by
  classical
  exact ite_eq_right h

end Letter

open Letter

def load (w : Word E) := (w.map cost).sum
def deg (w : Word E) := (w.map order).sum
def work (S : Finset E) (w : Word E) := (w.map (hit S)).sum

@[simp] lemma load_cons (x : Letter E) (w : Word E) : load (x::w) = x.cost + load w := by
  simp [load]
@[simp] lemma deg_cons (x : Letter E) (w : Word E) : deg (x::w) = x.order + deg w := by
  simp [deg]
@[simp] lemma work_cons (S : Finset E) (x : Letter E) (w : Word E) :
    work S (x::w) = hit S x + work S w := by simp [work]

@[simp] lemma load_append (u w : Word E) : load (u++w) = load u + load w := by
  simp [load]
@[simp] lemma deg_append (u w : Word E) : deg (u++w) = deg u + deg w := by
  simp [deg]
@[simp] lemma work_append (S : Finset E) (u w : Word E) :
    work S (u++w) = work S u + work S w := by simp [work]
@[simp] lemma empty_load : load ([] : Word E) = 0 := rfl
@[simp] lemma empty_deg : deg ([] : Word E) = 0 := rfl
@[simp] lemma empty_work (S : Finset E) : work S [] = 0 := rfl

lemma hit_delta (S : Finset E) {e : E} (he : e ∈ S) (i : Fin 3) :
    hit S (delta e i) = 1 := hit_yes S he
lemma hit_take (S : Finset E) {e : E} (he : e ∈ S) :
    hit S (take e) = 2 := hit_yes S he
lemma hit_two (S : Finset E) (e : E) (i : Fin 3) :
    hit S (delta e i) + hit S (delta e i) = hit S (take e) := by
  by_cases h : e ∈ S
  · rw [hit_delta S h, hit_take S h]
  · rw [hit_no S (x:=delta e i) h, hit_no S (x:=take e) h]

namespace Model
variable {F : Type} [CommRing F] [Algebra ℝ F] (M : Model E F)

def op : Letter E → F →ₗ[ℝ] F
  | delta e i => M.d e i
  | take e => M.a e

def run (w : Word E) : F →ₗ[ℝ] F :=
  w.foldr (fun x (r : F →ₗ[ℝ] F) => r.comp (M.op x)) LinearMap.id

def clean (w : Word E) : F →ₗ[ℝ] F :=
  w.foldr (fun x (r : F →ₗ[ℝ] F) =>
    match x with
    | delta .. => r
    | take e => r.comp (M.a e)) LinearMap.id

lemma clean_d (e : E) (i : Fin 3) (w : Word E) :
    M.clean (delta e i :: w) = M.clean w := rfl

lemma clean_a (e : E) (w : Word E) :
    M.clean (take e :: w) = (M.clean w).comp (M.a e) := rfl

def pureVal (w : Word E) : ℝ := M.val (M.clean w M.p)

/-- Each order unit at a link charges any one face containing it. -/
def fits (w : Word E) : Prop :=
  ∀ S : Finset E, S.card ≤ 4 → (work S w : ℝ) ≤ 4*M.B

lemma fits_tail (x : Letter E) {w : Word E} (h : M.fits (x::w)) : M.fits w := by
  intro S hS
  apply le_trans _ (h S hS)
  exact_mod_cast (show work S w ≤ work S (x::w) from by rw [work_cons]; omega)

lemma fits_swap (u v : Word E) (h : M.fits (u++v)) : M.fits (v++u) := by
  intro S hS
  rw [work_append, Nat.add_comm, ← work_append]
  exact h S hS

end Model

end DvWord

/-! ## 3. Commuting the inverse factors through ordered derivatives -/

section DvRun

open Letter
namespace Model
variable {E F : Type} [CommRing F] [Algebra ℝ F] (M : Model E F)

@[simp] lemma run_nil (y : F) : M.run [] y = y := rfl
@[simp] lemma run_cons (x : Letter E) (w : Word E) (y : F) :
    M.run (x::w) y = M.run w (M.op x y) := rfl

lemma run_append (u w : Word E) (y : F) :
    M.run (u++w) y = M.run w (M.run u y) := by
  induction u generalizing y with
  | nil => rfl
  | cons x u ih => rw [List.cons_append, run_cons, ih, run_cons]

lemma clean_append (u w : Word E) (y : F) :
    M.clean (u++w) y = M.clean w (M.clean u y) := by
  induction u generalizing y with
  | nil => rfl
  | cons x u ih =>
    cases x <;> simp only [List.cons_append, clean_a, clean_d, LinearMap.comp_apply, ih]

lemma through (e : E) (w : Word E) (y : F) :
    M.run w (M.a e y) = M.a e (M.run w y) := by
  induction w generalizing y with
  | nil => rfl
  | cons x w ih =>
    rw [run_cons, run_cons]
    have q : M.op x (M.a e y) = M.a e (M.op x y) := by
      cases x with
      | delta j i => exact M.commute _ _ _ _
      | take j => exact M.both _ _ _
    rw [q, ih]

lemma clean_through (e : E) (w : Word E) (y : F) :
    M.clean w (M.a e y) = M.a e (M.clean w y) := by
  induction w generalizing y with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | delta j i => exact ih y
    | take j =>
      change M.clean w (M.a j (M.a e y)) = M.a e (M.clean w (M.a j y))
      rw [M.both j e, ih]

@[simp] lemma pure_delta (u w : Word E) (e : E) (i : Fin 3) :
    M.pureVal (u ++ delta e i :: w) = M.pureVal (u++w) := by
  simp only [pureVal, clean_append, clean_d]

lemma pure_take (u w : Word E) (e : E) :
    M.pureVal (u ++ take e :: w) = M.pureVal (take e :: (u++w)) := by
  simp only [pureVal, clean_append, clean_a, LinearMap.comp_apply, clean_through]

lemma unmarked {w : Word E} (h : deg w = 0) (y : F) : M.run w y = M.clean w y := by
  induction w generalizing y with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | delta j i => simp [order] at h
    | take j =>
      simp only [deg_cons, order, zero_add] at h
      exact ih h (M.a j y)

lemma first {w : Word E} (h : 0 < deg w) :
    ∃ (e : E) (i : Fin 3) (v : Word E),
     (∀ y, M.run w y = M.run v (M.d e i y)) ∧
     M.clean w M.p = M.clean v M.p ∧ deg w = 1 + deg v ∧
     load w = 1 + load v ∧ (∀ S, work S v ≤ work S w) := by
  induction w with
  | nil => simp at h
  | cons x w ih =>
    cases x with
    | delta e i =>
      refine ⟨e, i, w, fun _ => rfl, rfl, ?_, ?_, ?_⟩
      · simp [order]
      · simp [cost]
      · intro S; rw [work_cons]; omega
    | take a =>
      simp only [deg_cons, order, zero_add] at h
      obtain ⟨e,i,v,hv,hp,hd,hl,hw⟩ := ih h
      refine ⟨e,i,take a :: v,?_,?_,?_,?_,?_⟩
      · intro y
        simp only [run_cons, op, through, hv, M.commute]
      · have q (u : Word E) : M.clean (take a :: u) M.p = M.a a (M.clean u M.p) :=
          M.clean_through a u M.p
        rw [q,q,hp]
      · simp [order, hd]
      · simp only [load_cons, hl]; omega
      · intro S; simp only [work_cons]; exact Nat.add_le_add_left (hw S) _

end Model

end DvRun

/-! ## 4. Cost of a derivative striking a marked face -/

section DvCost

open Letter
namespace Model
variable {E F : Type} [CommRing F] [Algebra ℝ F] (M : Model E F)

lemma price : 3*M.step*M.size^2 = 300*M.eps := by
  have h := M.B_pos
  unfold step size
  field_simp
  ring

lemma fee_times : M.fee*M.size = M.size + 1 := by
  have h := M.size_pos
  unfold fee
  field_simp

lemma fee_step : 1 + 6*M.step*(1 + 2*M.size) ≤ M.fee^2 := by
  have h := M.size_pos
  have h' : 6*M.step*M.size^2 ≤ 1 := by
    linarith only [M.price, M.small]
  apply le_of_mul_le_mul_right _ (pow_pos h 2)
  rw [← mul_pow, M.fee_times]
  nlinarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ 1+2*M.size by positivity)]

lemma fee_limit {m : ℕ} (h : (m:ℝ) ≤ 4*M.B) : M.fee^m ≤ 5/3 := by
  have h1 := M.size_pos
  have h2 : M.fee ≤ exp (1/M.size) := by
    rw [fee, add_comm]
    exact Real.add_one_le_exp _
  apply (pow_le_pow_left₀ M.fee_pos.le h2 m).trans
  rw [← Real.exp_nat_mul]
  have h3 : (m:ℝ) * (1/M.size) ≤ 2/5 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ h1]
    unfold size
    linarith only [h]
  apply (Real.exp_le_exp.mpr h3).trans
  apply (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 2/5)
    (by norm_num)).trans
  norm_num

lemma fee_single {x y v : ℝ} (h : |x| ≤ M.size*v) (g : |y| ≤ v) :
    |x+y| ≤ M.fee*(M.size*v) := by
  rw [← mul_assoc, M.fee_times]
  apply (abs_add_le x y).trans
  linarith only [h,g]

lemma fee_double {x v : ℝ} (y z : Fin 3 → ℝ) (hv : 0 ≤ v) (h : |x| ≤ v)
    (hy : ∀ i, |y i| ≤ 2*v) (hz : ∀ i, |z i| ≤ 2*M.size*v) :
    |x - M.step * ∑ i, (y i + 2*z i)| ≤ M.fee^2*v := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos M.step_pos]
  have hu : |∑ i, (y i + 2*z i)| ≤ 6*(1+2*M.size)*v := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have he (i : Fin 3) : |y i + 2*z i| ≤ 2*v+2*(2*M.size*v) := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [hy i, hz i]
    apply (Finset.sum_le_sum (fun i _ => he i)).trans
    simp
    linarith
  apply (add_le_add h (mul_le_mul_of_nonneg_left hu M.step_pos.le)).trans
  linarith only [mul_le_mul_of_nonneg_right M.fee_step hv]

end Model

end DvCost

/-! ## 5. Induction invariant on every shorter word -/

section DvScope

open Letter
namespace Model
variable {E F : Type} [CommRing F] [Algebra ℝ F] (M : Model E F)

def Ok (n : ℕ) (w : Word E) : Prop := M.fits w ∧ load w ≤ n

def radius (w : Word E) : ℝ := M.size ^ deg w * M.pureVal w

structure Estimates (n : ℕ) : Prop where
  positive : ∀ w, M.Ok n w → 0 < M.pureVal w
  smaller : ∀ e w, M.Ok n (take e :: w) →
            M.pureVal w ≤ 2*M.pureVal (take e :: w)
  mixed : ∀ w, M.Ok n w → |M.val (M.run w M.p)| ≤ M.radius w

variable {M} {n : ℕ} {u w : Word E} {e : E}

lemma Ok.flip (h : M.Ok n (u++w)) : M.Ok n (w++u) := by
  refine ⟨M.fits_swap _ _ h.1,?_⟩
  rw [load_append, Nat.add_comm, ← load_append]
  exact h.2

lemma Ok.tail {x : Letter E} (h : M.Ok n (x::w)) : M.Ok n w := by
  refine ⟨M.fits_tail _ h.1,?_⟩
  have hh := h.2
  rw [load_cons] at hh
  omega

lemma Ok.skip {x : Letter E} (h : M.Ok n (u++x::w)) : M.Ok n (u++w) := by
  have he := h.flip
  rw [List.cons_append] at he
  exact he.tail.flip

lemma Ok.double (h : M.Ok n (u++take e::w)) (i : Fin 3) :
    M.Ok n (u++delta e i::delta e i::w) := by
  constructor
  · intro S hS
    rw [work_append, work_cons, work_cons, ← Nat.add_assoc (hit _ _), hit_two,
        ← work_cons, ← work_append]
    exact h.1 S hS
  · have hh := h.2
    simp only [load_append,load_cons,cost] at hh ⊢
    omega

lemma Ok.cons_front (h : M.Ok n (u++take e::w)) : M.Ok n (take e :: (u++w)) := by
  constructor
  · intro S hS
    convert h.1 S hS using 2
    simp only [work_append,work_cons]
    omega
  · have hh := h.2
    simp only [load_append,load_cons] at hh ⊢
    omega

lemma Estimates.nn (b : M.Estimates n) (h : M.Ok n w) : 0 ≤ M.radius w :=
  mul_nonneg (pow_pos M.size_pos _).le (b.positive w h).le

lemma Estimates.cut (b : M.Estimates n) (h : M.Ok n (u++take e::w)) :
    M.radius (u++w) ≤ 2 * M.radius (u++take e::w) := by
  have hu := b.smaller _ _ h.cons_front
  rw [← M.pure_take] at hu
  simp only [radius, deg_append, deg_cons, order, zero_add]
  rw [← mul_assoc, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (pow_pos M.size_pos _).le

lemma radius_delta (M : Model E F) (u w : Word E) (e : E) (i : Fin 3) :
    M.radius (u++delta e i::w) = M.size*M.radius (u++w) := by
  simp only [radius, pure_delta, deg_append, deg_cons, order, pow_add,pow_one]
  ring

/-- Bound after commuting a smooth coefficient, supported on S, past w. -/
def Move (M : Model E F) (n : ℕ) (S : Finset E) (w : Word E) : Prop :=
  ∀ (u : Word E) (f : F), f ∈ M.jets S → M.Ok n (u++w) →
    |M.val (M.run w (f * M.run u M.p))| ≤ M.fee ^ work S w * M.radius (u++w)

lemma move_nil (b : M.Estimates n) (S : Finset E) : M.Move n S [] := by
  intro u f hf h
  simp only [List.append_nil] at h
  simp only [run_nil,map_mul,abs_mul,empty_work,pow_zero,one_mul,List.append_nil]
  exact (mul_le_of_le_one_left (abs_nonneg _) (M.bound _ _ hf)).trans (b.mixed _ h)

end Model

end DvScope

/-! ## 6. Leibniz estimates against one marked face -/

section DvSlide

open Letter
namespace Model
variable {E F : Type} [CommRing F] [Algebra ℝ F] (M : Model E F)

variable {M} {n : ℕ} {S : Finset E} {w : Word E} {e : E}

lemma Move.direct (b : M.Move n S w) (u : Word E) (x : Letter E)
    (f : F) (hf : f ∈ M.jets S) (h : M.Ok n (u++x::w)) :
    |M.val (M.run w (f * M.op x (M.run u M.p)))| ≤
         M.fee ^ work S w * M.radius (u++x::w) := by
  have h' : M.Ok n ((u++[x])++w) := by simpa using h
  have hh := b _ _ hf h'
  simpa only [List.append_assoc, List.singleton_append,
    M.run_append u [x], run_cons, run_nil] using hh

lemma Move.miss (b : M.Move n S w) (x : Letter E) (he : x.code ∉ S) :
    M.Move n S (x::w) := by
  intro u f hf h
  have hm (y : F) : M.op x (f*y) = f*M.op x y := by
    cases x with
    | delta e i =>
      simp only [op, M.deriv e i f, M.outside S f hf e he, zero_mul, zero_add]
    | take e =>
      rw [op, M.pair]
      simp only [M.outside S f hf e he,map_zero,zero_mul,smul_zero, add_zero,
        Finset.sum_const_zero,sub_zero]
  rw [run_cons,hm,work_cons,hit_no S he,zero_add]
  exact b.direct u x f hf h

lemma Move.derivative (b : M.Move n S w) (he : e ∈ S) (i : Fin 3) :
    M.Move n S (delta e i :: w) := by
  intro u f hf h
  have h1 := b.direct u _ _ hf h
  rw [M.radius_delta, mul_left_comm] at h1
  have h2 := b _ _ (M.stable S _ hf e i) h.skip
  rw [run_cons, op, M.deriv, map_add,map_add, add_comm]
  rw [work_cons,hit_delta _ he, pow_add,pow_one, M.radius_delta]
  rw [mul_assoc, mul_left_comm (M.fee ^ _)]
  exact M.fee_single h1 h2

lemma Move.strike (b : M.Move n S w) (q : M.Estimates n)
    (he : e ∈ S) : M.Move n S (take e :: w) := by
  intro u f hf h
  let v := M.fee ^ work S w * M.radius (u ++ take e :: w)
  let y := M.run u M.p
  let F1 (z : F) := M.val (M.run w z)
  let g (i : Fin 3) := F1 (M.d e i (M.d e i f) * y)
  let z (i : Fin 3) := F1 (M.d e i f * M.d e i y)
  have hb := q.cut h
  have hp := (pow_pos M.fee_pos (work S w)).le
  have hg (i : Fin 3) : |g i| ≤ 2*v := by
    apply (b _ _ (M.stable S _ (M.stable S f hf e i) e i) h.skip).trans
    unfold v
    rw [mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left hb hp
  have hz (i : Fin 3) : |z i| ≤ 2*M.size*v := by
    have h2 := b.direct u _ _ (M.stable S _ hf e i) (h.double i).skip
    rw [M.radius_delta] at h2
    apply h2.trans
    have hi := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hb M.size_pos.le) hp
    unfold v
    linarith only [hi]
  have hd := b.direct u _ f hf h
  have hu := M.fee_double g z (mul_nonneg hp (q.nn h)) hd hg hz
  rw [run_cons,op,M.pair,map_sub,map_sub,map_smul,map_smul,map_sum,map_sum,
    work_cons,hit_take _ he,pow_add,mul_assoc]
  simp only [map_add,map_smul,smul_eq_mul]
  exact hu

lemma move_all (q : M.Estimates n) (S : Finset E) (w : Word E) :
    M.Move n S w := by
  induction w with
  | nil => exact move_nil q S
  | cons x w ih =>
    by_cases h : x.code ∈ S
    · cases x with
      | take e => exact ih.strike q h
      | delta e i => exact ih.derivative h i
    · exact ih.miss x h

end Model

end DvSlide

/-! ## 7. Closing the jet induction before proving positivity -/

section DvSharp

open Letter
namespace Model
variable {E F : Type} [CommRing F] [Algebra ℝ F] (M : Model E F)

variable {M} {n : ℕ} {w : Word E}

lemma Estimates.derivative (q : M.Estimates n) (h : M.Ok n w) (e : E) (i : Fin 3) :
    |M.val (M.run w (M.d e i M.p))| ≤ M.size * M.radius w := by
  obtain ⟨g,hg,eq⟩ := M.logDeriv e i
  have bound (j : Fin 6) :
      |M.val (M.run w (g j*M.p))| ≤ (5/3)*M.radius w := by
    obtain ⟨S,hS,hj⟩ := hg j
    have e1 := move_all q S w [] _ hj (by simpa using h)
    simp only [run_nil,List.nil_append] at e1
    exact e1.trans (mul_le_mul_of_nonneg_right (M.fee_limit (h.1 S hS)) (q.nn h))
  rw [eq, map_smul, map_smul, smul_eq_mul, map_sum,map_sum,abs_mul,abs_of_nonneg M.beta]
  have hi := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (s:=Finset.univ) (fun j _ => bound j))
  apply (mul_le_mul_of_nonneg_left hi M.beta).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold size
  linarith only [mul_le_mul_of_nonneg_right M.betaMax (q.nn h)]

lemma Estimates.up (q : M.Estimates n) (h : M.Ok (n+1) w)
    (hd : 0 < deg w) : |M.val (M.run w M.p)| ≤ M.radius w := by
  obtain ⟨e,i,v,hv,hp,hg,hl,hw⟩ := M.first hd
  have hx : M.Ok n v := by
    refine ⟨fun S hs => le_trans ?_ (h.1 S hs), ?_⟩
    · exact_mod_cast hw S
    · have := h.2
      omega
  rw [hv]
  apply (q.derivative hx e i).trans
  unfold radius pureVal
  rw [hp,hg,pow_add,pow_one,mul_assoc]

lemma Estimates.added (q : M.Estimates n) {e : E}
    (h : M.Ok (n+1) (take e::w)) :
    |M.pureVal (take e::w) - M.pureVal w| ≤ 300*M.eps*M.pureVal w := by
  let v := w.filter (fun a => decide (a.order = 0))
  have trim (u : Word E) :
      let r := u.filter (fun a => decide (a.order = 0))
      M.clean r = M.clean u ∧ deg r = 0 ∧ load r ≤ load u ∧
           ∀ S, work S r ≤ work S u := by
    induction u with
    | nil => simp
    | cons x u ih =>
      dsimp only at ih ⊢
      cases x with
      | take a =>
        simp only [List.filter_cons,show (take a).order = 0 from rfl,decide_true,↓reduceIte,
          clean_a,ih.1,deg_cons, ih.2.1, zero_add,load_cons,work_cons]
        exact ⟨trivial,trivial,Nat.add_le_add_left ih.2.2.1 _,
          fun S => Nat.add_le_add_left (ih.2.2.2 S) _⟩
      | delta a i =>
        simp only [List.filter_cons,order,one_ne_zero,decide_false,Bool.false_eq_true,
          ↓reduceIte,clean_d,load_cons,work_cons]
        exact ⟨ih.1,ih.2.1,ih.2.2.1.trans (Nat.le_add_left _ _),
          fun S => (ih.2.2.2 S).trans (Nat.le_add_left _ _)⟩
  obtain ⟨hc,hd,hl,hw⟩ := trim w
  have ht : M.Ok (n+1) (take e::v) := by
    refine ⟨fun S hS => le_trans ?_ (h.1 S hS), ?_⟩
    · exact_mod_cast (show work S (take e :: v) ≤ work S (take e::w) by
        simp only [work_cons]; exact Nat.add_le_add_left (hw S) _)
    · exact (show load (take e::v) ≤ load (take e::w) by
        simp only [load_cons]; exact Nat.add_le_add_left hl _).trans h.2
  have hz : M.clean v = M.clean w := hc
  have he (i : Fin 3) :
      |M.val (M.run v (M.d e i (M.d e i M.p)))| ≤ M.size^2*M.pureVal w := by
    have hu := ht.double (u:=[]) i
    have hv := q.up hu (by simp [order])
    simpa only [List.nil_append,run_cons,op,radius,pureVal,clean_d,hz,deg_cons,order,
      show deg v = 0 from hd, Nat.add_zero, Nat.reduceAdd] using hv
  have heq : M.pureVal (take e :: w) = M.val (M.run v (M.a e M.p)) := by
    rw [M.unmarked hd,hz]
    rfl
  have heq2 : M.pureVal w = M.val (M.run v M.p) := by
    rw [M.unmarked hd,hz]
    rfl
  rw [heq,M.inverse,map_sub,map_sub,map_smul,map_smul,map_sum,map_sum,← heq2,
    sub_right_comm,sub_self,zero_sub,abs_neg,smul_eq_mul,abs_mul]
  rw [← show M.step = M.eps / M.B ^ 2 from rfl,abs_of_pos M.step_pos]
  apply (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ => he i))) M.step_pos.le).trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [congrArg (fun x => x * M.pureVal w) M.price]

end Model

end DvSharp

/-! ## 8. Uniform positivity at every legal inverse word -/

section DvPositive

open Letter
namespace Model
variable {E F : Type} [CommRing F] [Algebra ℝ F] (M : Model E F)

variable {M} {n : ℕ} {w : Word E}

lemma Ok.lower {x : Letter E} (h : M.Ok (n+1) (x::w)) : M.Ok n w := by
  refine ⟨h.tail.1,?_⟩
  have q := h.2
  cases x <;> simp only [load_cons,cost] at q <;> omega

lemma Estimates.split (b : M.Estimates n) {e : E} (h : M.Ok (n+1) (take e :: w)) :
    M.pureVal w ≤ 2 * M.pureVal (take e :: w) := by
  have hn := b.positive _ h.lower
  have q := (abs_le.mp (b.added h)).1
  linarith only [q,hn,mul_le_mul_of_nonneg_right M.small hn.le]

lemma Estimates.advance (b : M.Estimates n) : M.Estimates (n+1) := by
  have hpos (u : Word E) (h : M.Ok (n+1) u) : 0 < M.pureVal u := by
    cases u with
    | nil => exact M.pos
    | cons x u =>
      have hi := b.positive u h.lower
      cases x with
      | delta e i => exact hi
      | take e => exact pos_of_mul_pos_right (hi.trans_le (b.split h)) (by norm_num)
  refine ⟨hpos, fun _ _ h => b.split h, ?_⟩
  intro u h
  rcases Nat.eq_zero_or_pos (deg u) with hd | hd
  · rw [M.unmarked hd, radius,hd,pow_zero,one_mul]
    exact (abs_of_pos (hpos _ h)).le
  · exact b.up h hd

variable (M)

lemma base : M.Estimates 0 := by
  have zero (u : Word E) (h : M.Ok 0 u) : u = [] := by
    have hu := h.2
    cases u with
    | nil => rfl
    | cons x u => cases x <;> simp [cost] at hu
  constructor
  · intro u h
    rw [zero _ h]
    exact M.pos
  · intro e u h
    have hz := zero _ h
    contradiction
  · intro u h
    rw [zero _ h, run_nil,radius,empty_deg,pow_zero,one_mul,abs_of_pos M.pos]
    exact le_rfl

lemma complete (m : ℕ) : M.Estimates m := by
  induction m with
  | zero => exact M.base
  | succ _ ih => exact ih.advance

/-- Uniform positivity and all mixed derivative estimates, at an arbitrary point. -/
theorem jets_bound (hw : M.fits w) : 0 < M.pureVal w ∧
    |M.val (M.run w M.p)| ≤ (10*M.B) ^ deg w * M.pureVal w := by
  have q := M.complete (load w)
  exact ⟨q.positive _ ⟨hw,le_rfl⟩, q.mixed _ ⟨hw, le_rfl⟩⟩

theorem density (hw : M.fits w) (h : deg w = 0) : 0 < M.val (M.run w M.p) := by
  rw [M.unmarked h]
  exact (M.jets_bound hw).1

theorem ratio {e : E} (hw : M.fits (take e :: w)) (h : deg w = 0) :
    |M.val (M.run (take e::w) M.p) / M.val (M.run w M.p) - 1| ≤ 300*M.eps ∧
    300*M.eps ≤ 3/8 := by
  have ha := M.density (M.fits_tail _ hw) h
  let hl := load (take e::w)
  have he := (M.complete hl).added (w:=w) (e:=e)
    ⟨hw,Nat.le_succ _⟩
  rw [← div_self ha.ne', ← sub_div, abs_div, abs_of_pos ha, div_le_iff₀ ha,
      M.unmarked h, M.unmarked (w:=take e::w) (by simp [order,h])]
  exact ⟨he, by linarith only [M.small]⟩

end Model

end DvPositive

end TraceOverlap.Resolve
