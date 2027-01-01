module

public import WilsonDensity
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! Reconstruct the normalized Wilson law by a composition of Markov kernels.
The input is the weak one-link resolvent identity on smooth functions. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TraceOverlap.WilsonJets
variable {Ω E : Type} [MeasurableSpace Ω] [Fintype E] [DecidableEq E]

/-- A measurable realization of the unit configurations. Compactness
and continuity supply integrability in the product Haar application. -/
structure Frame (Ω E : Type) [MeasurableSpace Ω] [Fintype E] where
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  x : Ω → Config E
  unit : ∀ z, UnitField (x z)
  meas : ∀ f : Funct E, Measurable fun z => f.val (x z)
  finite : ∀ f : Funct E, Integrable (fun z => f.val (x z)) μ

namespace Frame
variable (F : Frame Ω E)

def weight (f : Funct E) : Measure Ω :=
  F.μ.withDensity (fun z => ENNReal.ofReal (f.val (F.x z)))

def Pos (f : Funct E) : Prop := ∀ z, 0 < f.val (F.x z)

def normalized (f g : Funct E) : Measure Ω :=
  (F.weight f Set.univ)⁻¹ • F.weight g

omit [DecidableEq E] in
lemma mass {f : Funct E} (hf : F.Pos f) :
    F.weight f Set.univ ≠ 0 ∧ F.weight f Set.univ ≠ ∞ := by
  let := F.prob
  have nn : 0 ≤ᵐ[F.μ] (fun z => f.val (F.x z)) :=
    Filter.Eventually.of_forall fun z => (hf z).le
  have h : Function.support (fun z => f.val (F.x z)) = Set.univ :=
    Set.eq_univ_of_forall fun z => (hf z).ne'
  have pos := (integral_pos_iff_support_of_nonneg_ae nn (F.finite f)).mpr
    (by rw [h, measure_univ]; exact zero_lt_one)
  rw [weight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (F.finite f) nn]
  exact ⟨(ENNReal.ofReal_pos.mpr pos).ne', ENNReal.ofReal_ne_top⟩

/-- The one-link input has no Wilson parameters, no partition function,
and no multi-link assumption. It is only used on the positive cone. -/
def WeakInverse (t : ℝ) (R : E → Kernel Ω Ω) : Prop :=
  ∀ (e : E) (f : Funct E), F.Pos f → F.Pos (invFactor t e f) →
    ∀ s, MeasurableSet s →
    (∫⁻ z, ENNReal.ofReal ((invFactor t e f).val (F.x z)) * R e z s ∂F.μ) =
      ∫⁻ z in s, ENNReal.ofReal (f.val (F.x z)) ∂F.μ

variable {t : ℝ} {R : E → Kernel Ω Ω}

lemma single (h : F.WeakInverse t R) (e : E) (f : Funct E)
    (hf : F.Pos f) (ha : F.Pos (invFactor t e f)) :
    R e ∘ₘ F.weight (invFactor t e f) = F.weight f := by
  ext s hs
  rw [Measure.bind_apply hs (R e).aemeasurable, weight, weight,
    lintegral_withDensity_eq_lintegral_mul _ (F.meas _).ennreal_ofReal
      ((R e).measurable_coe hs), withDensity_apply _ hs]
  exact h e f hf ha s hs

/-- Peel factors in reverse order. -/
def recover (R : E → Kernel Ω Ω) (u : List E) (ν : Measure Ω) : Measure Ω :=
  u.foldr (fun e m => R e ∘ₘ m) ν

omit [Fintype E] [DecidableEq E] in
lemma recover_snoc (u : List E) (e : E) (ν : Measure Ω) :
    recover R (u ++ [e]) ν = recover R u (R e ∘ₘ ν) := by
  simp [recover]

omit [Fintype E] [DecidableEq E] in
lemma recover_mass (hm : ∀ e, IsMarkovKernel (R e)) (u : List E) (ν : Measure Ω) :
    recover R u ν Set.univ = ν Set.univ := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    let := hm e
    change (R e ∘ₘ recover R u ν) Set.univ = _
    rw [Measure.comp_apply_univ, ih]

lemma cancel (h : F.WeakInverse t R) (f : Funct E) (u : List E)
    (hp : ∀ v : List E, (∀ e, v.count e ≤ u.count e) → F.Pos (undo t v f)) :
    recover R u (F.weight (undo t u f)) = F.weight f := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u e ih =>
    have pre : ∀ v : List E, (∀ j, v.count j ≤ u.count j) → F.Pos (undo t v f) := by
      intro v hv
      apply hp
      intro j
      rw [List.count_append]
      exact (hv j).trans (Nat.le_add_right _ _)
    have eq : undo t (u ++ [e]) f = invFactor t e (undo t u f) := by simp [undo]
    have ha := hp (u ++ [e]) (fun _ => le_rfl)
    rw [eq] at ha
    rw [recover_snoc, eq, F.single h e _ (pre u (fun _ => le_rfl)) ha, ih pre]

theorem sample (h : F.WeakInverse t R) (hm : ∀ e, IsMarkovKernel (R e))
    (f : Funct E) (u : List E)
    (hp : ∀ v : List E, (∀ e, v.count e ≤ u.count e) → F.Pos (undo t v f)) :
    IsProbabilityMeasure (F.normalized f (undo t u f)) ∧
    recover R u (F.normalized f (undo t u f)) = F.normalized f f := by
  have hc := F.cancel h f u hp
  have hm' := recover_mass hm u (F.weight (undo t u f))
  rw [hc] at hm'
  obtain ⟨a,b⟩ := F.mass (f := f) (hp [] (by simp))
  constructor
  · constructor
    rw [normalized, Measure.smul_apply, smul_eq_mul, ← hm', ENNReal.inv_mul_cancel a b]
  · have scale (l : List E) (ν : Measure Ω) (c : ℝ≥0∞) :
        recover R l (c • ν) = c • recover R l ν := by
      induction l with
      | nil => rfl
      | cons e l ih =>
        change R e ∘ₘ recover R l (c • ν) = c • (R e ∘ₘ recover R l ν)
        rw [ih, Measure.comp_smul]
    rw [normalized, normalized, scale, hc]

end Frame

namespace Periodic

variable (J : ℕ) [NeZero J] [Fact (1 < J)]

theorem sampling (r : Parameters) (F : Frame Ω (Link (Sites J)))
    (R : Link (Sites J) → Kernel Ω Ω)
    (h : F.WeakInverse r.t R) (hm : ∀ e, IsMarkovKernel (R e))
    (u : List (Link (Sites J))) (hu : ∀ e, 2*(u.count e : ℝ) ≤ r.B) :
    IsProbabilityMeasure (F.normalized (bare J r.β) (undo r.t u (bare J r.β))) ∧
    Frame.recover R u (F.normalized (bare J r.β) (undo r.t u (bare J r.β))) =
      F.normalized (bare J r.β) (bare J r.β) := by
  apply F.sample h hm
  intro v hv z
  apply resolved J r _ (F.unit z)
  intro e
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hv e)) (by norm_num)) (hu e)

end Periodic
end TraceOverlap.WilsonJets
namespace TraceOverlap.WilsonJets

/-- The analytic input is the first moment test at a fully aligned
exterior. Bernoulli's inequality converts it to a cap on mean heat time. -/
theorem noise_cap {β t : ℝ} {N : ℕ} (hb : 1 < 4*β) (ht : 0 ≤ t)
    (hm : 1 - 1/(4*β) ≤ 1/(1+3*t)^N) :
    (N:ℝ)*t ≤ 1/(3*(4*β-1)) := by
  have bp : 0 < 4*β := by linarith
  have lhs : 0 < 1 - 1/(4*β) := by
    rw [sub_pos, div_lt_iff₀ bp]
    linarith
  have pow := one_add_mul_le_pow (show (-2:ℝ) ≤ 3*t by linarith) N
  have p := (mul_le_mul_of_nonneg_left pow lhs.le).trans
    ((le_div_iff₀ (by positivity : 0 < (1+3*t)^N)).mp hm)
  rw [le_div_iff₀ (by linarith : 0 < 3*(4*β-1))]
  have bpos : 0 < β := by linarith
  rw [show 1-1/(4*β) = (4*β-1)/(4*β) by field_simp, div_mul_eq_mul_div, div_le_iff₀ bp] at p
  linarith

/-- Pointwise geometric upper and lower bounds for the squared chord
as a function of the mean gamma time. -/
theorem chord_bounds {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    6*N*t/(1+3*N*t) ≤ 2*(1-1/(1+3*t)^N) ∧
    2*(1-1/(1+3*t)^N) ≤ 6*N*t := by
  constructor
  · have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 3*t by linarith) N
    have p : 1+3*N*t ≤ (1+3*t)^N := by linarith
    have r := one_div_le_one_div_of_le (by positivity) p
    calc
      _ = 2*(1-1/(1+3*N*t)) := by field_simp; ring
      _ ≤ _ := by linarith
  · induction N with
    | zero => simp
    | succ n ih =>
      have d : 1 ≤ (1+3*t)^(n+1) := one_le_pow₀ (by linarith)
      have s : 1/(1+3*t)^n - 1/(1+3*t)^(n+1) = 3*t/(1+3*t)^(n+1) := by
        rw [pow_succ]; field_simp; ring
      have b : 3*t/(1+3*t)^(n+1) ≤ 3*t :=
        div_le_self (by positivity) d
      push_cast
      linarith

end TraceOverlap.WilsonJets
