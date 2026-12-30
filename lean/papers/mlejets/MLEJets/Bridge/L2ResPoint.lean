import MLEJets.Bridge.L2ResSymb
import MLEJets.DeriveResPoint

/-!
# Pointwise symbol bounds on `𝒰ₙ × H`, `L²(C_h)` form

Mirror of `MLEJets.DeriveResPoint` (`FinRep`) for the paper's representation `V ⊂ L²(νₙ)` (`L2Rep`). The (N) and (E)
hypotheses are pointwise in the frequency, so the finite mean-value lemmas (`abs_r_sub_r0_le`, `abs_dr_sub_dr0_le`,
`norm_Lη_sub_le`, `abs_mixed_sub_le`, `abs_dr0_sub_le`) are reused verbatim at each point `x` through the
one-frequency representation `L2Rep.atPt x` (no observations, `K = 1`, the symbols evaluated at `x`).

* `L2Rep.HN1on`, `L2Rep.HNmixOn`: the first-order and mixed bounds of (N) on `𝒰ₙ × H`, pointwise in `x`;
* `L2Rep.atPt`: the one-frequency `FinRep` at `x`;
* `L2Rep.abs_r_sub_le_of_HN1on`: `|r_{u,η} - r_{u,η₀}| ≤ K w(ρ)` (integrating (N) in `η`);
* `L2Rep.symbol_bounds`: the six symbol bounds of the proof of (d) on `{‖u‖ ≤ T} × H`, at every `x`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix MLEJets.DeriveRes

set_option linter.unusedSectionVars false

namespace L2Rep

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]
  (R : L2Rep q N m X)

/-- **First-order bound of (N) for `r` in `η` on `𝒰ₙ × H`, `L²` form** (as `FinRep.HN1on`, pointwise in `x`). -/
def HN1on (w : ℝ → ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) : Prop :=
  ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ x, ∃ L : N → N →L[ℝ] ℝ, ∀ η ∈ H,
    HasFDerivWithinAt (fun e => R.r n u e x) (L η) H η ∧ ‖L η‖ ≤ Cn * w (R.ρ n x)

/-- **Mixed bound of (N) on `𝒰ₙ × H`, `L²` form** (as `FinRep.HNmixOn`, pointwise in `x`), for a field
`Lη n u η x = ∂_η r_{u,η}(x)`. -/
def HNmixOn (w : ℝ → ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N)
    (Lη : ℕ → (Fin q → ℝ) → N → X → N →L[ℝ] ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x,
    HasFDerivWithinAt (fun e => R.r n u e x) (Lη n u η x) H η ∧
    ∃ Lm : (Fin q → ℝ) →L[ℝ] N →L[ℝ] ℝ, HasFDerivWithinAt (fun v => Lη n v η x) Lm (𝒰 n) u ∧
      ∀ a, ‖Lm (Pi.single a 1)‖ ≤ R.M n a x * w (R.ρ n x)

/-- **The one-frequency finite representation at `x`**: no observations (`m = 0`), one frequency, the symbols,
derivatives, envelopes and radius of `R` evaluated at `x`. -/
noncomputable def atPt (x : X) : FinRep q N (fun _ => 0) where
  K := fun _ => 1
  Φ := fun _ => 0
  Φ_iso := fun _ => by ext i; exact i.elim0
  η₀ := R.η₀
  r := fun n u η _ => R.r n u η x
  r_zero := fun n _ => R.r_zero n x
  Dr := fun n u η _ => R.Dr n u η x
  D2r := fun n a u η _ => R.D2r n a u η x
  μ := fun _ _ => 0
  M := fun n a _ => R.M n a x
  ρ := fun n _ => R.ρ n x

/-- **Integrating (N) in `η`**, `L²` form: with `H` convex, `η₀ ∈ H` and `‖η - η₀‖ ≤ D` on `H`,
`|r_{u,η} - r_{u,η₀}| ≤ |C|D w(ρ)`. -/
theorem abs_r_sub_le_of_HN1on {w : ℝ → ℝ} (hw0 : ∀ x, 0 ≤ w x) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (hH : Convex ℝ H) (h0 : R.η₀ ∈ H) {D : ℝ} (hD : ∀ η ∈ H, ‖η - R.η₀‖ ≤ D) (hN : R.HN1on w 𝒰 H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x,
      |R.r n u η x - R.r n u R.η₀ x| ≤ K * w (R.ρ n x) := by
  obtain ⟨Cn, hev⟩ := hN
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD _ h0)
  refine ⟨|Cn| * D, by positivity, ?_⟩
  filter_upwards [hev] with n hn u hu η hη x
  obtain ⟨L, hL⟩ := hn u hu x
  have := GaussianLean.R1.mvt_nuis (fun e => R.r n u e x) L H hH (fun e he => (hL e he).1)
    (|Cn| * w (R.ρ n x)) (fun e he => (hL e he).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hw0 _)))
    h0 hη
  calc |R.r n u η x - R.r n u R.η₀ x| ≤ |Cn| * w (R.ρ n x) * ‖η - R.η₀‖ := this
    _ ≤ |Cn| * w (R.ρ n x) * D := mul_le_mul_of_nonneg_left (hD η hη) (by have := hw0 (R.ρ n x); positivity)
    _ = |Cn| * D * w (R.ρ n x) := by ring

/-- **The symbol bounds of the proof of (d) on `{‖u‖ ≤ T} × H`**, `L²` form (as `DeriveRes.symbol_bounds`), for all
large `n` and at every `x`: (1) `|r_{u,η}| ≤ K_w w + T∑Mₐ`; (2) `|r_{0,η}| ≤ K_w w`;
(3) `|∂ₐr_{u,η} - ∂ₐr_{0,η₀}| ≤ T(∑M)² + D(∑M)w`; (4) `|r_{u,η} - r_{0,η} - ∑ₐuₐ∂ₐr_{0,η₀}| ≤ TD(∑M)w + T²(∑M)²/2`;
(5) `|(∂_η r_{u,η} - ∂_η r_{0,η})y| ≤ T(∑M)w‖y‖`; (6) `|∑ₐuₐ∂ₐr_{0,η₀}| ≤ T∑M` (with `w = w(ρ(x))`). -/
theorem symbol_bounds {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} (h𝒰 : ∀ n, Convex ℝ (𝒰 n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) (hHc : Convex ℝ H)
    (h0H : R.η₀ ∈ H) {Dd : ℝ} (hDd : ∀ η ∈ H, ‖η - R.η₀‖ ≤ Dd) (h4 : R.HF4) {w : ℝ → ℝ}
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (hN1 : R.HN1on w 𝒰 H) (hE : R.HE 𝒰 H)
    {Lη : ℕ → (Fin q → ℝ) → N → X → N →L[ℝ] ℝ} (hmix : R.HNmixOn w 𝒰 H Lη) {Tb : ℝ} (hTb : 0 ≤ Tb) :
    ∃ Kw : ℝ, 0 ≤ Kw ∧ ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ Tb → ∀ η ∈ H, ∀ x,
      |R.r n u η x| ≤ Kw * w (R.ρ n x) + Tb * ∑ a, R.M n a x ∧
      |R.r n 0 η x| ≤ Kw * w (R.ρ n x) ∧
      (∀ a, |R.dr n a u η x - R.dr n a 0 R.η₀ x| ≤
        Tb * (∑ b, R.M n b x) ^ 2 + Dd * ((∑ b, R.M n b x) * w (R.ρ n x))) ∧
      |R.r n u η x - R.r n 0 η x - ∑ a, u a * R.dr n a 0 R.η₀ x| ≤
        Tb * Dd * ((∑ a, R.M n a x) * w (R.ρ n x)) + Tb ^ 2 * (∑ a, R.M n a x) ^ 2 / 2 ∧
      (∀ y : N, |Lη n u η x y - Lη n 0 η x y| ≤ Tb * ((∑ a, R.M n a x) * w (R.ρ n x)) * ‖y‖) ∧
      |∑ a, u a * R.dr n a 0 R.η₀ x| ≤ Tb * ∑ a, R.M n a x := by
  obtain ⟨Kw, hKw0, hKw⟩ := R.abs_r_sub_le_of_HN1on (fun x => (hw x).1) hHc h0H hDd hN1
  refine ⟨Kw, hKw0, ?_⟩
  filter_upwards [hball (Tb + 1), hE, hmix, hKw] with n hb hEn hmixn hKn u hu η hη x
  set F := R.atPt x with hF
  set Lη' : ∀ n, (Fin q → ℝ) → N → Fin (F.K n) → N →L[ℝ] ℝ := fun n u η _ => Lη n u η x
  let j0 : Fin (F.K n) := ⟨0, Nat.one_pos⟩
  have hM : ∀ a j, 0 ≤ F.M n a j := fun a _ => h4.1 n a x
  have hw0 := (hw (R.ρ n x)).1
  have hD0 : 0 ≤ Dd := (norm_nonneg _).trans (hDd _ h0H)
  have hsub : Metric.closedBall (0 : Fin q → ℝ) Tb ⊆ 𝒰 n :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hb
  have hu' : u ∈ 𝒰 n := hsub (mem_closedBall_zero_iff.2 hu)
  have h0' : (0 : Fin q → ℝ) ∈ 𝒰 n := hsub (Metric.mem_closedBall_self hTb)
  have hU0 : 𝒰 n ∈ 𝓝 (0 : Fin q → ℝ) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by linarith)) (Metric.ball_subset_closedBall.trans hb)
  have hEF : ∀ v ∈ 𝒰 n, ∀ e ∈ H, F.Ept n v e := fun v hv e he _ => hEn v hv e he x
  have hEU : ∀ v ∈ 𝒰 n, F.Ept n v η := fun v hv => hEF v hv η hη
  have hmixj : ∀ v ∈ 𝒰 n, ∀ e ∈ H, HasFDerivWithinAt (fun e => F.r n v e j0) (Lη' n v e j0) H e ∧
      ∃ Lm : (Fin q → ℝ) →L[ℝ] N →L[ℝ] ℝ, HasFDerivWithinAt (fun v => Lη' n v e j0) Lm (𝒰 n) v ∧
        ∀ a, ‖Lm (Pi.single a 1)‖ ≤ F.M n a j0 * w (F.ρ n j0) := fun v hv e he => hmixn v hv e he x
  have hr0 : R.r n 0 R.η₀ x = 0 := R.r_zero n x
  have b1 : |R.r n u η x - R.r n 0 η x| ≤ ‖u‖ * ∑ a, R.M n a x := abs_r_sub_r0_le F (h𝒰 n) hEU hu' h0' j0
  have b2 := hKn 0 h0' η hη x
  rw [hr0, sub_zero] at b2
  have hsM : 0 ≤ ∑ a, R.M n a x := Finset.sum_nonneg fun a _ => h4.1 n a x
  refine ⟨?_, b2, fun a => ?_, ?_, fun y => ?_, ?_⟩
  · calc |R.r n u η x| ≤ |R.r n u η x - R.r n 0 η x| + |R.r n 0 η x| := by
          have := abs_add_le (R.r n u η x - R.r n 0 η x) (R.r n 0 η x); simpa using this
      _ ≤ ‖u‖ * ∑ a, R.M n a x + Kw * w (R.ρ n x) := add_le_add b1 b2
      _ ≤ _ := by nlinarith
  · have c1 : |R.dr n a u η x - R.dr n a 0 η x| ≤ ‖u‖ * (∑ b, R.M n b x) ^ 2 :=
      abs_dr_sub_dr0_le F (h𝒰 n) hEU hM hu' h0' a j0
    have c2 : |R.dr n a 0 η x - R.dr n a 0 R.η₀ x| ≤ (∑ b, R.M n b x) * w (R.ρ n x) * ‖η - R.η₀‖ :=
      abs_dr0_sub_le F (h𝒰 n) hU0 hHc hmixj hη h0H (hEF 0 h0' η hη) (hEF 0 h0' R.η₀ h0H)
        (fun a => hM a j0) hw0 a
    calc |R.dr n a u η x - R.dr n a 0 R.η₀ x|
        ≤ |R.dr n a u η x - R.dr n a 0 η x| + |R.dr n a 0 η x - R.dr n a 0 R.η₀ x| := by
          have := abs_add_le (R.dr n a u η x - R.dr n a 0 η x) (R.dr n a 0 η x - R.dr n a 0 R.η₀ x)
          simpa using this
      _ ≤ ‖u‖ * (∑ b, R.M n b x) ^ 2 + (∑ b, R.M n b x) * w (R.ρ n x) * ‖η - R.η₀‖ := add_le_add c1 c2
      _ ≤ _ := by
          have : 0 ≤ (∑ b, R.M n b x) * w (R.ρ n x) := mul_nonneg hsM hw0
          nlinarith [hDd η hη, sq_nonneg (∑ b, R.M n b x)]
  · have c1 : |R.r n u η x - R.r n u R.η₀ x - R.r n 0 η x + R.r n 0 R.η₀ x| ≤
        ‖u‖ * ((∑ a, R.M n a x) * w (R.ρ n x)) * ‖η - R.η₀‖ :=
      abs_mixed_sub_le F (h𝒰 n) hHc hmixj hu' h0' hη h0H
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀ := fun t ht =>
      hEn _ (hsub (mem_closedBall_zero_iff.2 (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg u]))) _ h0H
    have c2 := R.lk_bounds_i_symbol n u hseg x
    have c3 : ∑ a, |u a| * R.M n a x ≤ ‖u‖ * ∑ a, R.M n a x := sum_abs_mul_le F hM u j0
    have c4 : (∑ a, |u a| * R.M n a x) ^ 2 ≤ (Tb * ∑ a, R.M n a x) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (h4.1 n a x))
        (c3.trans (mul_le_mul_of_nonneg_right hu hsM)) 2
    rw [hr0] at c1
    calc |R.r n u η x - R.r n 0 η x - ∑ a, u a * R.dr n a 0 R.η₀ x|
        ≤ |R.r n u η x - R.r n u R.η₀ x - R.r n 0 η x + 0| +
            |R.r n u R.η₀ x - ∑ a, u a * R.dr n a 0 R.η₀ x| := by
          have := abs_add_le (R.r n u η x - R.r n u R.η₀ x - R.r n 0 η x + 0)
            (R.r n u R.η₀ x - ∑ a, u a * R.dr n a 0 R.η₀ x)
          ring_nf at this ⊢; linarith
      _ ≤ ‖u‖ * ((∑ a, R.M n a x) * w (R.ρ n x)) * ‖η - R.η₀‖ + (∑ a, |u a| * R.M n a x) ^ 2 / 2 :=
          add_le_add c1 c2
      _ ≤ _ := by
          have : 0 ≤ (∑ a, R.M n a x) * w (R.ρ n x) := mul_nonneg hsM hw0
          have e1 : ‖u‖ * ((∑ a, R.M n a x) * w (R.ρ n x)) * ‖η - R.η₀‖ ≤
              Tb * Dd * ((∑ a, R.M n a x) * w (R.ρ n x)) := by
            calc _ ≤ Tb * ((∑ a, R.M n a x) * w (R.ρ n x)) * Dd := by
                  gcongr; exact hDd η hη
              _ = _ := by ring
          nlinarith [c4]
  · have c : ‖Lη n u η x - Lη n 0 η x‖ ≤ ‖u‖ * ((∑ a, R.M n a x) * w (R.ρ n x)) :=
      norm_Lη_sub_le F (Lη := Lη') (j := j0) (h𝒰 n) (fun v hv => (hmixj v hv η hη).2) hu' h0'
    have := (Lη n u η x - Lη n 0 η x).le_opNorm y
    rw [Real.norm_eq_abs] at this
    change |(Lη n u η x - Lη n 0 η x) y| ≤ _
    refine this.trans (mul_le_mul_of_nonneg_right (c.trans ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right hu (mul_nonneg hsM hw0)
  · have hE0 := hEn 0 h0' R.η₀ h0H
    calc |∑ a, u a * R.dr n a 0 R.η₀ x| ≤ ∑ a, |u a| * R.M n a x := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hE0 x).2.2.1 a) (abs_nonneg _)
      _ ≤ ‖u‖ * ∑ a, R.M n a x := sum_abs_mul_le F hM u j0
      _ ≤ _ := mul_le_mul_of_nonneg_right hu hsM

end L2Rep

end MLEJets.Bridge
