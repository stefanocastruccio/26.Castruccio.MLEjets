import MLEJets.Bridge.P1CorVerifyPeriodicSandwich
import MLEJets.Bridge.P1CorVerifyPeriodicUpperLim
import MLEJets.Bridge.P1CorVerifyPeriodicRates

/-!
# `cor:verify`(b), periodic designs, part 41: the sandwich with the upper half and the boundedness discharged

Paper: `supp/part1.tex`, proof of `thm:gdperiodic` (end of the information part). The upper half of the sandwich
of `gdPeriodicInfoConcl_of_sandwich` is `upper_limsup`; its boundedness hypothesis follows from
`Δ_hĨ^per_hΔ_h → Γ^per` (`Δ_{h,a} = Ĩ^per_{h,aa}^{-1/2}`); both `Iθ` and `Ĩ^per` are symmetric (trace cyclicity).
What remains is the lower half `hlo` (taper test, parts 31-39).

* `qbil_norm_eq`: `Q_M(Δu) = Σ_aΣ_b u_au_b(Δ_aM_{ab}Δ_b)`;
* `qbil_norm_tendsto`, `qbil_norm_bdd`: `Δ_nM_nΔ_n → Γ` entrywise ⇒ `Q_{M_n}(Δ_nu) → Q_Γ(u)`, hence bounded;
* `trace_swap_c`, `Iper_symm`, `Iθ_symm`;
* `gdPeriodicInfoConcl_of_lower_conv`: abstract sandwich with `hbd` replaced by convergence of the normalised `Ĩ`;
* `rpow_neg_half_tendsto_zero`, `normalised_tendsto_of_concl` (`Δ(I−Ĩ)Δ → 0`, `ΔĨΔ → Γ` ⇒ `ΔIΔ → Γ`);
* **`gdPeriodicInfoConcl_of_lower`**: for periodic designs, `GdPeriodicInfoConcl Iθ Ĩ^per` from the lower half alone
  (plus `Δ_n → 0` and `Δ_nĨ^perΔ_n → Γ`);
* `qbil_Iθ_eq_trace`, `qbil_Iθ_ge_of_trace`: `Q_{Iθ}(v) = ½tr(Σ⁻¹Σ[g_v]Σ⁻¹Σ[g_v])` on the periodic design (the
  trace that `taperCols_info_ge_rate` bounds, with `g = g_v = Σ_av_a s_af₀`);
* `qbil_Iper_eq_cell`: `Q_{Ĩ^per}(v) = |D|/(2(2π)^d)∫_{C_{h,Λ}}tr𝔅_v²`;
* `ge_of_abs_sub_le`, **`cell_sum_ge_integral`**: the lattice sum `νΣ_k val_k` vs `∫_{⋃Q_k}F` in relative form:
  `F ≥ κ > 0` on the cells and `|val_k − F| ≤ δ` there ⇒ `(1 − δ/κ)∫ ≤ νΣval_k` (towards `T_h(2π/L)^d ≳ ∫tr𝔅²`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Filter Topology Matrix

variable {q : ℕ}

lemma qbil_norm_eq (M : Matrix (Fin q) (Fin q) ℝ) (Δ u : Fin q → ℝ) :
    qbil M (fun a => Δ a * u a) (fun a => Δ a * u a) = ∑ a, ∑ b, u a * u b * (Δ a * M a b * Δ b) := by
  unfold qbil
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma qbil_norm_tendsto (M : ℕ → Matrix (Fin q) (Fin q) ℝ) (Δ : ℕ → Fin q → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hW : ∀ a b, Tendsto (fun n => Δ n a * M n a b * Δ n b) atTop (𝓝 (Γ a b))) (u : Fin q → ℝ) :
    Tendsto (fun n => qbil (M n) (fun a => Δ n a * u a) (fun a => Δ n a * u a)) atTop (𝓝 (qbil Γ u u)) := by
  simp_rw [qbil_norm_eq]
  unfold qbil
  exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => (hW a b).const_mul _

lemma qbil_norm_bdd (M : ℕ → Matrix (Fin q) (Fin q) ℝ) (Δ : ℕ → Fin q → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hW : ∀ a b, Tendsto (fun n => Δ n a * M n a b * Δ n b) atTop (𝓝 (Γ a b))) (u : Fin q → ℝ) :
    ∃ Bd, ∀ᶠ n in atTop, |qbil (M n) (fun a => Δ n a * u a) (fun a => Δ n a * u a)| ≤ Bd := by
  refine ⟨|qbil Γ u u| + 1, ?_⟩
  have h := (qbil_norm_tendsto M Δ Γ hW u).abs
  filter_upwards [h.eventually (Iio_mem_nhds (lt_add_one _))] with n hn using hn.le

/-- The sandwich theorem with the boundedness hypothesis replaced by `Δ_nĨ_nΔ_n → Γ`. -/
theorem gdPeriodicInfoConcl_of_sandwich_conv (I It : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (hI : ∀ n, (I n)ᵀ = I n) (hIt : ∀ n, (It n)ᵀ = It n)
    (hup : ∀ u : Fin q → ℝ, ∀ ε > 0, ∀ᶠ n in atTop,
      qbil (I n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) ≤
      (1 + ε) * qbil (It n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) + ε)
    (hlo : ∀ u : Fin q → ℝ, ∀ ε > 0, ∀ᶠ n in atTop,
      (1 - ε) * qbil (It n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) - ε ≤
      qbil (I n) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a) (fun a => It n a a ^ (-(1 : ℝ) / 2) * u a))
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hW : ∀ a b, Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * It n a b * It n b b ^ (-(1 : ℝ) / 2)) atTop
      (𝓝 (Γ a b))) :
    GdPeriodicInfoConcl I It :=
  gdPeriodicInfoConcl_of_sandwich I It hI hIt hup hlo
    (qbil_norm_bdd It (fun n a => It n a a ^ (-(1 : ℝ) / 2)) Γ hW)

/-- `t_n → ∞` ⇒ `t_n^{-1/2} → 0` (the norming `Δ_{n,a} = Ĩ_{n,aa}^{-1/2} → 0` from `Ĩ_{n,aa} → ∞`). -/
lemma rpow_neg_half_tendsto_zero {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => t n ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp ht |>.congr fun n => by
    simp only [Function.comp]; congr 1; ring

/-- `GdPeriodicInfoConcl I Ĩ` and `Δ_nĨ_nΔ_n → Γ` ⇒ `Δ_nI_nΔ_n → Γ`. -/
lemma normalised_tendsto_of_concl (I It : ℕ → Matrix (Fin q) (Fin q) ℝ) (hc : GdPeriodicInfoConcl I It)
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hW : ∀ a b, Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * It n a b * It n b b ^ (-(1 : ℝ) / 2)) atTop
      (𝓝 (Γ a b))) (a b : Fin q) :
    Tendsto (fun n => It n a a ^ (-(1 : ℝ) / 2) * I n a b * It n b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)) := by
  have := (hc a b).add (hW a b)
  rw [zero_add] at this
  refine this.congr fun n => ?_
  ring

/-- `tr(SXSY) = tr(SYSX)` over any commutative ring. -/
lemma trace_swap_c {k : ℕ} {R : Type*} [CommRing R] (S X Y : Matrix (Fin k) (Fin k) R) :
    (S * X * S * Y).trace = (S * Y * S * X).trace := by
  rw [show S * X * S * Y = (S * X) * (S * Y) by simp only [Matrix.mul_assoc], trace_mul_comm]
  simp only [Matrix.mul_assoc]

namespace PerPattern

variable {d p : ℕ} (Pat : PerPattern d p)

/-- `Ĩ^per_h` is symmetric. -/
lemma Iper_symm (vD h : ℝ) (f : (Fin d → ℝ) → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ) :
    (Matrix.of fun a b => Pat.Iper vD h f g a b)ᵀ = Matrix.of fun a b => Pat.Iper vD h f g a b := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.of_apply, Iper]
  have e : ∀ ω, ((Pat.G h f ω)⁻¹ * Pat.G h (g b) ω * (Pat.G h f ω)⁻¹ * Pat.G h (g a) ω).trace =
      ((Pat.G h f ω)⁻¹ * Pat.G h (g a) ω * (Pat.G h f ω)⁻¹ * Pat.G h (g b) ω).trace := fun ω => trace_swap_c _ _ _
  simp only [e]

end PerPattern

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean MLEJets.Periodic

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The Fisher information `Iₙ = ½tr(Σ⁻¹∂_aΣΣ⁻¹∂_bΣ)` is symmetric. -/
lemma Iθ_symm (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (n : ℕ) :
    (P.Iθ K x hx n)ᵀ = P.Iθ K x hx n := by
  ext a b
  simp only [Matrix.transpose_apply, Iθ, CovData.info, Matrix.of_apply]
  rw [trace_swap_c]

/-- `Q_{Iθ_n}(v) = ½tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)` on a periodic design, `Σ̇ = Σ[g_v]` (`quad_Iθ` with the design written
as `h(x_{r_j} + Bλ_j)`), the form in which `taperCols_info_ge_rate` bounds it from below. -/
lemma qbil_Iθ_eq_trace (Pat : PerPattern d p) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n)) (n : ℕ) {h : ℝ} (r : Fin (K n) → Fin p) (lam : Fin (K n) → Fin d → ℤ)
    (hxe : ∀ j, x n j = WithLp.toLp 2 (Pat.tpt h (r j) (lam j))) (v : Fin q → ℝ) :
    qbil (P.Iθ K x hx n) v v =
      ((specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E)) fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
        specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E)) (fun ω => P.gv v (WithLp.ofLp ω)) *
        (specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E)) fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
        specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E))
          (fun ω => P.gv v (WithLp.ofLp ω))).trace / 2 := by
  have hx' : x n = fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E) := funext hxe
  unfold qbil
  rw [P.quad_Iθ K x hx n v, hx']

/-- A lower bound `L ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)` on a periodic design gives `L/2 ≤ Q_{Iθ_n}(v)`. -/
lemma qbil_Iθ_ge_of_trace (Pat : PerPattern d p) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E)
    (hx : ∀ n, Function.Injective (x n)) (n : ℕ) {h : ℝ} (r : Fin (K n) → Fin p) (lam : Fin (K n) → Fin d → ℤ)
    (hxe : ∀ j, x n j = WithLp.toLp 2 (Pat.tpt h (r j) (lam j))) (v : Fin q → ℝ) {L : ℝ}
    (hL : L ≤ ((specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E))
          fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
        specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E)) (fun ω => P.gv v (WithLp.ofLp ω)) *
        (specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E)) fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
        specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (r j) (lam j)) : E))
          (fun ω => P.gv v (WithLp.ofLp ω))).trace) :
    L / 2 ≤ qbil (P.Iθ K x hx n) v v := by
  rw [P.qbil_Iθ_eq_trace Pat K x hx n r lam hxe v]
  linarith

/-- `Q_{Ĩ^per_h}(v) = |D|/(2(2π)^d)∫_{C_{h,Λ}}tr𝔅_v²` (`quad_Iper_cell` in `qbil` form): the target of the
cell-sum approximation of the taper lower bound. -/
lemma qbil_Iper_eq_cell (Pat : PerPattern d p) (hD : Pat.Distinct) {vD h : ℝ} (hh : 0 < h) (v : Fin q → ℝ) :
    qbil (Matrix.of fun a b => Pat.Iper vD h P.f0R P.g0R a b) v v =
      vD / (2 * (2 * π) ^ d) * ∫ ω in Pat.cell h, Pat.trI h P.f0R (P.gv v) (P.gv v) ω := by
  rw [← P.quad_Iper_cell Pat hD hh v]
  simp only [qbil, Matrix.of_apply]

/-- **`GdPeriodicInfoConcl Iθ Ĩ^per` from the lower half alone.** For periodic designs (the hypotheses of
`upper_limsup`), with `Δ_{n,a} = Ĩ^per_{h_n,aa}^{-1/2} → 0` and `Δ_nĨ^per_{h_n}Δ_n → Γ` entrywise, the lower bound
`(1−ε)Q_{Ĩ^per}(Δ_nu) − ε ≤ Q_{Iθ}(Δ_nu)` (eventually, for all `u`, `ε > 0`) gives `Δ_n(Iθ_n − Ĩ^per_{h_n})Δ_n → 0`. -/
theorem gdPeriodicInfoConcl_of_lower (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hD0 : 0 < (volume (closure Dd)).toReal)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hΔ : ∀ a, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2))
      atTop (𝓝 0))
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (hlo : ∀ u : Fin q → ℝ, ∀ ε > 0, ∀ᶠ n in atTop,
      (1 - ε) * qbil (Matrix.of fun a b => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b)
        (fun a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a)
        (fun a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a) - ε ≤
      qbil (P.Iθ K x hx n)
        (fun a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a)
        (fun a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a)) :
    GdPeriodicInfoConcl (P.Iθ K x hx)
      (fun n => Matrix.of fun a b => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b) := by
  refine gdPeriodicInfoConcl_of_sandwich_conv (P.Iθ K x hx)
    (fun n => Matrix.of fun a b => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b)
    (P.Iθ_symm K x hx) (fun n => Pat.Iper_symm _ _ _ _) ?_ (by simpa only [Matrix.of_apply] using hlo)
    (Γ := Γ) (by simpa only [Matrix.of_apply] using hW)
  intro u ε hε
  have H := P.upper_limsup Pat hD hDb hD0 hslow K x hx h hh hh0 r lam hxe hxD
    (fun n a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2)) hΔ u ε hε
  simpa only [qbil, Matrix.of_apply] using H

/-- **`Δ_nIθ_nΔ_n → Γ^per`** for periodic designs from the lower half (with `gdPeriodicInfoConcl_of_lower`). -/
theorem normalised_Iθ_tendsto_of_lower (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hD0 : 0 < (volume (closure Dd)).toReal)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hΔ : ∀ a, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2))
      atTop (𝓝 0))
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (hlo : ∀ u : Fin q → ℝ, ∀ ε > 0, ∀ᶠ n in atTop,
      (1 - ε) * qbil (Matrix.of fun a b => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b)
        (fun a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a)
        (fun a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a) - ε ≤
      qbil (P.Iθ K x hx n)
        (fun a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a)
        (fun a => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) * u a))
    (a b : Fin q) :
    Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      P.Iθ K x hx n a b * Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2))
      atTop (𝓝 (Γ a b)) := by
  have hc := P.gdPeriodicInfoConcl_of_lower Pat hD hDb hD0 hslow K x hx h hh hh0 r lam hxe hxD hΔ hW hlo
  simpa only [Matrix.of_apply] using normalised_tendsto_of_concl _ _ hc (Γ := Γ)
    (by simpa only [Matrix.of_apply] using hW) a b

end MLEJets.Bridge.P1ScoreFamily

namespace MLEJets.Periodic

open MeasureTheory

/-- Additive to relative error: `|S − I| ≤ δV`, `κV ≤ I`, `κ > 0` ⇒ `(1 − δ/κ)I ≤ S`. -/
lemma ge_of_abs_sub_le {S I δ V κ : ℝ} (hκ : 0 < κ) (hδ : 0 ≤ δ) (h : |S - I| ≤ δ * V) (hI : κ * V ≤ I) :
    (1 - δ / κ) * I ≤ S := by
  have h1 := (abs_le.1 h).1
  have hV : δ * V ≤ δ / κ * I := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
    nlinarith [mul_le_mul_of_nonneg_left hI hδ]
  nlinarith

/-- **Lattice sum vs cell integral, relative form.** Disjoint cells `Q_k` (`k ∈ K`) of measure `ν > 0`,
`κ ≤ F` and `|val_k − F| ≤ δ` on `Q_k`: `(1 − δ/κ)∫_{⋃Q_k}F ≤ νΣ_k val_k`. -/
theorem cell_sum_ge_integral {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (K : Finset ι)
    (Q : ι → Set α) (hm : ∀ k ∈ K, MeasurableSet (Q k)) (hdisj : Set.PairwiseDisjoint (↑K) Q) {ν : ℝ}
    (hν : ∀ k ∈ K, μ.real (Q k) = ν) (hfin : ∀ k ∈ K, μ (Q k) < ⊤) {F : α → ℝ}
    (hFi : ∀ k ∈ K, IntegrableOn F (Q k) μ) (val : ι → ℝ) {δ κ : ℝ} (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hF : ∀ k ∈ K, ∀ ω ∈ Q k, κ ≤ F ω)
    (hcell : ∀ k ∈ K, ∀ ω ∈ Q k, |val k - F ω| ≤ δ) :
    (1 - δ / κ) * ∫ ω in ⋃ k ∈ K, Q k, F ω ∂μ ≤ ν * ∑ k ∈ K, val k := by
  have habs := PerPattern.cell_sum_sub_integral_le μ K Q hm hdisj hν hfin hFi val hcell
  refine ge_of_abs_sub_le hκ hδ habs ?_
  rw [integral_biUnion_finset K hm hdisj hFi]
  have : ∀ k ∈ K, κ * ν ≤ ∫ ω in Q k, F ω ∂μ := by
    intro k hk
    have hc : ∫ ω in Q k, κ ∂μ = κ * ν := by
      rw [setIntegral_const, smul_eq_mul, hν k hk, mul_comm]
    rw [← hc]
    exact setIntegral_mono_on (integrableOn_const (hfin k hk).ne) (hFi k hk) (hm k hk) (hF k hk)
  calc κ * (ν * K.card) = ∑ k ∈ K, κ * ν := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum this

end MLEJets.Periodic
