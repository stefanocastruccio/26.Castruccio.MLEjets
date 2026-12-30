import MLEJets.Bridge.P1CorVerifyPeriodicEv
import MLEJets.Bridge.P1CorVerifyPeriodicCard
import MLEJets.Bridge.P1FieldIvModel

/-!
# `thm:gdperiodic`, information and LAN part, from Assumptions A–B and C only

Paper: `supp/part1.tex` l.443-445 (`thm:gdperiodic`, first sentence): "Let Assumptions A–B hold, and let Assumption C
hold with `Ĩ^per_h` in place of `Ĩ_h`, with limit `Γ^per` … with `Δ_h = diag(Ĩ^per_h)^{-1/2}`. Then for the periodic
design `T_h`, `Δ_h(I_h - Ĩ^per_h)Δ_h → 0`, and the model is locally asymptotically normal with limit `Γ^per`."

Lean (`P : P1ScoreFamily`, the family at the truth with Assumption B (B2) at `ϑ₀` in gradient form, as in
`cor_verify_b_periodic_paper_ev`; `ϑ₀` interior to `U`): **`gdperiodic_info_lan_53y`** concludes, with no
identifiability (analogue of D), no Θ-wide (B2) and no nuisance hypothesis,
1. `Δ_h(Iₙ - Ĩ^per_h)Δ_h → 0` and `Δ_hIₙΔ_h → Γ^per`;
2. `Γₙ = diag(Iₙ)^{-1/2}Iₙdiag(Iₙ)^{-1/2} → Γ^per` and `ass:info`;
3. LAN in the model norming (`LANAt`, `ScoreMoments`, `ScoreCLT`, `LamAt`, from `genlan_P1Score_model`);
4. LAN **in the paper's norming `Δ_h`**: for bounded `uₙ`,
   `log dP_{ϑ₀+Δ_huₙ}/dP_{ϑ₀} = uₙ·Z^h_n - ½uₙᵀΓ^per uₙ + o_P(1)`, `Z^h_n = (Δ_h/Δ) ⊙ Zₙ` (`= Δ_h∇ℓₙ`), where
   `ϑ₀ + Δ_hu` is the model point `p3Loc ϑ₀ Δ ((Δ_h/Δ) ⊙ u)` (eventually), and `Z^h_n ⇒ N(0,Γ^per)` in
   characteristic-function form (`E e^{it·Z^h_n} - e^{-½tᵀΓ^per t} → 0` for bounded `t`).

General helper: `quad_renorm_tendsto_53y` (`ρₙ → 1`, `Γₙ → Γ`, `uₙ` bounded ⇒ `quad(Γₙ, ρₙ⊙uₙ) - quad(Γ,uₙ) → 0`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.GdperR53y

open MeasureTheory Filter Topology Matrix GaussianLean.Skeleton.LK

/-- `quad(Γₙ, ρₙ ⊙ uₙ) - quad(Γ, uₙ) → 0` for bounded `uₙ`, `ρₙ → 1`, `Γₙ → Γ`. -/
theorem quad_renorm_tendsto_53y {p : ℕ} {Γn : ℕ → Matrix (Fin p) (Fin p) ℝ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    {ρ : ℕ → Fin p → ℝ} (hΓ : Tendsto Γn atTop (𝓝 Γ)) (hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1))
    {u : ℕ → Fin p → ℝ} {T : ℝ} (hu : ∀ n, ‖u n‖ ≤ T) :
    Tendsto (fun n => quad (Γn n) (fun a => ρ n a * u n a) - quad Γ (u n)) atTop (𝓝 0) := by
  have key : ∀ n, quad (Γn n) (fun a => ρ n a * u n a) - quad Γ (u n) =
      ∑ a, ∑ b, (ρ n a * Γn n a b * ρ n b - Γ a b) * (u n a * u n b) := by
    intro n
    simp only [quad, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [key]
  rw [show (0 : ℝ) = ∑ a : Fin p, ∑ b : Fin p, (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
  have hc : Tendsto (fun n => ρ n a * Γn n a b * ρ n b - Γ a b) atTop (𝓝 0) := by
    have hΓab : Tendsto (fun n => Γn n a b) atTop (𝓝 (Γ a b)) :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hΓ a) b
    have h := (((hρ a).mul hΓab).mul (hρ b)).sub_const (Γ a b)
    simpa only [one_mul, mul_one, sub_self] using h
  refine hc.zero_mul_isBoundedUnder_le ⟨T * T, eventually_map.2 (Eventually.of_forall fun n => ?_)⟩
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_mul]
  have h1 : |u n a| ≤ T := (by simpa using norm_le_pi_norm (u n) a : ‖u n a‖ ≤ ‖u n‖).trans (hu n) |>.trans_eq'
    (Real.norm_eq_abs _).symm
  have h2 : |u n b| ≤ T := (by simpa using norm_le_pi_norm (u n) b : ‖u n b‖ ≤ ‖u n‖).trans (hu n) |>.trans_eq'
    (Real.norm_eq_abs _).symm
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

end MLEJets.GdperR53y

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean MLEJets.Periodic Metric
open GaussianLean.Skeleton GaussianLean.Skeleton.LK MLEJets.GdperR53y

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 4000000 in
/-- **`thm:gdperiodic`, information and LAN** (review item P-1): Assumptions A–B ((B2) at `ϑ₀`, `ϑ₀` interior to
`U`) and C for `Ĩ^per_h` only; see the module docstring for the conclusions. `Δ_h = Ĩ^per_{h,aa}^{-1/2}`,
`Δ = diag(Iₙ)^{-1/2}` (the model norming `M.Δ`), `ρ = Δ_h/Δ`. -/
theorem gdperiodic_info_lan_53y [Nontrivial E] (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct)
    {Dd : Set E} (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hDi : (interior Dd).Nonempty)
    (hU : P.U ∈ 𝓝 P.θ0) {CB : ℝ} (hCB : 0 ≤ CB)
    (hdf : ∀ x : E, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbf : ∀ x : E, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hdg : ∀ a, ∀ x : E, DifferentiableAt ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbg : ∀ a, ∀ x : E, ‖fderiv ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (hK1 : ∀ n, 1 ≤ K n) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ᶠ n in atTop, ∀ a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b))) :
    let M := P.model K x hx Set.univ Dd (P.fieldO K x hx Dd) (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)
    let Ip : ℕ → Fin q → Fin q → ℝ := fun n a b => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b
    let Δh : ℕ → Fin q → ℝ := fun n a => Ip n a a ^ (-(1 : ℝ) / 2)
    let ρ : ℕ → Fin q → ℝ := fun n a => Δh n a / M.Δ n a
    -- (1) `Δ_h(I - Ĩ^per)Δ_h → 0`, `Δ_hIΔ_h → Γ^per`
    (∀ a b, Tendsto (fun n => Δh n a * (M.I n a b - Ip n a b) * Δh n b) atTop (𝓝 0)) ∧
    (∀ a b, Tendsto (fun n => Δh n a * M.I n a b * Δh n b) atTop (𝓝 (Γ a b))) ∧
    -- (2) model norming and `ass:info`
    Tendsto (fun n => M.E.Γ n M.E.η₀) atTop (𝓝 Γ) ∧ InfoAss M ∧
    -- (3) LAN in the model norming
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧ LamAt M.E M.E.η₀) ∧
    -- (4) LAN in the paper's norming `Δ_h`, limit `Γ^per`
    (∀ᶠ n in atTop, ∀ u : Fin q → ℝ,
      p3Loc P.θ0 (M.Δ n) (fun a => ρ n a * u a) = P.θ0 + fun a => Δh n a * u a) ∧
    (∀ u : ℕ → (Fin q → ℝ), (∃ T, ∀ n, ‖u n‖ ≤ T) →
      ConvP (Pb M.E M.E.η₀) (fun n ω => (M.E.L n (fun a => ρ n a * u n a) M.E.η₀ ω - M.E.L n 0 M.E.η₀ ω) -
        (u n ⬝ᵥ (fun a => ρ n a * M.E.Z n M.E.η₀ ω a) - quad Γ (u n) / 2))) ∧
    (∀ t : ℕ → (Fin q → ℝ), (∃ T, ∀ n, ‖t n‖ ≤ T) →
      Tendsto (fun n => ‖(∫ ω, Complex.exp (Complex.I *
          ((t n ⬝ᵥ (fun a => ρ n a * M.E.Z n M.E.η₀ ω a) : ℝ) : ℂ)) ∂(Pb M.E M.E.η₀ n))
        - Complex.exp (-(quad Γ (t n) / 2 : ℝ))‖) atTop (𝓝 0)) := by
  intro M Ip Δh ρ
  have hKt : Tendsto K atTop atTop := periodic_card_tendsto hd Pat hDi hK1 h hh hh0 r lam hfull
  -- information
  obtain ⟨hconv, hinfo⟩ := P.cor_verify_b_periodic_paper_ev hd Pat hD hDb hfr hDi hCB hdf hbf hdg hbg hγd K x hx h
    hh hh1 hh0 r lam hxe hxD hfull hC hΓ hW Set.univ Dd (P.fieldO K x hx Dd) (P.trG K x hx) (P.klG K x hx)
    (P.klM' K x hx)
  have hgridA : ∀ a b, Tendsto (fun n => Δh n a * (M.I n a b - Ip n a b) * Δh n b) atTop (𝓝 0) := by
    intro a b
    have := (hconv a b).sub (hW a b)
    rw [sub_self] at this
    refine this.congr' (Eventually.of_forall fun n => ?_)
    show _ = Δh n a * (P.Iθ K x hx n a b - Ip n a b) * Δh n b
    simp only [Δh, Ip]; ring
  have hevpos : ∀ᶠ n in atTop, ∀ a, 0 < Ip n a a := by
    obtain ⟨cA, hcA, hCev⟩ := hC
    filter_upwards [hCev] with n hn a
    exact lt_of_lt_of_le (mul_pos hcA (Pat.integral_cell_pos (hh n) (P.γ_nonneg a))) (hn a)
  have hdiag : ∀ a, Γ a a = 1 := by
    intro a
    refine tendsto_nhds_unique (hW a a) (tendsto_const_nhds.congr' (hevpos.mono fun n hn => ?_))
    exact (P1ScoreFamily.rpow_half_mul_self_mul (hn a)).symm
  have hIpsd : ∀ n a, 0 ≤ M.I n a a := fun n a => (CovData.info_posSemidef _ n _).diag_nonneg
  -- `ρ → 1`
  have hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1) := by
    intro a
    have h1 := hconv a a
    rw [hdiag] at h1
    have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
    rw [Real.sqrt_one] at h2
    refine h2.congr' (hevpos.mono fun n hn => ?_)
    have hΔh : 0 ≤ Δh n a := Real.rpow_nonneg (hn a).le _
    show √(Δh n a * M.I n a a * Δh n a) = Δh n a / (1 / √(M.I n a a))
    rw [show Δh n a * M.I n a a * Δh n a = Δh n a ^ 2 * M.I n a a by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hΔh, div_div_eq_mul_div, div_one]
  -- `Γₙ → Γ`
  have hIpos : ∀ a, ∀ᶠ n in atTop, 0 < M.I n a a := by
    intro a
    have h1 := hconv a a
    rw [hdiag] at h1
    filter_upwards [h1.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    rcases (hIpsd n a).lt_or_eq with h' | h'
    · exact h'
    · exfalso; have : Δh n a * M.I n a a * Δh n a = 0 := by
        show Δh n a * P.Iθ K x hx n a a * Δh n a = 0
        have h'' : P.Iθ K x hx n a a = 0 := h'.symm
        rw [h'']; ring
      linarith [this ▸ hn]
  have hΓlink : ∀ n, M.E.Γ n M.E.η₀ = diagonal (M.Δ n) * M.I n * diagonal (M.Δ n) :=
    fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΓn : Tendsto (fun n => M.E.Γ n M.E.η₀) atTop (𝓝 Γ) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have h1 := (((hρ a).inv₀ one_ne_zero).mul (hconv a b)).mul ((hρ b).inv₀ one_ne_zero)
    rw [inv_one, one_mul, mul_one] at h1
    refine h1.congr' ((hevpos.and ((hIpos a).and (hIpos b))).mono fun n hn => ?_)
    obtain ⟨hp, hIa, hIb⟩ := hn
    have hΔha : 0 < Δh n a := Real.rpow_pos_of_pos (hp a) _
    have hΔhb : 0 < Δh n b := Real.rpow_pos_of_pos (hp b) _
    have hΔa : 0 < M.Δ n a := one_div_pos.2 (Real.sqrt_pos.2 hIa)
    have hΔb : 0 < M.Δ n b := one_div_pos.2 (Real.sqrt_pos.2 hIb)
    show (ρ n a)⁻¹ * (Δh n a * P.Iθ K x hx n a b * Δh n b) * (ρ n b)⁻¹ = (M.E.Γ n M.E.η₀) a b
    rw [hΓlink, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [ρ]
    field_simp
    rfl
  -- LAN in the model norming
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  set Θ' : Set (Fin q → ℝ) := Metric.closedBall P.θ0 (ε / 2)
  have hΘ' : Θ' ∈ 𝓝 P.θ0 := Metric.closedBall_mem_nhds _ (half_pos hε)
  have hΘU' : ∃ ε' > 0, ∀ θ ∈ Θ', ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε' → θ' ∈ P.U := by
    refine ⟨ε / 2, half_pos hε, fun θ hθ θ' hθ' => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    rw [Metric.mem_closedBall, dist_eq_norm] at hθ
    calc ‖θ' - P.θ0‖ = ‖(θ' - θ) + (θ - P.θ0)‖ := by congr 1; abel
      _ ≤ ‖θ' - θ‖ + ‖θ - P.θ0‖ := norm_add_le _ _
      _ < ε := by linarith
  have hinfo' : InfoAss (P.model K x hx Θ' Dd (P.fieldOt K x hx Dd) (P.trG K x hx) (P.klG K x hx)
      (P.klM' K x hx)) := hinfo
  have hF := P.fieldThm_t hx hDb hxD hK1 hΘ' hΘU' hKt hγd hinfo'
  have hA := genlan_P1Score_model P hx hDb hxD hK1 hΘ' hΘU' hF hKt hγd hinfo'
    (H₂ := {P.η0}) (Hc := {P.η0}) ⟨isCompact_singleton, convex_singleton _, subset_rfl,
      singleton_subset_iff.2 P.η0_mem⟩ (mem_singleton _)
  obtain ⟨⟨hLAN, hSM, hCLT, hLam⟩, -⟩ := hA
  -- `ρ` is bounded
  obtain ⟨Cρ, hCρ⟩ : ∃ C, ∀ n, ‖ρ n‖ ≤ C := by
    have hb := (Metric.isBounded_range_of_tendsto ρ (tendsto_pi_nhds.2 hρ)).exists_norm_le
    obtain ⟨C, hC⟩ := hb
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  have hbdd : ∀ (u : ℕ → (Fin q → ℝ)) (T : ℝ), (∀ n, ‖u n‖ ≤ T) →
      ∀ n, ‖(fun a => ρ n a * u n a)‖ ≤ Cρ * T := by
    intro u T hu n
    have hT : 0 ≤ T := (norm_nonneg _).trans (hu 0)
    have hC0 : 0 ≤ Cρ := (norm_nonneg _).trans (hCρ 0)
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hT)).2 fun a => ?_
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm (ρ n) a).trans (hCρ n)) ((norm_le_pi_norm (u n) a).trans (hu n))
      (norm_nonneg _) hC0
  have hdot : ∀ n ω (u : Fin q → ℝ), (fun a => ρ n a * u a) ⬝ᵥ M.E.Z n M.E.η₀ ω =
      u ⬝ᵥ (fun a => ρ n a * M.E.Z n M.E.η₀ ω a) := by
    intro n ω u
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun a _ => by ring
  refine ⟨hgridA, hconv, hΓn, hinfo, ⟨hLAN, hSM, hCLT, hLam⟩, ?_, ?_, ?_⟩
  · -- the local parameter
    filter_upwards [eventually_all.2 hIpos] with n hn u
    funext a
    have hΔa : M.Δ n a ≠ 0 := (one_div_pos.2 (Real.sqrt_pos.2 (hn a))).ne'
    simp only [p3Loc, Pi.add_apply, ρ]
    congr 1
    field_simp
  · -- LAN in the paper norming
    rintro u ⟨T, hT⟩
    have hY : ConvP (Pb M.E M.E.η₀) (fun n ω => (M.E.L n (fun a => ρ n a * u n a) M.E.η₀ ω -
        M.E.L n 0 M.E.η₀ ω) - ((fun a => ρ n a * u n a) ⬝ᵥ M.E.Z n M.E.η₀ ω -
        quad (M.E.Γ n M.E.η₀) (fun a => ρ n a * u n a) / 2)) :=
      hLAN (fun n => fun a => ρ n a * u n a) ⟨Cρ * T, hbdd u T hT⟩
    have hq := quad_renorm_tendsto_53y hΓn hρ hT
    have hc : Tendsto (fun n => quad (M.E.Γ n M.E.η₀) (fun a => ρ n a * u n a) / 2 - quad Γ (u n) / 2) atTop
        (𝓝 0) := by
      have := hq.div_const 2
      rw [zero_div] at this
      exact this.congr fun n => by ring
    have hsum := (show AsymptoticStats.ConvP (Pb M.E M.E.η₀) _ from hY).sub
      (AsymptoticStats.ConvP.of_tendsto (P := Pb M.E M.E.η₀) hc)
    refine hsum.congr_abs (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    congr 1
    rw [hdot]
    ring
  · -- `Z^h ⇒ N(0, Γ)`, characteristic functions
    rintro t ⟨T, hT⟩
    have hY0 : Tendsto (fun n => ‖(∫ ω, Complex.exp (Complex.I *
        (((fun a => ρ n a * t n a) ⬝ᵥ M.E.Z n M.E.η₀ ω : ℝ) : ℂ)) ∂(Pb M.E M.E.η₀ n))
        - Complex.exp (-(quad (M.E.Γ n M.E.η₀) (fun a => ρ n a * t n a) / 2 : ℝ))‖) atTop (𝓝 0) :=
      hCLT (fun n => fun a => ρ n a * t n a) ⟨Cρ * T, hbdd t T hT⟩
    have hY : Tendsto (fun n => ‖(∫ ω, Complex.exp (Complex.I *
        ((t n ⬝ᵥ (fun a => ρ n a * M.E.Z n M.E.η₀ ω a) : ℝ) : ℂ)) ∂(Pb M.E M.E.η₀ n))
        - Complex.exp (-(quad (M.E.Γ n M.E.η₀) (fun a => ρ n a * t n a) / 2 : ℝ))‖) atTop (𝓝 0) := by
      simpa only [hdot] using hY0
    have hq := quad_renorm_tendsto_53y hΓn hρ hT
    have hquad0 : ∀ n, 0 ≤ quad Γ (t n) := fun n => hΓ.posSemidef.dotProduct_mulVec_nonneg (t n)
    -- `|e^{a} - e^{b}| ≤ |e^{a-b} - 1|` for `b ≤ 0`
    have hexp : Tendsto (fun n => ‖Complex.exp (-(quad (M.E.Γ n M.E.η₀) (fun a => ρ n a * t n a) / 2 : ℝ)) -
        Complex.exp (-(quad Γ (t n) / 2 : ℝ))‖) atTop (𝓝 0) := by
      have hd0 : Tendsto (fun n => Real.exp (-(quad (M.E.Γ n M.E.η₀) (fun a => ρ n a * t n a) / 2) -
          -(quad Γ (t n) / 2)) - 1) atTop (𝓝 0) := by
        have : Tendsto (fun n => -(quad (M.E.Γ n M.E.η₀) (fun a => ρ n a * t n a) / 2) - -(quad Γ (t n) / 2))
            atTop (𝓝 0) := by
          have := (hq.div_const 2).neg
          rw [zero_div, neg_zero] at this
          exact this.congr fun n => by ring
        have h2 := ((Real.continuous_exp.tendsto 0).comp this).sub_const 1
        simpa using h2
      have hd1 := hd0.norm
      rw [norm_zero] at hd1
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hd1
      rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
        ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      set A := -(quad (M.E.Γ n M.E.η₀) (fun a => ρ n a * t n a) / 2)
      set B := -(quad Γ (t n) / 2)
      have hB : B ≤ 0 := by have := hquad0 n; simp only [B]; linarith
      rw [show Real.exp A - Real.exp B = Real.exp B * (Real.exp (A - B) - 1) by
        rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one], abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 hB)
    have hlim := hY.add hexp
    rw [add_zero] at hlim
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end MLEJets.Bridge.P1ScoreFamily
