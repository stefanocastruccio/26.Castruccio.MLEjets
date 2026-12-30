import MLEJets.Bridge.P1CorVerifyD
import MLEJets.Bridge.P1CorVerifyA

/-!
# `cor:verify`(d): the Bessel bound and the orders of `prop:quident` on the concrete model

Paper: `supp/part1.tex`, proof of `prop:quorders` (*Assumption `ass:info`*: `I_{n,aa} ≤ ½∫s_a²dμ_T ≤
C∫_{|ω|≤n^{1/d}}m_a²`, `gd-lem:bessel`(c) with `lem:gdhs`(d), for every design) and of `prop:quident`
(`Δ_{n,aa}^{-2} ≍ ∫_{|ω|≤n^{1/d}}m_a²` gives `Q ≥ c|Δₙ⁻¹(ϑ-ϑ₀)|²`).

General:
* `sup_norm_sq_le_sum_sq`: `‖u‖² ≤ ∑_a u_a²` (sup norm).
* `orders_of_bessel`: if `0 < I_aa ≤ CJ_a` and `Δ_a = I_aa^{-1/2}`, then `C⁻¹‖u‖² ≤ ∑_a(Δ_au_a)²J_a`.

Paper-specific:
* **`P1ScoreFamily.Iθ_diag_le_Jm`**: the Bessel bound `I_{n,aa} ≤ CJ_{n,a}` for every coordinate (subcritical and
  critical alike) and every design of `K_n ≥ 1` distinct points in a bounded `D`:
  - `I_{aa} ≤ ½∫s_a²dμ_T` (`info_le_half_integral_gramDens`, `gd-lem:bessel`(c));
  - `|s_a| ≤ C_ℓm_a` (`ass:score`);
  - `∫m_a²dμ_T ≤ C∫_{|ω|<K_n^{1/d}}m_a²` (`gdhs_d_paper`, first clause, radial non-increasing `m_a²`).
* **`cor_verify_d_bessel`**: `cor:verify`(d) on the concrete model with the Gaussian atoms, with the Bessel bound
  and the orders `Q ≥ c₂|u|²` derived. `Q` is the paper's `Q_K(ϑ) = ∑_a(ϑ_a-ϑ_{0a})²b_a(K)²` at `K ≍ n^{1/d}`, i.e.
  `∑_a(Δ_au_a)²J_{n,a}`.
  - Remaining inputs: `QuPbInputs` (Construction 3, `lem:tv-sum`(d) with `lem:quclose`(c)) and step (b) of
    `prop:quident`, `tr(E²) ≥ c₁∑_a(Δ_au_a)²J_{n,a} - C₁` (Construction 3).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

set_option linter.unusedSectionVars false

/-- `‖u‖² ≤ ∑_a u_a²` for the sup norm on `ℝ^q`. -/
lemma sup_norm_sq_le_sum_sq {q : ℕ} (u : Fin q → ℝ) : ‖u‖ ^ 2 ≤ ∑ a, u a ^ 2 := by
  have h : ‖u‖ ≤ √(∑ a, u a ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun b => u b ^ 2) (fun b _ => sq_nonneg _)
      (Finset.mem_univ a))
  calc ‖u‖ ^ 2 ≤ √(∑ a, u a ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun b _ => sq_nonneg _)

/-- **Orders from the Bessel bound**: if `0 < I_aa ≤ CJ_a` and `Δ_a = 1/√I_aa`, then `C⁻¹‖u‖² ≤ ∑_a(Δ_au_a)²J_a`
(`u_a² = (Δ_au_a)²I_aa`). -/
lemma orders_of_bessel {q : ℕ} {I Δ J : Fin q → ℝ} {C : ℝ} (hC : 0 < C) (hI : ∀ a, 0 < I a)
    (hle : ∀ a, I a ≤ C * J a) (hΔ : ∀ a, Δ a = 1 / √(I a)) (u : Fin q → ℝ) :
    C⁻¹ * ‖u‖ ^ 2 ≤ ∑ a, (Δ a * u a) ^ 2 * J a := by
  have key : ∀ a, C⁻¹ * u a ^ 2 ≤ (Δ a * u a) ^ 2 * J a := by
    intro a
    have e : (Δ a * u a) ^ 2 * I a = u a ^ 2 := by
      rw [hΔ, mul_pow, div_pow, Real.sq_sqrt (hI a).le]; field_simp [(hI a).ne']
    have h1 : u a ^ 2 ≤ (Δ a * u a) ^ 2 * (C * J a) := by
      rw [← e]; exact mul_le_mul_of_nonneg_left (hle a) (sq_nonneg _)
    rw [inv_mul_le_iff₀ hC]; linarith
  calc C⁻¹ * ‖u‖ ^ 2 ≤ C⁻¹ * ∑ a, u a ^ 2 :=
        mul_le_mul_of_nonneg_left (sup_norm_sq_le_sum_sq u) (inv_nonneg.2 hC.le)
    _ = ∑ a, C⁻¹ * u a ^ 2 := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun a _ => key a

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreFamily

variable (P : P1ScoreFamily q N d)

/-- **The Bessel bound `I_{n,aa} ≤ CJ_{n,a}`** (proof of `prop:quorders`, *Assumption `ass:info`*: `gd-lem:bessel`(c)
and `lem:gdhs`(d)), for every coordinate and every design of `K_n ≥ 1` distinct points in a bounded `D`; here
`J_{n,a} = ∫_{|ω|<K_n^{1/d}}m_a²`, `m_a = (1+|ω|)^{-γ_a}`. No condition on `γ_a` and none on the design beyond
boundedness. -/
theorem Iθ_diag_le_Jm (hd : 0 < d) {D : Set E} (hD : Bornology.IsBounded D) {K : ℕ → ℕ}
    {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n)) (hxD : ∀ n j, x n j ∈ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 1 ≤ K n → ∀ a, P.Iθ K x hx n a a ≤ C * P.Jm K n a := by
  have : NeZero d := ⟨hd.ne'⟩
  set f : E → ℝ := fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω) with hf
  have hCF : 0 ≤ P.C0 / P.c0 := div_nonneg P.C0_pos.le P.c0_pos.le
  obtain ⟨C₀, -, hmain⟩ := Gdhs.gdhs_d_paper (d := d) hD (P.C0 / P.c0) P.s hCF
  have hfm : Measurable f := Real.measurable_exp.comp (P.meas _ _)
  have hfi : Integrable f := P.integrable_exp _ _
  set Mx : ENNReal := max (ENNReal.ofReal C₀) (volume (ball (0 : Freq d) 1))⁻¹ with hMx
  have hMx : Mx ≠ ⊤ := (max_lt ENNReal.ofReal_lt_top
    (ENNReal.inv_lt_top.2 (measure_ball_pos _ _ one_pos))).ne
  refine ⟨P.Cℓ ^ 2 * Mx.toReal / 2 + 1, by positivity, fun n hn a => ?_⟩
  obtain ⟨h1, -, -, -⟩ := hmain f (fun _ => exp_pos _) (fun ω => by simp only [hf]; rw [P.even]) hfm hfi
    (fun ω ζ => P.f0_ratio ω ζ) (x n) (hx n) (hxD n) hn
  set ψ : ℝ → ℝ := fun t => (1 + max t 0) ^ (-P.γ a) with hψ
  have hγ := P.γ_nonneg a
  have hψanti : Antitone ψ := fun s t hst => Real.rpow_le_rpow_of_nonpos (by positivity)
    (by have := max_le_max_right 0 hst; linarith) (by linarith)
  have hψ0 : ∀ t, 0 ≤ ψ t := fun t => by positivity
  have hanti : Antitone fun t => ENNReal.ofReal (ψ t ^ 2) := fun s t hst =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hψ0 t) (hψanti hst) 2)
  have hb := h1 _ hanti
  rw [finrank_euclideanSpace_fin] at hb
  have hψm : ∀ ω : E, ψ ‖ω‖ = P.m a ω := fun ω => by
    simp only [ψ, m, wN, abs_norm, max_eq_left (norm_nonneg ω)]
  have hmm : Measurable fun ω : E => P.m a ω ^ 2 := by
    simp_rw [← hψm]; exact ((hψanti.measurable).comp measurable_norm).pow_const 2
  have hint : IntegrableOn (fun ω => P.m a ω ^ 2) (ball (0 : E) ((K n : ℝ) ^ ((d : ℝ)⁻¹))) volume := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_ball_lt_top.ne hmm.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [← hψm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hψ0 _) (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [le_max_right ‖ω‖ 0]) (by linarith))
  have hJ0 : 0 ≤ P.Jm K n a := setIntegral_nonneg measurableSet_ball fun ω _ => sq_nonneg _
  have hJ : ∫⁻ ω in ball (0 : E) ((K n : ℝ) ^ ((d : ℝ)⁻¹)), ENNReal.ofReal (ψ ‖ω‖ ^ 2) =
      ENNReal.ofReal (P.Jm K n a) := by
    rw [Jm, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => sq_nonneg _)]
    simp_rw [hψm]
  rw [hJ] at hb
  -- the Bessel inequality `I_aa ≤ ½∫s_a²dμ_T`
  set g : E → ℝ := gramDens volume (x n) f with hg
  have hg0 : ∀ ω, 0 ≤ g ω := gramDens_nonneg (x n) (fun _ => (exp_pos _).le) hfi
  have hgm : Measurable g := measurable_gramDens (x n) hfm
  have hsc : ∀ ω, P.sc a ω ^ 2 ≤ P.Cℓ ^ 2 * ψ ‖ω‖ ^ 2 := fun ω => by
    have h := P.sc_abs_le a ω
    rw [← sq_abs, ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [hψm]; exact h
  have hssf : Integrable fun ω => P.sc a ω ^ 2 * f ω := by
    refine (hfi.const_mul (P.Cℓ ^ 2)).mono' (((P.sc_meas a).pow_const 2).mul hfm).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le)]
    refine mul_le_mul_of_nonneg_right ((hsc ω).trans ?_) (exp_pos _).le
    refine mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hψ0 _) (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [le_max_right ‖ω‖ 0]) (by linarith)))
  have hI := info_le_half_integral_gramDens (μ := volume) (x n) (f := f) (s := P.sc a)
    (fun _ => (exp_pos _).le) hfi (P.integrable_sc_mul a) hssf
  have hIeq : P.Iθ K x hx n a a = (1 / 2 : ℝ) * ((specCov volume (x n) f)⁻¹ *
      specCov volume (x n) (fun ω => P.sc a ω * f ω) * (specCov volume (x n) f)⁻¹ *
      specCov volume (x n) (fun ω => P.sc a ω * f ω)).trace := by
    rw [P.Iθ_eq]; ring
  -- `∫s_a²dμ_T ≤ C_ℓ²M_x J`
  have hlint : ∫⁻ ω, ENNReal.ofReal (P.sc a ω ^ 2 * g ω) ≤
      ENNReal.ofReal (P.Cℓ ^ 2) * (Mx * ENNReal.ofReal (P.Jm K n a)) := by
    calc ∫⁻ ω, ENNReal.ofReal (P.sc a ω ^ 2 * g ω)
        ≤ ∫⁻ ω, ENNReal.ofReal (P.Cℓ ^ 2) * (ENNReal.ofReal (g ω) * ENNReal.ofReal (ψ ‖ω‖ ^ 2)) := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul (hg0 ω), ← ENNReal.ofReal_mul (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [hsc ω, hg0 ω]
      _ = ENNReal.ofReal (P.Cℓ ^ 2) * ∫⁻ ω, ENNReal.ofReal (ψ ‖ω‖ ^ 2)
            ∂(volume.withDensity fun ω => ENNReal.ofReal (g ω)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_withDensity_eq_lintegral_mul (μ := volume) (f := fun ω => ENNReal.ofReal (g ω))
              (ENNReal.measurable_ofReal.comp hgm) (g := fun ω => ENNReal.ofReal (ψ ‖ω‖ ^ 2))
              (ENNReal.measurable_ofReal.comp ((hψanti.measurable.comp measurable_norm).pow_const 2))]
          rfl
      _ ≤ _ := by gcongr
  have hint2 : ∫ ω, P.sc a ω ^ 2 * g ω ≤ P.Cℓ ^ 2 * Mx.toReal * P.Jm K n a := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hg0 ω))
      ((((P.sc_meas a).pow_const 2).mul hgm).aestronglyMeasurable)]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hMx ENNReal.ofReal_ne_top)) hlint).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal hJ0]
    ring
  rw [hIeq]
  refine hI.trans ?_
  have hM0 : 0 ≤ Mx.toReal := ENNReal.toReal_nonneg
  nlinarith [hint2, hJ0, mul_nonneg (sq_nonneg P.Cℓ) hM0]

end P1ScoreFamily

section Assemble

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N}

/-- **`cor:verify`(d) on the concrete model, Bessel bound and orders derived.** For the model of a Part 1 family
with the Gaussian atoms (`kl₁ = KL(P_u ‖ P₀)`, `kl₂ = KL(P₀ ‖ P_u)`, `trE = tr(Eₙ(u)²)`) on a design of `Kₙ → ∞`
distinct points of a bounded set, `2γ_a ≤ d`, `Θ ⊆ U`:
* the Bessel bound `I_{n,aa} ≤ CJ_{n,a}` is `Iθ_diag_le_Jm`;
* the orders `‖u‖² ≤ C∑_a(Δ_au_a)²J_{n,a}` follow from it (`orders_of_bessel`), with `I_{n,aa} > 0` from the
  matrix lower bound (`quorders_lower` at `v = e_a`);
* step 1 of `prop:quident` is `quident_klLower_model`.
Remaining inputs: `QuPbInputs` (Construction 3 at `K = ε/h`) and step (b) of `prop:quident` in the form
`tr(E²) ≥ c₁∑_a(Δ_au_a)²J_{n,a} - C₁` (the paper's `tr(E²) ≥ cQ_K(ϑ) - C`, `Q_K(ϑ) = ∑_a(ϑ_a-ϑ_{0a})²b_a(K)²`). -/
theorem cor_verify_d_bessel (hd : 0 < d) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hΘU : Θ ⊆ P.U) {Db : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded Db)
    (hxD : ∀ n j, x n j ∈ Db)
    {Q Sfull : ℝ → ℕ → (Fin q → ℝ) → ℝ} {SR : ℝ → ℝ → ℕ → (Fin q → ℝ) → ℝ} {τ : ℝ → ℝ} {ε₀ : ℝ}
    (hpb : Part1Partials.QuPbInputs (P.Iθ K x hx) (P.Jm K) Q Sfull SR τ ε₀)
    (hB : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ u ∈ P.locSet (P.Δn K x hx) Θ n,
      c₁ * ∑ a, (P.Δn K x hx n a * u a) ^ 2 * P.Jm K n a - C₁ ≤ P.trG K x hx n u) :
    InfoAss (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)) ∧
      HK (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).R
        (P.model K x hx Θ Dset O (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)).Uθ := by
  obtain ⟨C, hC, hbes⟩ := P.Iθ_diag_le_Jm hd hDb hx hxD
  have hbes' : ∀ᶠ n in atTop, ∀ a, P.Iθ K x hx n a a ≤ C * P.Jm K n a :=
    (hKt.eventually_ge_atTop 1).mono fun n hn => hbes n hn
  obtain ⟨c, hc, hlow⟩ := Part1Partials.quorders_lower hpb
  have hJpos : ∀ᶠ n in atTop, ∀ a, 0 < P.Jm K n a :=
    eventually_all.2 fun a => (P.Jm_tendsto hKt hγd a).eventually_gt_atTop 0
  have hIpos : ∀ᶠ n in atTop, ∀ a, 0 < P.Iθ K x hx n a a := by
    filter_upwards [hlow, hJpos] with n hn hJ a
    have h := hn (Pi.single a 1)
    have e1 : ∑ b, (Pi.single a (1 : ℝ) : Fin q → ℝ) b ^ 2 * P.Jm K n b = P.Jm K n a := by
      simp [Pi.single_apply]
    have e2 : (Pi.single a (1 : ℝ) : Fin q → ℝ) ⬝ᵥ (P.Iθ K x hx n *ᵥ Pi.single a 1) = P.Iθ K x hx n a a := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rw [e1, e2] at h
    exact lt_of_lt_of_le (mul_pos hc (hJ a)) h
  have hQ : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ n in atTop, ∀ u ∈ P.locSet (P.Δn K x hx) Θ n,
      c₂ * ‖u‖ ^ 2 ≤ ∑ a, (P.Δn K x hx n a * u a) ^ 2 * P.Jm K n a :=
    ⟨C⁻¹, inv_pos.2 hC, by
      filter_upwards [hbes', hIpos] with n h1 h2 u _
      exact orders_of_bessel hC h2 h1 (fun a => rfl) u⟩
  exact cor_verify_d_gauss P hx hKt hγd hΘU hpb hC hbes'
    (fun n u => ∑ a, (P.Δn K x hx n a * u a) ^ 2 * P.Jm K n a) hB hQ

end Assemble

end MLEJets.Bridge
