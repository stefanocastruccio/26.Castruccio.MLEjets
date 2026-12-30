import MLEJets.NlBetaNoiseless
import MLEJets.Constr3Mixed
import MLEJets.NlBetaQuEnv
import MLEJets.NlBetaQuErr

/-!
# `prop:quorders` with unknown smoothness: `eq:pb-lower` on the noiseless model, Construction 3 at `K = ε/h`

Paper: `supp/part1.tex` l.607-611 (Construction 3 on quasi-uniform designs, "for power envelope systems and the
logarithmic one"), l.619-628 (proof of `prop:quorders`, *Lower bound*, smoothness unknown): `s_v = v'_τ + g'`,
`v'_τ = v_τ + 2v_β log(n^{1/d}h/ε)` (here `v_τ + 2v_β(Lₙ − log K)` for any centring scale `Lₙ`), `g'` the sum of
the power envelope systems of the `s_a` and the logarithmic one of `v_βs_β^{(K)}`, `Q = (v'^2_τ + v_β²)K^d +
Σ_av_a²b_a(K)²`, and "Lemma `lem:tv-sum`(d) with `η = ½` gives `vᵀIₙv ≥ ½c_χ{1 − Cϵ − o(1)}{…}`".

Model: `NlBetaFamily` without noise in centred coordinates (`p1CovC` with `Δ = 1`). Hypotheses (`ass:nlbeta`(i) at the
truth, with Assumption F(i),(iii)): the scores `s_b = ∂_bℓ₀` of the coordinates other than `τ`, `β` are differentiable
with `|s_b| ≤ C_ew_{γ_b}`, `|∇s_b| ≤ C_gw_{γ_b+1}`, `0 ≤ 2γ_b ≤ d`; the smoothness score is differentiable with
`|∇s_β| ≤ C_g(1+|ω|)⁻¹` (and `|s_β + 2log(1+|ω|)| ≤ C_β`, a field of the family); `f₀` is slowly varying
(`ass:tr-density`(ii)); the design fills a set with nonempty interior at scale `h_n → 0`.

* `mkP v`: `v` with the `τ`, `β` coordinates set to `0` (the power coordinates).
* `symb_split_K`: `s_v = c + v_β(s_β + 2log K) + Σ_b(mkP v)_bs_b`, `c = v_τ + 2v_β(Lₙ − log K)`.
* **`nlbetaN_pb_qu`**: there are `κ > 0`, `C_q ≥ 0`, `ε₀ > 0`, construction scales `ε_c(ε) ∈ (0,½]` and `τ_R → 0` such
  that for every `ε ∈ (0,ε₀]`, `R ≥ 1`, `η ∈ (0,1]` there is `o_n → 0` with, eventually and for every `v`,
  `κ/2{(1−η)∫_{ρₙ≤|ω|≤K}s_v² − (η⁻¹C_q(τ_R² + ε²) + o_n)Q} ≤ vᵀIₙv`, `K = ε_c(ε)/h_n`, `Q` as above.
  This is the field `pb` of `Part1Partials.QuPbInputs` for the smoothness unknown.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.L2Compression MLEJets.QuClose MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The power coordinates of `v`: `τ` and `β` set to `0`. -/
def mkP (v : Fin q → ℝ) : Fin q → ℝ := fun b => if b = P.iτ ∨ b = P.iβ then 0 else v b

/-- The score of the coordinate `b` at the truth. -/
def sc (b : Fin q) (ω : E) : ℝ := P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)

lemma sum_mk (v : Fin q → ℝ) (ω : E) :
    ∑ b, P.mkP v b * P.sc b ω = ∑ b, v b * P.sc b ω - v P.iτ * P.sc P.iτ ω - v P.iβ * P.sc P.iβ ω := by
  have h : ∀ b, P.mkP v b * P.sc b ω = v b * P.sc b ω - (if b = P.iτ then v P.iτ * P.sc P.iτ ω else 0) -
      (if b = P.iβ then v P.iβ * P.sc P.iβ ω else 0) := fun b => by
    unfold mkP
    by_cases h1 : b = P.iτ
    · subst h1; simp [P.τβ]
    · by_cases h2 : b = P.iβ
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma sc_τ (ω : E) : P.sc P.iτ ω = 1 := P.score_τ _ _ _

/-- **The centred symbol at the scale `K`**: `s_v = c + v_β(s_β + 2log K) + Σ_b(mkP v)_bs_b`,
`c = v_τ + 2v_β(Lₙ − log K)`. -/
theorem symb_split_K (L : ℕ → ℝ) (n : ℕ) (v : Fin q → ℝ) (K : ℝ) (ω : E) :
    P.symb L n v ω = (v P.iτ + 2 * v P.iβ * (L n - Real.log K)) +
      (v P.iβ * (P.sc P.iβ ω + 2 * Real.log K) + ∑ b, P.mkP v b * P.sc b ω) := by
  have hv : v = ∑ b, v b • (Pi.single b 1 : Fin q → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hs : P.Dℓ P.ϑ0 P.η0 ω v = ∑ b, v b * P.sc b ω := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, sc]
  simp only [symb]
  rw [uncentreCLM_apply, map_add, map_smul, hs, smul_eq_mul, P.sum_mk]
  have := P.sc_τ ω
  simp only [sc] at this ⊢
  rw [this]
  ring

lemma sc_meas (b : Fin q) : Measurable (P.sc b) := P.measD _ _ _

lemma sc_even (b : Fin q) (ω : E) : P.sc b (-ω) = P.sc b ω := by simp only [sc, P.Dℓ0_even]


/-- `Σ_b(mkP v)_bs'_b = Σ_b(mkP v)_bs_b` when `s'` agrees with `s` off `τ`, `β`. -/
lemma sum_mkP_congr (v : Fin q → ℝ) (s' : Fin q → E → ℝ) (hs' : ∀ b, b ≠ P.iτ → b ≠ P.iβ → s' b = P.sc b)
    (ω : E) : ∑ b, P.mkP v b * s' b ω = ∑ b, P.mkP v b * P.sc b ω := by
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold mkP
  by_cases h : b = P.iτ ∨ b = P.iβ
  · simp [h]
  · push Not at h; rw [hs' b h.1 h.2]

set_option maxHeartbeats 8000000 in
/-- **`eq:pb-lower` for the smoothness unknown on quasi-uniform designs** (see the module docstring). -/
theorem nlbetaN_pb_qu (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (hii : SlowVar P.f0)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    {D : Set E} (hDi : (interior D).Nonempty) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ h n)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ρ n ≤ c / h n) :
    ∃ (κ Cq ε₀ : ℝ) (εc τf : ℝ → ℝ), 0 < κ ∧ 0 ≤ Cq ∧ 0 < ε₀ ∧ Tendsto τf atTop (𝓝 0) ∧
      (∀ ε, 0 < ε → ε ≤ ε₀ → 0 < εc ε ∧ εc ε ≤ 1 / 2) ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ R : ℝ, 1 ≤ R → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
        κ / 2 * ((1 - η) * (∫ ω in (closedAnnulus (ρ n) (εc ε / h n) : Set E), P.symb L n v ω ^ 2) -
          (η⁻¹ * Cq * (τf R ^ 2 + ε ^ 2) + o n) *
            (((v P.iτ + 2 * v P.iβ * (L n - Real.log (εc ε / h n))) ^ 2 + v P.iβ ^ 2) * (εc ε / h n) ^ d +
              ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) (εc ε / h n))) ≤
        v ⬝ᵥ (((P.p1CovC L Kd x (fun _ _ => 1)).toCovData hx (P.p1CovC_pos L Kd x _)
          (P.DrC L (fun _ _ => 1))).info n P.η0 *ᵥ v) := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set β := P.β0
  have hβd : (d : ℝ) < 2 * β := P.dim_lt
  have hβ0 : 0 < β := by linarith
  set C := P.p1CovC L Kd x (fun _ _ => 1) with hCdef
  -- the taper
  obtain ⟨c, hc⟩ := hDi
  obtain ⟨εD, hεD, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  obtain ⟨χ, hχ, hχs, hχ01, hχc, -⟩ := exists_taper c (r := εD / 4) (by positivity)
  set K₂ : Set E := closedBall c (εD / 2)
  have hK₂D : K₂ ⊆ D := (closedBall_subset_ball (by linarith)).trans (hball.trans interior_subset)
  have hK₂ : tsupport χ ⊆ interior K₂ :=
    hχs.trans ((ball_subset_ball (by linarith)).trans (interior_maximal ball_subset_closedBall isOpen_ball))
  obtain ⟨a0, Lc, hLc, hcube⟩ :=
    GaussianLean.TaperChristoffel.exists_cube_of_isBounded hχ.compact.isCompact.isBounded
  have hsupp : Function.support χ ⊆ cube a0 Lc := (subset_tsupport _).trans hcube
  have h1 : ∀ y, |χ y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hχ01 y).1], (hχ01 y).2⟩
  have hne : ∃ y, χ y ≠ 0 := ⟨c, by rw [hχc]; exact one_ne_zero⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (β + d)
  have hβm : 2 * β + d < 2 * (m : ℝ) + 2 := by linarith
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (C.x n i) y ≤ h n := by
    filter_upwards [hfill] with n hn y hy using hn y (hK₂D hy)
  -- Construction 3 with the mixed Rayleigh clause
  obtain ⟨A, C₁, Cp, C₂, γG, hA0, hC₁, hCp, hC₂, hγG, Hcon⟩ :=
    constr3_mixed_concrete C hd P.c0_pos P.C0_pos hβd P.lo P.hi P.f0_even P.integrable_logW_f0 hχ hne h1 a0 hLc
      hsupp hK₂ m hβm γ (fun b => (hγ b).1) (fun b => (hγ b).2) hx h hh hh0 hfill' ρ
  -- the power envelope systems
  set Ce' := max Ce 0
  set Cg' := max Cg 0
  set s' : Fin q → E → ℝ := fun b => if b = P.iτ ∨ b = P.iβ then fun _ => 0 else P.sc b with hs'
  have hs'eq : ∀ b, b ≠ P.iτ → b ≠ P.iβ → s' b = P.sc b := fun b h1 h2 => by
    simp only [s']; rw [ite_eq_right_iff.mpr (fun h => absurd h (by push Not; exact ⟨h1, h2⟩))]
  have hs'0 : ∀ b, (b = P.iτ ∨ b = P.iβ) → s' b = fun _ => 0 := fun b hb => by
    simp only [s']; rw [ite_eq_left hb]
  obtain ⟨C₀, Csp, hC₀, Henvp⟩ := envSys_pow_of_grad (s := s') (γ := γ)
    (fun b => by
      by_cases hb : b = P.iτ ∨ b = P.iβ
      · rw [hs'0 b hb]; exact differentiable_const _
      · push Not at hb; rw [hs'eq b hb.1 hb.2]; exact hsdiff b)
    (le_max_right Ce 0)
    (fun b ω => by
      by_cases hb : b = P.iτ ∨ b = P.iβ
      · rw [hs'0 b hb]; simp only [abs_zero]
        exact mul_nonneg (le_max_right _ _) (Part1Lower.wP_nonneg _ _)
      · push Not at hb; rw [hs'eq b hb.1 hb.2]
        exact (hsenv b hb.1 hb.2 ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Part1Lower.wP_nonneg _ _)))
    (Cg := Cg')
    (fun b ω => by
      by_cases hb : b = P.iτ ∨ b = P.iβ
      · rw [hs'0 b hb]
        have : fderiv ℝ (fun _ : E => (0 : ℝ)) ω = 0 := fderiv_const_apply _
        rw [this, norm_zero]
        exact mul_nonneg (le_max_right _ _) (Part1Lower.wP_nonneg _ _)
      · push Not at hb; rw [hs'eq b hb.1 hb.2]
        exact (hsgrad b hb.1 hb.2 ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Part1Lower.wP_nonneg _ _)))
    (fun b => ⟨(hγ b).1, by linarith [(hγ b).2]⟩)
  -- the logarithmic envelope constants
  set Cβ := P.Cβ
  have hCβ0 : 0 ≤ Cβ := (abs_nonneg _).trans (P.score_β 0)
  set Cd : ℝ := 2 + 2 * Cβ
  have hCd : 2 ≤ Cd := by simp only [Cd]; linarith
  set Aβ : ℝ := max (max (2 + Cβ) (3 * Cd)) (max (2 * Cg') 0)
  have hAβ : 3 * Cd ≤ Aβ := (le_max_right _ _).trans (le_max_left _ _)
  have hAβ0 : 0 < Aβ := by linarith
  set Cs : ℝ := max Csp 2
  -- the lower bound `eq:pb-lower` (constants independent of `ε`)
  set aτ : ℝ := 2 * β + (d : ℝ) / 2
  obtain ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, Hpb⟩ := P.nlbetaN_pb_lower L Kd x (fun _ _ => 1) hx hii hχ hne a0 hLc
    hsupp h1 (aτ := aτ) le_rfl Cs
  -- `ε₀` and the construction scales
  set Ef : ℝ → ℝ := fun t => Real.sqrt (A * t ^ (2 * β)) + C₁ * t ^ β * (1 + Real.log (1 / t))
  have hEf : Tendsto Ef (𝓝[>] 0) (𝓝 0) := by
    have hinv := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
    have hpos_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    have hxb : ∀ s : ℝ, 0 < s → Tendsto (fun x : ℝ => x ^ s) (𝓝[>] 0) (𝓝 0) := fun s hs => by
      have := ((Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simp only [Real.zero_rpow hs.ne'] at this
      exact this
    have hla : Tendsto (fun x : ℝ => Real.log (1 / x) * x ^ β) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_rpow_atTop 1 hβ0).tendsto_div_nhds_zero
      have h2 := h1.comp hinv
      refine h2.congr' ?_
      filter_upwards [hpos_ev] with x hx
      simp only [Function.comp, Real.rpow_one, one_div, Real.inv_rpow hx.le, div_inv_eq_mul]
    have h1 : Tendsto (fun x : ℝ => Real.sqrt (A * x ^ (2 * β))) (𝓝[>] 0) (𝓝 0) := by
      have := ((hxb (2 * β) (by positivity)).const_mul A).sqrt
      simpa using this
    have h2 := ((hxb β hβ0).add hla).const_mul C₁
    simp only [zero_add, mul_zero] at h2
    have := h1.add h2
    simp only [add_zero] at this
    refine this.congr fun x => ?_
    simp only [Ef]; ring
  set ε₀ : ℝ := min (1 / 4) (1 / (2 * (1 + Real.sqrt γG)))
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hεc : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ Ef t ≤ ε := fun ε hε => by
    obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ := ((hEf.eventually (ge_mem_nhds hε)).and
      ((eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds) |>.and
        self_mem_nhdsWithin).exists
    exact ⟨t, ht0, ht2, ht1⟩
  choose! εc hεc0 hεc2 hεcE using hεc
  -- the Rayleigh constant
  set Cr : ℝ := max (Cp * Ce' / C₀) (C₂ * Cd / (2 * Aβ))
  have hCr0 : 0 ≤ Cr := le_trans (by have := le_max_right Ce 0; positivity) (le_max_left _ _)
  obtain ⟨CS', hCS', Herr⟩ := qu_err_tendsto (d := d) hd γ hγ (Cc := Cc) (Cb := Cb) (C₀ := C₀) (A := Aβ)
    (r := √d * (2 * Real.pi / Lc)) hCc hCb hC₀.le hAβ0.le (by positivity)
  set Cq : ℝ := Cb * CS' * max 1 (Cr ^ 2)
  have hCq : 0 ≤ Cq := by positivity
  refine ⟨κ, Cq, ε₀, εc, fun R => tauR (angFT (cplx χ)) aτ R, hκ, hCq, hε₀, tauR_taper_tendsto hχ aτ,
    fun ε hε _ => ⟨hεc0 ε hε, hεc2 ε hε⟩, fun ε hε hεle R hR η hη0 hη1 => ?_⟩
  set t := εc ε with htdef
  have ht0 : 0 < t := hεc0 ε hε
  have ht2 : t ≤ 1 / 2 := hεc2 ε hε
  have htE : Ef t ≤ ε := hεcE ε hε
  set ϵ : ℝ := Real.sqrt (A * t ^ (2 * β))
  set ϵL : ℝ := C₁ * t ^ β * (1 + Real.log (1 / t))
  have hϵ0 : 0 ≤ ϵ := Real.sqrt_nonneg _
  have hlog0 : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht0]; linarith)
  have hϵL0 : 0 ≤ ϵL := by positivity
  have hEsplit : ϵ + ϵL ≤ ε := htE
  have hϵε : ϵ ≤ ε := by linarith
  have hϵLε : ϵL ≤ ε := by linarith
  have hε4 : ε ≤ 1 / 4 := hεle.trans (min_le_left _ _)
  have hA16 : A * t ^ (2 * β) ≤ 1 / 16 := by
    have h2 : ϵ ^ 2 = A * t ^ (2 * β) := Real.sq_sqrt (by positivity)
    rw [← h2]; nlinarith
  have hC14 : C₁ * t ^ β * (1 + Real.log (1 / t)) ≤ 1 / 4 := by linarith
  have hεU1 : 2 * (1 + Real.sqrt γG) * ϵ ≤ 1 := by
    have h1' : ε ≤ 1 / (2 * (1 + Real.sqrt γG)) := hεle.trans (min_le_right _ _)
    have hp : 0 < 2 * (1 + Real.sqrt γG) := by positivity
    rw [le_div_iff₀ hp] at h1'
    nlinarith
  obtain ⟨k, e, he, Wh', Hn⟩ := Hcon t ht0 ht2 hA16 hC14
  set Kp : ℕ → ℝ := fun n => t / h n with hKpdef
  have hKp : Tendsto Kp atTop atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩)).const_mul_atTop ht0
    refine this.congr fun n => ?_
    simp only [Function.comp, Kp, div_eq_mul_inv]
  have hρE : ∀ᶠ n in atTop, 2 ≤ ρ n ∧ √d * (2 * Real.pi / Lc) < ρ n ∧ ρ n ≤ Kp n := by
    filter_upwards [hρT.eventually_ge_atTop (max 2 (√d * (2 * Real.pi / Lc) + 1)), hρK t ht0] with n h1' h2'
    exact ⟨(le_max_left _ _).trans h1', lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans h1'), h2'⟩
  obtain ⟨oL, oD, hoL, hoD, Hev⟩ := Herr hKp hρE
  refine ⟨fun n => |oL n| + η⁻¹ * Cb * R ^ 2 * |oD n|, ?_, ?_⟩
  · have := hoL.abs.add (hoD.abs.const_mul (η⁻¹ * Cb * R ^ 2))
    simpa using this
  filter_upwards [Hn, Hev, hρT.eventually_ge_atTop (max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / Lc))) 1))]
    with n hn hev hρn v
  have hhn := hh n
  set K := t / h n with hKdef
  have hK0 : 0 < K := div_pos ht0 hhn
  obtain ⟨M', u, ut, hu1, hgram, hclose, hray⟩ := hn
  -- the data
  set c0 : ℝ := v P.iτ + 2 * v P.iβ * (L n - Real.log K)
  set gβ : E → ℝ := fun ω => P.sc P.iβ ω + 2 * Real.log K
  set g₁ : E → ℝ := fun ω => ∑ b, P.mkP v b * P.sc b ω
  set g₂ : E → ℝ := fun ω => (v P.iτ + 2 * v P.iβ * L n) + v P.iβ * P.sc P.iβ ω
  set g' : E → ℝ := fun ω => v P.iβ * gβ ω + g₁ ω
  have hsym : ∀ ω, P.symb L n v ω = g₁ ω + g₂ ω := fun ω => by
    rw [P.symb_split_K L n v K ω]; simp only [g₁, g₂]; ring
  have hcg : ∀ ω, c0 + g' ω = P.symb L n v ω := fun ω => by
    rw [P.symb_split_K L n v K ω]
  -- the envelope system
  set Λ : E → ℝ := lamE K⁻¹
  set m : E → ℝ := fun ω => Aβ * |v P.iβ| * Λ ω + powM C₀ (fun b => |P.mkP v b|) γ ω
  set o : E → ℝ := fun ω => Aβ * |v P.iβ| * (1 + ‖ω‖)⁻¹ + powO C₀ (fun b => |P.mkP v b|) γ ω
  have hosc := (logOsc_of_centred (g := P.sc P.iβ) (C := Cβ) (fun ω => P.score_β ω) hK0)
  have henvL := logGrad_envSys hd hK0 (g := gβ) ((hsdiff P.iβ).add_const _) (Cm := 2 + Cβ) (Cd := Cd) (Cg := Cg')
    (fun ω => by simpa [gβ] using hosc.2 ω)
    (fun ω k' => by
      have := hosc.1 ω k'
      simpa [gβ, add_sub_add_right_eq_sub] using this)
    (fun ω => by
      have hf : fderiv ℝ gβ ω = fderiv ℝ (P.sc P.iβ) ω := by
        simp only [gβ]; exact fderiv_add_const _
      rw [hf]
      exact (hβgrad ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (v P.iβ) (latK d (2 * Real.pi / Lc) (ρ n) K)
  have henvP := Henvp (latK d (2 * Real.pi / Lc) (ρ n) K) (P.mkP v)
  have hgP : (fun ω => ∑ b, P.mkP v b * s' b ω) = g₁ := funext fun ω => P.sum_mkP_congr v s' hs'eq ω
  rw [hgP] at henvP
  have henv : EnvSys (latK d (2 * Real.pi / Lc) (ρ n) K) g' m o Cs :=
    EnvSys.add (EnvSys.mono' henvL (le_trans one_le_two (le_max_right _ _)) (le_max_right _ _))
      (EnvSys.mono' henvP (le_trans one_le_two (le_max_right _ _)) (le_max_left _ _))
  -- the Rayleigh error
  set Bw : Fin q → ℝ := fun b => Ce' * |P.mkP v b|
  set Bb : ℝ := Cd * |v P.iβ| / 2
  set dk : E → ℝ := fun k' => Cp * ϵ * ∑ b, Bw b * (1 + ‖k'‖) ^ (-γ b) + C₂ * ϵL * Bb
  set ε' : ℝ := Cr * ε
  have hΛ1 : ∀ ω, 1 ≤ Λ ω := fun ω => one_le_lamE _ _
  have hΛm : Measurable Λ := by
    show Measurable fun ω : E => lamE K⁻¹ ω
    unfold lamE
    fun_prop
  have hdk : ∀ k' ∈ latK d (2 * Real.pi / Lc) (ρ n) K, dk k' ≤ ε' * m k' := fun k' _ => by
    have hp : Cp * ϵ * ∑ b, Bw b * (1 + ‖k'‖) ^ (-γ b) =
        (Cp * Ce' / C₀) * ϵ * powM C₀ (fun b => |P.mkP v b|) γ k' := by
      simp only [powM, Bw, wP, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      field_simp
    have hpow0 : 0 ≤ powM C₀ (fun b => |P.mkP v b|) γ k' := by
      unfold powM; exact mul_nonneg hC₀.le (Finset.sum_nonneg fun b _ =>
        mul_nonneg (abs_nonneg _) (Part1Lower.wP_nonneg _ _))
    have hl : C₂ * ϵL * Bb = (C₂ * Cd / (2 * Aβ)) * ϵL * (Aβ * |v P.iβ|) := by
      simp only [Bb]; field_simp
    have hr1 : Cp * Ce' / C₀ ≤ Cr := le_max_left _ _
    have hr2 : C₂ * Cd / (2 * Aβ) ≤ Cr := le_max_right _ _
    have hc1 : 0 ≤ Cp * Ce' / C₀ := by have := le_max_right Ce 0; positivity
    have hc2 : 0 ≤ C₂ * Cd / (2 * Aβ) := by positivity
    have hAv : 0 ≤ Aβ * |v P.iβ| := by positivity
    show Cp * ϵ * ∑ b, Bw b * (1 + ‖k'‖) ^ (-γ b) + C₂ * ϵL * Bb ≤
      Cr * ε * (Aβ * |v P.iβ| * Λ k' + powM C₀ (fun b => |P.mkP v b|) γ k')
    rw [hp, hl]
    have e1 : (Cp * Ce' / C₀) * ϵ * powM C₀ (fun b => |P.mkP v b|) γ k' ≤
        Cr * ε * powM C₀ (fun b => |P.mkP v b|) γ k' :=
      mul_le_mul_of_nonneg_right (mul_le_mul hr1 hϵε hϵ0 hCr0) hpow0
    have e2 : (C₂ * Cd / (2 * Aβ)) * ϵL * (Aβ * |v P.iβ|) ≤ Cr * ε * (Aβ * |v P.iβ| * Λ k') := by
      have : Aβ * |v P.iβ| ≤ Aβ * |v P.iβ| * Λ k' := le_mul_of_one_le_right hAv (hΛ1 k')
      calc _ ≤ Cr * ε * (Aβ * |v P.iβ|) := mul_le_mul_of_nonneg_right (mul_le_mul hr2 hϵLε hϵL0 hCr0) hAv
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  -- the Rayleigh clause for `s_v`
  have hg₁m : Measurable g₁ := Finset.measurable_sum _ fun b _ => (P.sc_meas b).const_mul _
  have hg₂m : Measurable g₂ := measurable_const.add ((P.sc_meas _).const_mul _)
  have hray' : ∀ i, |(star (u i) ⬝ᵥ ((l2Mat (csMeas volume) (csBasis P.f0 (x n ∘ e n) (Wh'.W n)⁻¹)
      (fun p => P.symb L n v p.1)).map (fun y : ℝ => (y : ℂ)) *ᵥ u i)).re -
      P.symb L n v (lcPt d (2 * Real.pi / Lc) i.1)| ≤
      ekC P.f0 χ (P.symb L n v) (lcPt d (2 * Real.pi / Lc) i.1) + dk (lcPt d (2 * Real.pi / Lc) i.1) := by
    intro i
    have hsymf : P.symb L n v = fun ω => g₁ ω + g₂ ω := funext hsym
    rw [hsymf]
    exact hray i g₁ g₂ Bw Bb hg₁m hg₂m (fun ω => by simp only [g₁, P.sc_even])
      (fun ω => by simp only [g₂, P.sc_even]) (fun b => by positivity)
      (fun ω => by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [abs_mul]
        by_cases hb : b = P.iτ ∨ b = P.iβ
        · have h0 : P.mkP v b = 0 := by simp only [mkP, ite_eq_left hb]
          rw [h0, abs_zero, zero_mul]
          exact mul_nonneg (mul_nonneg (le_max_right _ _) (abs_nonneg _)) (by positivity)
        · have h0 : P.mkP v b = v b := by simp only [mkP, ite_eq_right hb]
          push Not at hb
          have h1' := hsenv b hb.1 hb.2 ω
          have : |P.sc b ω| ≤ Ce' * (1 + ‖ω‖) ^ (-γ b) :=
            h1'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Part1Lower.wP_nonneg _ _))
          calc |P.mkP v b| * |P.sc b ω| ≤ |P.mkP v b| * (Ce' * (1 + ‖ω‖) ^ (-γ b)) :=
                mul_le_mul_of_nonneg_left this (abs_nonneg _)
            _ = _ := by simp only [Bw]; ring)
      (by positivity)
      (fun ω => by
        have h1' := hosc.1 ω (lat Lc i.1)
        rw [sqrt_logW_eq]
        have e : g₂ ω - g₂ (lat Lc i.1) = v P.iβ * (P.sc P.iβ ω - P.sc P.iβ (lat Lc i.1)) := by
          simp only [g₂]; ring
        rw [e, abs_mul]
        calc |v P.iβ| * |P.sc P.iβ ω - P.sc P.iβ (lat Lc i.1)| ≤
            |v P.iβ| * ((2 + 2 * Cβ) * (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖lat Lc i.1‖))|)) :=
              mul_le_mul_of_nonneg_left h1' (abs_nonneg _)
          _ = _ := by simp only [Bb, Cd]; ring)
  -- `eq:pb-lower`
  have Hv := Hpb k e he Wh' n (ρ n) K R (by linarith) hρn M' u ut (2 * (1 + Real.sqrt γG) * ϵ) hu1 hgram hclose
    (by positivity) hεU1 v
  simp only [one_mul] at Hv
  have H := Hv c0 ε' g' m o dk
    ((measurable_const.mul ((P.sc_meas _).add measurable_const)).add hg₁m)
    ((measurable_const.mul hΛm).add (continuous_powM _ _ _).measurable)
    ((measurable_const.mul (Measurable.inv (measurable_const.add measurable_norm))).add
      (continuous_powO _ _ _).measurable)
    henv hdk hcg hray' η hη0 hη1
  have hAv : 0 ≤ Aβ * |v P.iβ| := by positivity
  obtain ⟨hEl, hEd⟩ := hev c0 (v P.iβ) (P.mkP v) m o R (tauR (angFT (cplx χ)) aτ R) ε' henv.m_nonneg
    henv.o_nonneg (fun ω _ => le_of_eq (by simp only [m, powM]; ring))
    (fun ω _ => by
      have hw1 : wP 1 ω = (1 + ‖ω‖)⁻¹ := by simp only [wP, Real.rpow_neg_one]
      have e : o ω = (1 + ‖ω‖)⁻¹ * (C₀ * ∑ b, |P.mkP v b| * wP (γ b) ω + Aβ * |v P.iβ|) := by
        simp only [o, powO]; rw [← Finset.sum_mul, hw1]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (le_mul_of_one_le_right hAv (hΛ1 ω)) _)
        (by positivity))
  set S := ∫ ω in (closedAnnulus (ρ n) K : Set E), P.symb L n v ω ^ 2
  set El := ElatC d Cc (√d * (2 * Real.pi / Lc)) (ρ n) K c0 m o
  set Ed := EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' (ρ n) K m o
  set τR := tauR (angFT (cplx χ)) aτ R
  set Qx := (c0 ^ 2 + v P.iβ ^ 2) * K ^ d + ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) K
  set V := v ⬝ᵥ (((P.p1CovC L Kd x (fun _ _ => 1)).toCovData hx (P.p1CovC_pos L Kd x _)
    (P.DrC L (fun _ _ => 1))).info n P.η0 *ᵥ v)
  have hQ0 : 0 ≤ Qx := by
    have : 0 ≤ ∑ b, P.mkP v b ^ 2 * bSqP d (γ b) K := Finset.sum_nonneg fun b _ =>
      mul_nonneg (sq_nonneg _) (by
        unfold bSqP; exact setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _)
    have : 0 ≤ K ^ d := by positivity
    positivity
  have hEl' : El ≤ |oL n| * Qx := hEl.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hQ0)
  have hmax : τR ^ 2 + ε' ^ 2 ≤ max 1 (Cr ^ 2) * (τR ^ 2 + ε ^ 2) := by
    have h1' : (1 : ℝ) ≤ max 1 (Cr ^ 2) := le_max_left _ _
    have h2' : Cr ^ 2 ≤ max 1 (Cr ^ 2) := le_max_right _ _
    simp only [ε', mul_pow]
    nlinarith [sq_nonneg τR, sq_nonneg ε]
  have hEd' : Ed ≤ Cb * (R ^ 2 * |oD n| * Qx) + Cq * (τR ^ 2 + ε ^ 2) * Qx := by
    refine hEd.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _)
        (sq_nonneg _)) hQ0) hCb
    · have : Cb * (CS' * Qx) * (τR ^ 2 + ε' ^ 2) ≤ Cb * (CS' * Qx) * (max 1 (Cr ^ 2) * (τR ^ 2 + ε ^ 2)) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
      calc Cb * ((τR ^ 2 + ε' ^ 2) * CS' * Qx) = Cb * (CS' * Qx) * (τR ^ 2 + ε' ^ 2) := by ring
        _ ≤ _ := this
        _ = Cq * (τR ^ 2 + ε ^ 2) * Qx := by simp only [Cq]; ring
  have h1' : (1 - η) * El ≤ |oL n| * Qx := by
    have hoQ : 0 ≤ |oL n| * Qx := mul_nonneg (abs_nonneg _) hQ0
    have h1η : 0 ≤ 1 - η := by linarith
    calc (1 - η) * El ≤ (1 - η) * (|oL n| * Qx) := mul_le_mul_of_nonneg_left hEl' h1η
      _ ≤ |oL n| * Qx := by nlinarith
  have h2' : η⁻¹ * Ed ≤ η⁻¹ * (Cb * (R ^ 2 * |oD n| * Qx) + Cq * (τR ^ 2 + ε ^ 2) * Qx) :=
    mul_le_mul_of_nonneg_left hEd' (inv_nonneg.2 hη0.le)
  have hY : (1 - η) * S - (η⁻¹ * Cq * (τR ^ 2 + ε ^ 2) + (|oL n| + η⁻¹ * Cb * R ^ 2 * |oD n|)) * Qx ≤
      (1 - η) * (S - El) - η⁻¹ * Ed := by
    have e : (1 - η) * S - (η⁻¹ * Cq * (τR ^ 2 + ε ^ 2) + (|oL n| + η⁻¹ * Cb * R ^ 2 * |oD n|)) * Qx =
        (1 - η) * S - |oL n| * Qx - η⁻¹ * (Cb * (R ^ 2 * |oD n| * Qx) + Cq * (τR ^ 2 + ε ^ 2) * Qx) := by ring
    rw [e]; linarith
  calc κ / 2 * ((1 - η) * S - (η⁻¹ * Cq * (τR ^ 2 + ε ^ 2) + (|oL n| + η⁻¹ * Cb * R ^ 2 * |oD n|)) * Qx)
      ≤ κ / 2 * ((1 - η) * (S - El) - η⁻¹ * Ed) := mul_le_mul_of_nonneg_left hY (by positivity)
    _ ≤ V := by linarith

end NlBetaFamily

end MLEJets.NlBeta
