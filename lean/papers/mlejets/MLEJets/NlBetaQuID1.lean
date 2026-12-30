import MLEJets.Constr3TrGen
import MLEJets.NlBetaQuPb

/-!
# (ID1) of `prop:kl-ID` for a family of nonlinear symbols from envelope data (Construction 3 + bookkeeping)

Paper: `supp/part1.tex`, proof of `prop:quident` ("(ID1) […] Construction 3 at `K = ε/h` […] `lem:quclose`(c)"),
proof of `prop:quorders` (*Lower bound*, error bookkeeping `E_lat = o(Q)`, `E_diag ≤ C_b{R²o(1) + (τ_R² + ε'²)C}Q`),
and proof of `prop:qumle`, *(K) on `Uₙ`* ("The non-constant part `g_p^≤` of `r^≤` has an envelope system on `𝒦`
(power systems […] plus a logarithmic one with `B = C|β − β₀|`) […] The verification of (ID1) in the proof of
`prop:quident` applies to `r^≤`, with `ass:nlbeta`(iv) at the scale `K`").

* `envSys_subset` (general): an envelope system on `𝒦` is one on every `𝒦' ⊆ 𝒦`.
* `QuSymEnv`: the symbol-level data at scale `K` of one symbol `G` (the hypotheses of the paper's argument):
  `G = g₁ + g₂` with a power envelope `|g₁| ≤ Σ_bB_bw_{γ_b}` and a logarithmic oscillation
  `|g₂(ω) − g₂(k)| ≤ 2B√logW(k,ω)` (the mixed Rayleigh clause of Construction 3, `lem:quclose`(c)); an envelope
  system `(G − c, m, o)` on `{ρ ≤ |k| ≤ K}` with `m ≥ C₀'(Σ_bB_bw_{γ_b} + B)` there and
  `m ≤ C₀Σ_b|v_b|w_{γ_b} + A|v_β|Λ_K`, `o ≤ (1+|ω|)⁻¹(…)` on `|ω| ≤ 2K` (power systems plus the logarithmic one);
  the band bound `c_BQ_K ≤ ∫_{ρ≤|ω|≤K}G² + C_B`, `Q_K = (c² + v_β²)K^d + Σ_bv_b²b_{γ_b}(K)²` (`ass:nlbeta`(iv) at
  scale `K`, in the form used for the error absorption), and the identification bound `I ≤ ∫_{ρ≤|ω|≤K}G²`.
* **`id1_of_quSymEnv`**: on a design filling a set with nonempty interior at scale `h_n → 0`, for `f₀` with power
  bounds, if for every construction scale `t ∈ (0, ½]` eventually every `u ∈ Uₙ` has a symbol `S n u c_p`
  (`|c_p| ≤ C_p`) with the data `QuSymEnv` at `K = t/h_n` and `I = c_U|u|² − C_U` (`c_U > 0`, `C_U` may depend on `t`), then
  `tr((ΠM_{S}Π)²) ≥ c₁|u|² − C₁` eventually on `Uₙ`, for any whitening. This is (ID1) with the trace on the full
  design; the constants `κ`, `R`, `ε`, `η = ½` are fixed inside the proof.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.L2Compression MLEJets.QuClose MLEJets.Part1Lower MLEJets.QuCloseC

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- An envelope system on `𝒦` is one on every subset. -/
theorem envSys_subset {S S' : Set E} {g' m o : E → ℝ} {Cs : ℝ} (h : EnvSys S g' m o Cs) (hS : S' ⊆ S) :
    EnvSys S' g' m o Cs :=
  ⟨h.m_nonneg, h.o_nonneg, h.m_comp, h.o_comp, h.s1a, fun k hk => h.s1b k (hS hk),
    fun k hk => h.s2 k (hS hk)⟩

/-- The lattice frequencies of `𝒦 = latK` lie in `{ρ ≤ |k| ≤ K}`. -/
theorem latK_subset {a ρ K : ℝ} (ha : 0 < a) :
    latK d a ρ K ⊆ {k : E | ρ ≤ ‖k‖ ∧ ‖k‖ ≤ K} := by
  rintro _ ⟨m, hm, rfl⟩
  exact (mem_annIdx ha m).1 hm

/-- **Symbol-level data of (ID1) at scale `K`** for one symbol `G` (see the module docstring). -/
def QuSymEnv {p : ℕ} (f0 : E → ℝ) (γ : Fin p → ℝ) (C₀ A C0' Cs cB CB : ℝ) (ρ K : ℝ) (G : E → ℝ) (I : ℝ) :
    Prop :=
  ∃ (g₁ g₂ : E → ℝ) (Bw : Fin p → ℝ) (B c vβ : ℝ) (v : Fin p → ℝ) (m o : E → ℝ),
    (∀ ω, G ω = g₁ ω + g₂ ω) ∧ Measurable g₁ ∧ Measurable g₂ ∧ (∀ ω, g₁ (-ω) = g₁ ω) ∧
    (∀ ω, g₂ (-ω) = g₂ ω) ∧ (∀ b, 0 ≤ Bw b) ∧ (∀ ω, |g₁ ω| ≤ ∑ b, Bw b * (1 + ‖ω‖) ^ (-γ b)) ∧ 0 ≤ B ∧
    (∀ k ω, |g₂ ω - g₂ k| ≤ 2 * B * Real.sqrt (logW k ω)) ∧ Integrable (fun ω => G ω * f0 ω) ∧
    Measurable m ∧ Measurable o ∧ EnvSys {k : E | ρ ≤ ‖k‖ ∧ ‖k‖ ≤ K} (fun ω => G ω - c) m o Cs ∧
    (∀ k : E, ρ ≤ ‖k‖ → ‖k‖ ≤ K → C0' * (∑ b, Bw b * (1 + ‖k‖) ^ (-γ b) + B) ≤ m k) ∧
    (∀ ω : E, ‖ω‖ ≤ 2 * K → m ω ≤ C₀ * ∑ b, |v b| * wP (γ b) ω + A * |vβ| * lamE K⁻¹ ω) ∧
    (∀ ω : E, ‖ω‖ ≤ 2 * K →
      o ω ≤ (1 + ‖ω‖)⁻¹ * (C₀ * ∑ b, |v b| * wP (γ b) ω + A * |vβ| * lamE K⁻¹ ω)) ∧
    cB * ((c ^ 2 + vβ ^ 2) * K ^ d + ∑ b, v b ^ 2 * bSqP d (γ b) K) ≤
      (∫ ω in (closedAnnulus ρ K : Set E), G ω ^ 2) + CB ∧
    I ≤ ∫ ω in (closedAnnulus ρ K : Set E), G ω ^ 2

/-- `√(A t^{2β}) → 0` and `C₁t^β(1 + log(1/t)) → 0` as `t → 0⁺`. -/
theorem constr3_scales_tendsto {A C₁ β : ℝ} (hβ : 0 < β) :
    Tendsto (fun t : ℝ => Real.sqrt (A * t ^ (2 * β))) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t : ℝ => C₁ * t ^ β * (1 + Real.log (1 / t))) (𝓝[>] 0) (𝓝 0) := by
  have hinv := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  have hpos_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have hxb : ∀ s : ℝ, 0 < s → Tendsto (fun x : ℝ => x ^ s) (𝓝[>] 0) (𝓝 0) := fun s hs => by
    have := ((Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [Real.zero_rpow hs.ne'] at this
    exact this
  have hla : Tendsto (fun x : ℝ => Real.log (1 / x) * x ^ β) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop 1 hβ).tendsto_div_nhds_zero
    have h2 := h1.comp hinv
    refine h2.congr' ?_
    filter_upwards [hpos_ev] with x hx
    simp only [Function.comp, Real.rpow_one, one_div, Real.inv_rpow hx.le, div_inv_eq_mul]
  refine ⟨?_, ?_⟩
  · have := ((hxb (2 * β) (by positivity)).const_mul A).sqrt
    simpa using this
  · have h2 := ((hxb β hβ).add hla).const_mul C₁
    simp only [zero_add, mul_zero] at h2
    refine h2.congr fun x => ?_
    ring

set_option maxHeartbeats 2000000 in
/-- **(ID1) from symbol-level envelope data** (Construction 3 at `K = t/h`, `lem:tv-sum`(d) with `η = ½`, the
bookkeeping `qu_err_tendsto`, the band bound and the identification bound): see the module docstring. -/
theorem id1_of_quSymEnv {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (C : Bridge.P1CovData q N d) (hd : 1 ≤ d) {cf Cf β : ℝ} (hcf : 0 < cf)
    (hCf : 0 < Cf) (hβ : (d : ℝ) < 2 * β)
    (hflo : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ C.f0 ω) (hfup : ∀ ω, C.f0 ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)))
    (heven : ∀ ω, C.f0 (-ω) = C.f0 ω)
    (hWi : ∀ k : E, Integrable fun ω => logW k ω * C.f0 ω) (hii : SlowVar C.f0)
    (hx : ∀ n, Function.Injective (C.x n))
    {D : Set E} (hDi : (interior D).Nonempty) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (C.x n i) y ≤ h n)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ρ n ≤ c / h n)
    {p : ℕ} (γ : Fin p → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d)
    {C₀ A C0' Cs cB CB Cp : ℝ} (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hC0' : 0 < C0') (hcB : 0 < cB)
    {M : Type*} (U : ℕ → Set M) (nrm : M → ℝ) (S : ℕ → M → ℝ → E → ℝ)
    (hS : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ cU CU : ℝ, 0 < cU ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∃ cp : ℝ, |cp| ≤ Cp ∧
      QuSymEnv C.f0 γ C₀ A C0' Cs cB CB (ρ n) (t / h n) (S n u cp) (cU * nrm u ^ 2 - CU)) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ (Wh : C.Whitening), ∀ u ∈ U n, ∃ cp : ℝ, |cp| ≤ Cp ∧
      c₁ * nrm u ^ 2 - C₁ ≤
        (l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => S n u cp p.1) *
          l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => S n u cp p.1)).trace := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β := by linarith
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
  obtain ⟨mdeg, hm⟩ := exists_nat_gt (β + d)
  have hβm : 2 * β + d < 2 * (mdeg : ℝ) + 2 := by linarith
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (C.x n i) y ≤ h n := by
    filter_upwards [hfill] with n hn y hy using hn y (hK₂D hy)
  set aτ : ℝ := 2 * β + (d : ℝ) / 2
  have ha2π : 0 < 2 * Real.pi / Lc := by positivity
  -- Construction 3, trace form
  obtain ⟨κ, Cb, Cc, ρ₁, A', C₁, Cp', C₂, γG, hκ, hCb, hCc, hA', hC₁, hCp', hC₂, hγG, Hc3⟩ :=
    Part1Lower.constr3_tr_lower_mixed C hd hcf hCf hβ hflo hfup heven hWi hii hχ hne h1 a0 hLc hsupp hK₂ mdeg hβm
      γ (fun b => (hγ b).1) (fun b => (hγ b).2) hx h hh hh0 hfill' ρ (aτ := aτ) le_rfl Cs
  -- the bookkeeping
  obtain ⟨CS', hCS', Herr⟩ := qu_err_tendsto (d := d) hd γ hγ (Cc := Cc) (Cb := Cb) (C₀ := C₀) (A := A)
    (r := √d * (2 * Real.pi / Lc)) hCc hCb hC₀ hA (by positivity)
  -- the small constant
  set δ : ℝ := cB / 16
  have hδ : 0 < δ := by positivity
  set W : ℝ := 2 * Cb * CS' + 1
  have hW : 0 < W := by positivity
  -- `R`
  obtain ⟨R, hR0, hRτ⟩ : ∃ R : ℝ, 0 ≤ R ∧ W * tauR (angFT (cplx χ)) aτ R ^ 2 ≤ δ := by
    have ht := ((tauR_taper_tendsto hχ aτ).pow 2).const_mul W
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at ht
    obtain ⟨R, hR⟩ := ((ht.eventually (ge_mem_nhds hδ)).and (eventually_ge_atTop 0)).exists
    exact ⟨R, hR.2, hR.1⟩
  -- the construction scale `t`
  obtain ⟨hϵt, hϵLt⟩ := constr3_scales_tendsto (A := A') (C₁ := C₁) hβ0
  set ϵf : ℝ → ℝ := fun t => Real.sqrt (A' * t ^ (2 * β))
  set ϵLf : ℝ → ℝ := fun t => C₁ * t ^ β * (1 + Real.log (1 / t))
  set ε'f : ℝ → ℝ := fun t => (Cp' * ϵf t + C₂ * ϵLf t) / C0'
  have hε't : Tendsto ε'f (𝓝[>] 0) (𝓝 0) := by
    have := ((hϵt.const_mul Cp').add (hϵLt.const_mul C₂)).div_const C0'
    simpa using this
  have hsq : Tendsto (fun t => W * ε'f t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hε't.pow 2).const_mul W
  set c4 : ℝ := min (1 / 4) (1 / (2 * (1 + Real.sqrt γG)))
  have hc4 : 0 < c4 := lt_min (by norm_num) (by positivity)
  obtain ⟨t, ⟨⟨⟨⟨ht1, ht2⟩, ht3⟩, ht4⟩, ht0⟩⟩ := (((((hϵt.eventually (ge_mem_nhds hc4)).and
    (hϵLt.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).and
    (hsq.eventually (ge_mem_nhds hδ))).and
    ((eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds)).and
    self_mem_nhdsWithin).exists
  have ht0' : 0 < t := ht0
  have hϵ0 : 0 ≤ ϵf t := Real.sqrt_nonneg _
  have hA16 : A' * t ^ (2 * β) ≤ 1 / 16 := by
    have h2 : ϵf t ^ 2 = A' * t ^ (2 * β) := Real.sq_sqrt (by positivity)
    have : ϵf t ≤ 1 / 4 := ht1.trans (min_le_left _ _)
    rw [← h2]; nlinarith
  have hεU1 : 2 * (1 + Real.sqrt γG) * ϵf t ≤ 1 := by
    have h1' : ϵf t ≤ 1 / (2 * (1 + Real.sqrt γG)) := ht1.trans (min_le_right _ _)
    have hp : 0 < 2 * (1 + Real.sqrt γG) := by positivity
    rw [le_div_iff₀ hp] at h1'
    linarith
  -- the scales
  set Kp : ℕ → ℝ := fun n => t / h n with hKpdef
  have hKp : Tendsto Kp atTop atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩)).const_mul_atTop
      ht0'
    refine this.congr fun n => ?_
    simp only [Function.comp, Kp, div_eq_mul_inv]
  have hρE : ∀ᶠ n in atTop, 2 ≤ ρ n ∧ √d * (2 * Real.pi / Lc) < ρ n ∧ ρ n ≤ Kp n := by
    filter_upwards [hρT.eventually_ge_atTop (max 2 (√d * (2 * Real.pi / Lc) + 1)), hρK t ht0'] with n h1' h2'
    exact ⟨(le_max_left _ _).trans h1', lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans h1'), h2'⟩
  obtain ⟨oL, oD, hoL, hoD, Hev⟩ := Herr hKp hρE
  have Hn := Hc3 t ht0' ht4 hA16 ht2 hεU1 R hR0
    (hρT.eventually_ge_atTop (max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / Lc))) 1)))
  have hoL' : ∀ᶠ n in atTop, |oL n| ≤ 2 * δ := by
    have := hoL.abs; simp only [abs_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  have hoD' : ∀ᶠ n in atTop, 2 * Cb * R ^ 2 * |oD n| ≤ δ := by
    have := (hoD.abs.const_mul (2 * Cb * R ^ 2)); simp only [abs_zero, mul_zero] at this
    exact this.eventually (ge_mem_nhds hδ)
  obtain ⟨cU, CU, hcU, hSt⟩ := hS t ht0' ht4
  refine ⟨κ * cU / 4, κ * (CU + CB) / 4, by positivity, ?_⟩
  filter_upwards [hSt, Hn, Hev, hoL', hoD'] with n hSn hn hev hoLn hoDn Wh u hu
  obtain ⟨cp, hcp, g₁, g₂, Bw, B, c0, vβ, v, m, o, hG, hg₁, hg₂, hev₁, hev₂, hBw, hg₁b, hB, hosc, hGi, hmm, hom,
    henv, hmlo, hmup, houp, hband, hid⟩ := hSn u hu
  refine ⟨cp, hcp, ?_⟩
  have hGf : (fun ω => S n u cp ω) = fun ω => g₁ ω + g₂ ω := funext hG
  set ε' := ε'f t
  set τR := tauR (angFT (cplx χ)) aτ R
  have henv' : EnvSys (latK d (2 * Real.pi / Lc) (ρ n) (t / h n)) (fun ω => g₁ ω + g₂ ω - c0) m o Cs := by
    have := envSys_subset henv (latK_subset ha2π)
    simpa only [hG] using this
  have H := hn Wh g₁ g₂ Bw B c0 C0' m o hC0' hg₁ hg₂ hev₁ hev₂ hBw hg₁b hB hosc
    (by simpa only [hG] using hGi) hmm hom henv'
    (fun k hk => hmlo k (latK_subset ha2π hk).1 (latK_subset ha2π hk).2) (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hEl, hEd⟩ := hev c0 vβ v m o R τR ε' henv.m_nonneg henv.o_nonneg hmup houp
  -- algebra
  set Sg := ∫ ω in (closedAnnulus (ρ n) (t / h n) : Set E), S n u cp ω ^ 2
  have hSg : Sg = ∫ ω in (closedAnnulus (ρ n) (t / h n) : Set E), (g₁ ω + g₂ ω) ^ 2 := by
    simp only [Sg, hG]
  set Qx := (c0 ^ 2 + vβ ^ 2) * (t / h n) ^ d + ∑ b, v b ^ 2 * bSqP d (γ b) (t / h n)
  have hQ0 : 0 ≤ Qx := by
    have : 0 ≤ ∑ b, v b ^ 2 * bSqP d (γ b) (t / h n) := Finset.sum_nonneg fun b _ =>
      mul_nonneg (sq_nonneg _) (by
        unfold bSqP; exact setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _)
    have : 0 ≤ (t / h n) ^ d := by have := hh n; positivity
    positivity
  set El := ElatC d Cc (√d * (2 * Real.pi / Lc)) (ρ n) (t / h n) c0 m o
  set Ed := EdiagC d Cb R τR ((Cp' * Real.sqrt (A' * t ^ (2 * β)) + C₂ * (C₁ * t ^ β * (1 + Real.log (1 / t)))) / C0')
    (ρ n) (t / h n) m o
  have hEd' : Ed = EdiagC d Cb R τR ε' (ρ n) (t / h n) m o := rfl
  have hTr : κ * ((1 - 1 / 2) * (Sg - El) - (1 / 2 : ℝ)⁻¹ * Ed) ≤
      (l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => S n u cp p.1) *
        l2Mat (csMeas volume) (csBasis C.f0 (C.x n) (Wh.W n)⁻¹) (fun p => S n u cp p.1)).trace := by
    simp only [hG]; rw [hSg]; exact H
  -- bounds on the errors
  have hEl' : El ≤ 2 * δ * Qx := hEl.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hoLn) hQ0)
  have hEd2 : 2 * Ed ≤ 3 * δ * Qx := by
    rw [hEd']
    have hτ : 2 * Cb * τR ^ 2 * CS' ≤ δ := by
      refine le_trans ?_ hRτ
      have : 2 * Cb * CS' ≤ W := by simp only [W]; linarith
      nlinarith [sq_nonneg τR]
    have hε : 2 * Cb * ε' ^ 2 * CS' ≤ δ := by
      refine le_trans ?_ ht3
      have : 2 * Cb * CS' ≤ W := by simp only [W]; linarith
      nlinarith [sq_nonneg ε']
    have hD : 2 * Cb * R ^ 2 * oD n ≤ δ := le_trans (by
      have := le_abs_self (oD n); have : 0 ≤ 2 * Cb * R ^ 2 := by positivity
      nlinarith) hoDn
    have : 2 * (Cb * (R ^ 2 * oD n * Qx) + Cb * ((τR ^ 2 + ε' ^ 2) * CS' * Qx)) =
        (2 * Cb * R ^ 2 * oD n) * Qx + (2 * Cb * τR ^ 2 * CS') * Qx + (2 * Cb * ε' ^ 2 * CS') * Qx := by ring
    have h3 : (2 * Cb * R ^ 2 * oD n) * Qx + (2 * Cb * τR ^ 2 * CS') * Qx + (2 * Cb * ε' ^ 2 * CS') * Qx ≤
        δ * Qx + δ * Qx + δ * Qx := by gcongr
    linarith
  have hδQ : 16 * δ * Qx ≤ Sg + CB := by
    have : 16 * δ = cB := by simp only [δ]; ring
    rw [this]; exact hband
  have hSg0 : cU * nrm u ^ 2 - CU ≤ Sg := hid
  have hfin : κ * ((cU * nrm u ^ 2 - CU - CB) / 4) ≤
      κ * ((1 - 1 / 2) * (Sg - El) - (1 / 2 : ℝ)⁻¹ * Ed) := by
    refine mul_le_mul_of_nonneg_left ?_ hκ.le
    norm_num
    nlinarith
  have : κ * cU / 4 * nrm u ^ 2 - κ * (CU + CB) / 4 = κ * ((cU * nrm u ^ 2 - CU - CB) / 4) := by ring
  rw [this]
  exact hfin.trans hTr

end MLEJets.NlBeta
