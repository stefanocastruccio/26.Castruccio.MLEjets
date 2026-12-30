import MLEJets.Bridge.P2CRawPartCAux_51m
import MLEJets.Bridge.P2CRawChain_51m
import MLEJets.Bridge.P2CRawFR2_51m

/-!
# `thm:part2`(c) on the paper's raw parameter set

Paper: `sections/part2.tex` l.38–40 (`thm:part2`(c)); `supp/part2.tex` l.532–629 (`ass:nlbeta`, `prop:nlbeta`(c)):
"every maximiser of the likelihood over `Θ × H₁ × S` satisfies `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`", with `Θ` a compact
box containing `ϑ₀` in its interior (raw coordinates `(τ, β)`, ANY smoothness range `[β₋, β₊]`, `β₋ > d/2`) and `S` a
compact subset of `(0,∞)` with `σ²_{ε,0}` in its interior.

Before this round the maximisation set of the Lean theorem (`affFamilyK_nlbeta_c_box_up''_asym`) was a box in CENTRED
coordinates `|τᶜ − τᶜ₀| ≤ B₀, |β − β₀| ≤ B₁` (symmetric in `β`), i.e. the `n`-dependent slab
`|τ − τ₀ − 2(β − β₀)Lₙ| ≤ B₀` in raw coordinates, which neither contains nor is contained in a raw box.

**`affFamilyK_nlbeta_c_raw_51m`**: for the affine-link Matérn example (`affModelK`, nuisance at `η₀`), every exact
maximiser over `Uₙ = {u : (τ − τ₀, β − β₀, σ_ε²)(u) ∈ Θr}` is efficient, for ANY `Θr` inside a raw box
`[t₋,t₊] × [β₀ − b₋, β₀ + b₊] × [s₋,s₊]` (asymmetric, `s₋ > 0`) that is a neighbourhood of the truth `(0, 0, σ₀²)`;
the only constraint on the `β` range is `b₋ ≤ Wq.h` (the affine range of the link, any `β₀ − b₋ > d/2` by
`wpar_exists`); the upper end `β₀ + b₊` is free. The LPR degree `m` of `lem:nlsparse`(a) is chosen in the proof (the
design has fill distance `O(n^{-1/d})`, where `m` may be taken large, `supp/part2.tex` l.584–585).

Inputs: near region (the box chain, transferred, `affFamilyK_nlbeta_c_box_Far_U51m`), far region on the raw set
(`affK_blocksEv_raw` + `affK_hFR2_of_up_gen` + `affK_hUp_gen`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
  MLEJets.FarBlocks

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The far part of `{u : rawV(u) ∈ Θr}` is eventually nonempty** (`Θr` a neighbourhood of the truth). -/
theorem rawV_far_nonempty {Δ : ℕ → Fin (2 + 1) → ℝ} (hΔ : ∀ n b, 0 < Δ n b) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) {σ0sq : ℝ} {Θr : Set (Fin 3 → ℝ)} (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq]) :
    ∀ᶠ n in atTop, (affAfR η0 Δ σ0sq L Θr n).Nonempty := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hΘ0
  have ht : Tendsto (fun n => 2 / L n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hL).const_mul 2
  filter_upwards [ht.eventually (gt_mem_nhds hε), hL.eventually (eventually_gt_atTop 0)] with n hn hLn
  refine ⟨(![-4 / Δ n 0, 2 / (L n * Δ n 1), 0], η0), rfl, ?_, ?_⟩
  · refine hball ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    have h0 := (hΔ n 0).ne'
    have h1 := (hΔ n 1).ne'
    intro i
    fin_cases i
    · show dist (rawV Δ σ0sq L n ![-4 / Δ n 0, 2 / (L n * Δ n 1), 0] 0) 0 < ε
      rw [rawV_apply0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have : Δ n 0 * (-4 / Δ n 0) + 2 * L n * (Δ n 1 * (2 / (L n * Δ n 1))) = 0 := by
        field_simp; ring
      rw [this, dist_self]; exact hε
    · show dist (rawV Δ σ0sq L n ![-4 / Δ n 0, 2 / (L n * Δ n 1), 0] 1) 0 < ε
      rw [rawV_apply1]
      change dist (Δ n 1 * (2 / (L n * Δ n 1))) 0 < ε
      have : Δ n 1 * (2 / (L n * Δ n 1)) = 2 / L n := by field_simp
      rw [this, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; exact hn
    · show dist (rawV Δ σ0sq L n ![-4 / Δ n 0, 2 / (L n * Δ n 1), 0] 2) σ0sq < ε
      rw [rawV_apply2]
      simp
      exact hε
  · show 2 / L n ≤ |Δ n 1 * ![-4 / Δ n 0, 2 / (L n * Δ n 1), 0] 1|
    change 2 / L n ≤ |Δ n 1 * (2 / (L n * Δ n 1))|
    have h1 := (hΔ n 1).ne'
    have : Δ n 1 * (2 / (L n * Δ n 1)) = 2 / L n := by field_simp
    rw [this, abs_of_pos (by positivity)]

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c), maximum likelihood over the paper's raw parameter set** (affine-link Matérn example, nuisance
at `η₀`): every exact maximiser of the likelihood over `Uₙ = {u : rawV(u) ∈ Θr}` is efficient. `Θr` is any set of raw
values `(τ − τ₀, β − β₀, σ_ε²)` inside `[t₋,t₊] × [−b₋,b₊] × [s₋,s₊]` (`s₋ > 0`, `0 ≤ b₋ ≤ Wq.h`, `0 ≤ b₊`) that is a
neighbourhood of the truth. `s` (the envelope constant of the representation) only has to dominate the box. -/
theorem affFamilyK_nlbeta_c_raw_51m (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hblo : 0 ≤ blo) (hbhi : 0 ≤ bhi)
    (hbW : blo ≤ Wq.h) (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    (hsτ : 2 * (max |tlo| |thi| + 4) + 6 ≤ s)
    (hsσ : 2 * (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1)
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (fun n => {v : P2Vec (2 + 1) |
          rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ0 : 0 < β0 := by linarith
  have hdβ : (d : ℝ) < 2 * β0 := by linarith
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  have hΔpos : ∀ n b, 0 < Δ n b := P.natΔ_pos L K xd σ0sq
  have hΔ0 := affNat_natΔ_tendsto_zero a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  obtain ⟨-, hΔL⟩ := affFamily_slab a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
  have hLt : Tendsto L atTop atTop := affNat_L_tendsto hd L K hL hK hβ0
  -- the LPR degree `m` (free on designs with fill distance `O(n^{-1/d})`) and `κ₁`
  have hgap : 0 < 1 / (d : ℝ) - 1 / (2 * β0) := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt hd0 hdβ
  obtain ⟨m, hm'⟩ := exists_nat_gt (max ((d : ℝ) / (2 * β0) / (1 / d - 1 / (2 * β0))) (β0 + bhi))
  have hm : (d : ℝ) / (2 * β0) < (m + 1) * (1 / d - 1 / (2 * β0)) := by
    have h1 : (d : ℝ) / (2 * β0) / (1 / d - 1 / (2 * β0)) < m + 1 := by
      linarith [le_max_left ((d : ℝ) / (2 * β0) / (1 / d - 1 / (2 * β0))) (β0 + bhi)]
    rwa [div_lt_iff₀ hgap] at h1
  have hβmB : 2 * (β0 + bhi) < 2 * (m : ℝ) + 2 + d := by
    linarith [le_max_right ((d : ℝ) / (2 * β0) / (1 / d - 1 / (2 * β0))) (β0 + bhi)]
  have hβm : 2 * β0 < 2 * (m : ℝ) + 2 + d := by linarith
  set κ₁ : ℝ := 1 / β0
  have hκ₁ : 1 < 2 * β0 * κ₁ := by simp only [κ₁]; field_simp; norm_num
  have hκ₁0 : 0 ≤ κ₁ := by positivity
  -- taper and ball (as in `affFamilyK_nlbeta_c_box_up'_asym`)
  obtain ⟨c, hc⟩ := hDi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  have hrr : 0 < ε / 4 := by positivity
  have hDc : Metric.closedBall c (2 * (ε / 4)) ⊆ D := fun y hy =>
    interior_subset (hball (Metric.closedBall_subset_ball (by linarith) hy))
  obtain ⟨χ, hχ, hne, h1, hsupp, hχK⟩ := exists_taper_ball_cube c hrr
  have hLχ : (0 : ℝ) < 2 * (ε / 4) := by positivity
  set Lχ : ℝ := 2 * (ε / 4)
  have hsp : ∀ᶠ n in atTop, 0 < 2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ ∧
      2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ ≤ 4 * Real.pi / Lχ * L n := by
    filter_upwards [hLt.eventually (eventually_ge_atTop 1)] with n hn
    have hc0 : (0 : ℝ) < ((⌈L n⌉₊ : ℕ) : ℝ) := by
      have : 0 < ⌈L n⌉₊ := Nat.ceil_pos.mpr (by linarith)
      exact_mod_cast this
    have hc1 : ((⌈L n⌉₊ : ℕ) : ℝ) ≤ 2 * L n := by
      have := Nat.ceil_lt_add_one (show 0 ≤ L n by linarith)
      linarith
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hLχ]
    nlinarith [Real.pi_pos]
  -- the raw far centres
  set PS : ℕ → Set (Fin 3 → ℝ) := fun n => (fun θ : (Fin (2 + 1) → ℝ) × P2Vec r => affRaw Δ σ0sq n θ.1) ''
    affAfR η0 Δ σ0sq L Θr n with hPSdef
  have hPSσ : ∀ n, ∀ p ∈ PS n, 0 ≤ p 2 ∧ p 2 ≤ shi := by
    rintro n _ ⟨θ, hθ, rfl⟩
    have h := (hΘr _ hθ.2.1).2.2.2.2
    have e : rawV Δ σ0sq L n θ.1 2 = affRaw Δ σ0sq n θ.1 2 := by simp [rawV]
    rw [e] at h
    exact ⟨by linarith [h.1], h.2⟩
  have hPSβ : ∀ n, ∀ p ∈ PS n, -blo ≤ p 1 ∧ p 1 ≤ bhi := by
    rintro n _ ⟨θ, hθ, rfl⟩
    have h := (hΘr _ hθ.2.1).2.2
    have e : rawV Δ σ0sq L n θ.1 1 = affRaw Δ σ0sq n θ.1 1 := by simp [rawV]
    rw [e] at h
    exact ⟨h.1, h.2.1⟩
  have hshi : 0 ≤ shi := by
    obtain ⟨n0, hn0⟩ := (rawV_far_nonempty η0 hΔpos hLt hΘ0).exists
    obtain ⟨θ, hθ⟩ := hn0
    have := hΘr _ hθ.2.1
    linarith [this.2.2.2.2.1, this.2.2.2.2.2]
  have hBd : (d : ℝ) < 2 * (β0 - blo) := by (have := Wq.pos; have := Wq.lt; linarith)
  have hUp := affK_hUp_gen a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hL hK hCh hBd hPSβ hκ₁ hχ hne _ hLχ h1 hsupp c
    hχK m hβmB hm (GaussianLean.lexHalf d) (GaussianLean.e0 hd) (GaussianLean.halfSpaceLike_lex hd)
  have hFR2 := affK_hFR2_of_up_gen a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hK hCh hfill hshi hPSσ hκ₁ hχ hne _
    hLχ h1 hsupp c hrr hχK hDc m hβm hm (GaussianLean.lexHalf d) (GaussianLean.e0 hd)
    (GaussianLean.halfSpaceLike_lex hd) hUp
  have hblocks := affK_blocksEv_raw a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL A0 hK w Cn Θr hblo hbhi hbW hslo
    hΘr (rawV_far_nonempty η0 hΔpos hLt hΘ0) hκ₁0 (fun n => 2 * Real.pi * ((⌈L n⌉₊ : ℕ) : ℝ) / Lχ)
    (by positivity) hsp (GaussianLean.lexHalf d) (GaussianLean.e0 hd) (GaussianLean.halfSpaceLike_lex hd) hFR2
  have hfar : P2HypCorFarNoise2 Ds 1 L
      (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) {η0} := fun _ _ =>
    hblocks.farBound (affAtomsK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) hLt hd hdβ (affK_hN hβ0 L K hL hK)
  -- the near box
  set B : Fin (2 + 1) → ℝ := ![max |tlo| |thi| + 4, max blo bhi + 1,
      σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1] with hBdef
  have hB : ∀ b, 0 < B b := by
    intro b
    fin_cases b
    · show 0 < max |tlo| |thi| + 4
      have := (abs_nonneg tlo).trans (le_max_left _ |thi|); linarith
    · show 0 < max blo bhi + 1
      have := hblo.trans (le_max_left _ bhi); linarith
    · show 0 < σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1
      have : 0 ≤ σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) := by positivity
      linarith
  have hUb := rawV_ball hσ hΔ0 hΔL hΘ0
  have hUn : ∀ n, P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
      (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n ⊆
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 (P2box Δ B) n := by
    intro n u hu
    exact ⟨rawV_near_box hσ hslo hΘr n u.ofLp hu.1 hu.2, hu.2⟩
  exact affFamilyK_nlbeta_c_box_Far_U51m a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD ⟨c, hc⟩ hxD hx A0 hK
    hfill hcK' hKn w Cn hw hCn Ds hCm hmenv hB hsτ hsσ hCh hUb hUn hfar hb hdes

/-- A `P2Design` whose design atoms are all `True` (the atoms are only names of hypotheses; the concrete design
conditions are the explicit hypotheses of the theorems). -/
def trivDesign {q r' : ℕ} (M : P2Model q r') (menv : ℕ → Fin q → ℝ) : P2Design M where
  AssStd := True
  menv := menv
  nondeg := True
  fill := True
  locreg := True
  locregBeta := True
  nlglobal := True
  nlbeta := True
  AssCeps := True
  Jeps := fun _ => 0

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c), ML over the paper's raw parameter set, without Lean artifacts**: as
`affFamilyK_nlbeta_c_raw_51m`, with no design atoms (`Ds`, `hb`, `hdes`, `hmenv`) and with the envelope constant `s`
of the representation (a Lean device, not in the paper) only required to be large: there is `s₀` such that the
conclusion holds for the model with every `s ≥ s₀`. -/
theorem affFamilyK_nlbeta_c_raw_paper_51m (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hblo : 0 ≤ blo) (hbhi : 0 ≤ bhi)
    (hbW : blo ≤ Wq.h) (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq]) :
    ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (fun n => {v : P2Vec (2 + 1) |
          rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  refine ⟨max 0 (max (2 * (max |tlo| |thi| + 4) + 6)
    (2 * (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq)), le_max_left _ _,
    fun s hs => ?_⟩
  have hs0 : 0 ≤ s := (le_max_left _ _).trans hs
  have hsτ : 2 * (max |tlo| |thi| + 4) + 6 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hsσ : 2 * (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1 := by
    have : 2 * (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s :=
      (le_max_of_le_right (le_max_right _ _)).trans hs
    linarith
  exact affFamilyK_nlbeta_c_raw_51m a ha hdm hmβ Wq τ0 η0 s hs0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
    hcK' hKn w Cn hw hCn (trivDesign _ (fun n _ => noiseFreq β0 (K n) ^ d)) one_pos
    (Eventually.of_forall fun n j => le_of_eq (one_mul _).symm) hCh Θr hblo hbhi hbW hslo hΘr hΘ0 hsτ hsσ trivial
    (Or.inl trivial)

end MLEJets.NlBetaW
