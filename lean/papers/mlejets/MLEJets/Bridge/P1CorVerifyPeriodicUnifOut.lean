import MLEJets.Bridge.P1CorVerifyPeriodicUnifTrG
import MLEJets.Bridge.P1CorVerifyPeriodicHloDiag

/-!
# `cor:verify`(b), periodic designs: the lower bound outside a ball, uniformly in `ϑ` (`h → 0`)

Paper: `supp/part1.tex` l.494-497 (the taper chain of `thm:gdperiodic` applied to `r_ϑf₀`, uniformly in `ϑ`), with the
order of limits of `hlo_diag_fam` but an *additive* error: for every `η > 0` there are `c' > 0`, `C'` with, eventually
and for all `ϑ ∈ Θ ∖ {ϑ₀}`,
`c'(½∫_{C_h}tr𝓑_ϑ² − ηΣ_a(ϑ−ϑ₀)_a²∫_{C_h}m_a² − C') ≤ tr(Σ₀⁻¹Σ[r_ϑf₀]Σ₀⁻¹Σ[r_ϑf₀])`.

* **`out_core`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Periodic

lemma out_h1 {A κ e K : ℝ} (hA : A ≠ 0) : κ / (e * (A⁻¹ ^ 2 * K)) = A ^ 2 * κ / (e * K) := by
  field_simp

lemma out_h2 {A c s e K : ℝ} (hA : A ≠ 0) : A⁻¹ ^ 2 * c * s / (e * (A⁻¹ ^ 2 * K)) = c * s / (e * K) := by
  field_simp

lemma out_h3 {η p G W ν e K : ℝ} (hν : ν ≠ 0) (he : e ≠ 0) (hK : K ≠ 0) :
    4 * η ^ 2 * (p * (G * W / ν)) = 4 * η ^ 2 * p * G / (ν * e ^ 2 * K ^ 2) * W * (e * K) ^ 2 := by
  field_simp

lemma out_h4 {x c : ℝ} (hc : c ≠ 0) : x ≤ c * (x / c) := le_of_eq (by field_simp)

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Taper GaussianLean.Poisson
  MLEJets.Periodic MLEJets.Periodic.PerPattern Pointwise
open GaussianLean.Skeleton GaussianLean.Skeleton.LK GaussianLean.R1 MLEJets.Part1Lower

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 3200000 in
/-- **The lower bound outside a ball, uniformly in `ϑ`, as `h → 0`** (full periodic design). -/
theorem out_core (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hD0 : 0 < (volume (closure Dd)).toReal)
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (wP (P.γ a) ω * wP 1 ω))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (Kn : ℕ → ℕ) (r : ∀ n, Fin (Kn n) → Fin p) (lam : ∀ n, Fin (Kn n) → Fin d → ℤ)
    (hinj0 : ∀ n, Function.Injective fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E))
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l) :
    ∀ η > 0, ∃ c' C' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ, θ ≠ P.θ0 →
      c' * ((∫ ω in Pat.cell (h n), Pat.trI (h n) P.f0R (fun v => P.rThR θ v * P.f0R v)
              (fun v => P.rThR θ v * P.f0R v) ω) / 2 -
          η * (∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) - C') ≤
        ((specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E))
            fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
          specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E))
            (fun ω => P.rThR θ (WithLp.ofLp ω) * P.f0R (WithLp.ofLp ω)) *
          (specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E))
            fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
          specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)) : E))
            (fun ω => P.rThR θ (WithLp.ofLp ω) * P.f0R (WithLp.ofLp ω))).trace := by
  intro η hη
  set vD := (volume (closure Dd)).toReal with hvD
  -- the taper
  obtain ⟨χ, hχ, hts, hbd, hIχ⟩ :=
    GaussianLean.TaperChristoffel.exists_taper_interior hDb hfr (ε := vD / 2) (by positivity)
  set Iχ := ∫ x, χ x ^ 2 with hIχdef
  have hIχpos : 0 < Iχ := by linarith
  have hne : ∃ x, χ x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Iχ = 0 := by simp [hIχdef, hcon]
    linarith
  obtain ⟨a, L, hL, hcube⟩ := GaussianLean.TaperChristoffel.exists_cube_of_isBounded
    (S := tsupport χ) (IsCompact.isBounded hχ.compact)
  have hsupp : Function.support χ ⊆ cube a L := (subset_tsupport χ).trans hcube
  have hB : ∀ x, |χ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hbd x).1], (hbd x).2⟩
  set r0 : ℝ := d + 1 with hr0
  set Nn : ℝ := 2 * d + P.s + 3 with hNn
  have hs := P.s_gt
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hr : (d : ℝ) < r0 := by rw [hr0]; linarith
  have hrN : r0 ≤ Nn := by rw [hr0, hNn]; linarith
  have hN : (d : ℝ) < Nn := by linarith
  have hNr : (d : ℝ) + P.s < Nn - r0 := by rw [hr0, hNn]; linarith
  have hNr' : r0 < Nn := by linarith
  have hχc : Continuous χ := hχ.smooth.continuous
  have hcχ : Continuous (cplx χ) := Complex.continuous_ofReal.comp hχc
  have hg : Decay (cplx χ) Nn := decay_of_compact hcχ hχ.cplx.compact Nn
  obtain ⟨Cχ, hCχ, hF⟩ := hχ.cplx.rapidDecay Nn
  have hFc := hχ.cplx.continuous_angFT
  obtain ⟨C, hC0, Csh, hCsh0, κ, hκ, HY⟩ := P.taperCols_info_ge_cells_rTh_Y0 Pat hD hΘU hθ0 Lω hLd hLdiff hslow
    hχ hne a hL hsupp hB hr hrN hcχ hN hg hCχ hF hFc hχ.cplx.rapidDecay 1 zero_le_one
  -- the coefficient bounds (independent of `τ` and of the taper constant `η_t ∈ (0, 1]`)
  set ν : ℝ := (2 * π / L) ^ d with hν
  have hν0 : 0 < ν := by positivity
  set Kp : ℝ := (2 * π) ^ d * Iχ with hKp
  have hKp0 : 0 < Kp := mul_pos (by positivity) hIχpos
  set a0 : ℝ := L ^ d * 1 ^ 2 / Iχ with ha0
  have ha00 : 0 < a0 := div_pos (by positivity) hIχpos
  set cl : ℝ := 1 / 4 * (1 / (8 * (a0 + 1))) with hcl
  have hcl0 : 0 < cl := by positivity
  set cu : ℝ := 1 / 4 * (2 / a0) with hcu
  have hcu0 : 0 < cu := by positivity
  set c' : ℝ := cl / (4 * ν) with hc'
  have hc'0 : 0 < c' := by positivity
  set G4 : ℝ := q * (2 ^ P.Γs) ^ 2 with hG4
  have hG40 : 0 ≤ G4 := by positivity
  -- the small parameters
  set τ : ℝ := min (1 / 2) (c' * η * ν / (2 * (cu * (Csh + p * G4) + 1))) with hτ
  have hτ0 : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ1 : τ ≤ 1 / 2 := min_le_left _ _
  have hτs : cu * τ * (Csh + p * G4) / ν ≤ c' * η / 2 := by
    have h1 : τ ≤ c' * η * ν / (2 * (cu * (Csh + p * G4) + 1)) := min_le_right _ _
    have hpos : 0 < 2 * (cu * (Csh + p * G4) + 1) := by positivity
    rw [le_div_iff₀ hpos] at h1
    rw [div_le_iff₀ hν0]
    have : 0 ≤ cu * (Csh + p * G4) := by positivity
    nlinarith
  obtain ⟨εr, hεr⟩ : ∃ x : ℝ, x = 1 / 2 := ⟨_, rfl⟩
  set ηt : ℝ := min 1 (c' * η * ν * εr ^ 2 * Kp ^ 2 / (16 * (cu * p * G4 + 1))) with hηt
  have hηt0 : 0 < ηt := lt_min one_pos (by positivity)
  have hηt1 : ηt ≤ 1 := min_le_left _ _
  set e2 : ℝ := 4 * ηt ^ 2 * p * G4 / (ν * εr ^ 2 * Kp ^ 2) with he2def
  have he2 : 2 * cu * e2 ≤ c' * η / 2 := by
    have h1 : ηt ≤ c' * η * ν * εr ^ 2 * Kp ^ 2 / (16 * (cu * p * G4 + 1)) := min_le_right _ _
    have hpos : 0 < 16 * (cu * p * G4 + 1) := by positivity
    rw [le_div_iff₀ hpos] at h1
    have hsq : ηt ^ 2 ≤ ηt := by nlinarith
    have hD2 : 0 < ν * εr ^ 2 * Kp ^ 2 := by positivity
    rw [he2def, show 2 * cu * (4 * ηt ^ 2 * p * G4 / (ν * εr ^ 2 * Kp ^ 2)) =
      8 * cu * p * G4 * ηt ^ 2 / (ν * εr ^ 2 * Kp ^ 2) by ring, div_le_iff₀ hD2]
    have h0 : 0 ≤ cu * p * G4 := by positivity
    calc 8 * cu * p * G4 * ηt ^ 2 ≤ 8 * (cu * p * G4 + 1) * ηt := by nlinarith
      _ = (ηt * (16 * (cu * p * G4 + 1))) / 2 := by ring
      _ ≤ (c' * η * ν * εr ^ 2 * Kp ^ 2) / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
      _ = c' * η / 2 * (ν * εr ^ 2 * Kp ^ 2) := by ring
  obtain ⟨ρ₀, Hn⟩ := HY ηt hηt0 τ hτ0 τ hτ0
  set ρc := 2 * π / L * √d / 2 with hρc
  set Bmax : ℝ := p * (q * P.CeR ^ 2 * (q * P.RU ^ 2)) * (volume (Metric.ball (0 : E) (ρ₀ + ρc))).toReal with hBmax
  set C' : ℝ := (cu * Bmax / ν + 2 * cu) / c' with hC'
  refine ⟨c', C', hc'0, ?_⟩
  set cs := 1 - τ / 2 with hcs
  set F := √(frob Pat.Bᵀ) with hFdef
  have hF0 : 0 < F := Real.sqrt_pos.2 (frob_pos Pat.Bᵀ)
  have h1cs : 1 - cs = τ / 2 := by rw [hcs]; ring
  have hcsc : cs - (1 - τ) = τ / 2 := by rw [hcs]; ring
  set κ'' := (1 - cs) * π / F with hκ''
  have hκ''0 : 0 < κ'' := by rw [hκ'', h1cs]; positivity
  have hcs0 : 0 < cs := by have k : τ ≤ 1 / 2 := hτ1; show 0 < 1 - τ / 2; linarith
  have hcs1 : cs < 1 := by have k : 0 < τ := hτ0; show 1 - τ / 2 < 1; linarith
  -- the block sets
  have hfin : ∀ n, {m : Fin d → ℤ | WithLp.ofLp (lat L m) ∈ cs • Pat.cell (h n) ∧ ρ₀ ≤ ‖lat L m‖}.Finite :=
    fun n => (Pat.finite_blocks (hh n) hL (Pat.cell (h n)) subset_rfl).subset fun m hm => by
      obtain ⟨k', hk', hk⟩ := hm.1
      show WithLp.ofLp (lat L m) ∈ Pat.cell (h n)
      rw [← hk]; exact Pat.smul_mem_cell (hh n) hcs0.le hcs1.le hk'
  set Kf : ℕ → Finset (Fin d → ℤ) := fun n => (hfin n).toFinset with hKfdef
  have hKf : ∀ n m, m ∈ Kf n ↔ WithLp.ofLp (lat L m) ∈ cs • Pat.cell (h n) ∧ ρ₀ ≤ ‖lat L m‖ := fun n m => by
    simp only [hKfdef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  obtain ⟨CK, hCK⟩ := Pat.card_blocks_mul_pow_le hL
  have hh1ev : ∀ᶠ n in atTop, h n ≤ 1 := (hh0.eventually (gt_mem_nhds one_pos)).mono fun n hn => hn.le
  have hKcard : ∀ᶠ n in atTop, ((Kf n).card : ℝ) * h n ^ d ≤ CK := hh1ev.mono fun n hn =>
    hCK (h n) (hh n) hn (Kf n) fun m hm => by
      obtain ⟨k', hk', hk⟩ := ((hKf n m).1 hm).1
      rw [← hk]; exact Pat.smul_mem_cell (hh n) hcs0.le hcs1.le hk'
  have hone : ∀ᶠ n in atTop, (((fun _ : ℕ => 1) n : ℕ) : ℝ) * h n ^ d ≤ 1 := hh1ev.mono fun n hn => by
    simp only [Nat.cast_one, one_mul]; exact pow_le_one₀ (hh n).le hn
  set If := ∫ ω, |P.f0R ω| with hIf
  set IGm := P.CeR * (q * P.RU * P.C0) * ∫ ξ : Fin d → ℝ, (1 + ‖ξ‖) ^ (-P.s) with hIGm
  have hIGm0 : 0 ≤ IGm := by
    have := P.integral_abs_rThR_f0_le (θ := P.θ0) P.θ0_mem
    exact (integral_nonneg fun _ => abs_nonneg _).trans this
  have hT1 := P.tendsto_floor_ratio_ev hh hh0 hNr hKcard hκ If
  have hT2 := P.tendsto_floor_ratio_ev hh hh0 hNr hone hκ If
  have hT3 := P.tendsto_floor_ratio_ev hh hh0 hNr hKcard hκ 1
  have hT4 := P.tendsto_floor_ratio_ev hh hh0 hNr hone hκ 1
  have hc2 : Tendsto (fun n => h n ^ (Nn - r0) * (If / (κ * h n ^ P.s))) atTop (𝓝 0) :=
    hT2.congr fun n => by simp only [Nat.cast_one, one_mul]
  have hpos : 0 < (L ^ d * 1 ^ 2 / Iχ + ηt) * (1 + ηt) * ((2 * Real.pi) ^ d * Iχ) :=
    mul_pos (mul_pos (by linarith) (by linarith)) hKp0
  have hpos1 : 0 < (1 + ηt) * ((2 * Real.pi) ^ d * Iχ) := mul_pos (by linarith) hKp0
  have hlim := Pat.tendsto_const_integral_diag_var hh hh0 (Cχ := Cχ) hκ''0 hNr' (Kc := fun n => (Kf n).card)
    (If := fun _ => If) (c := fun n => κ * h n ^ P.s) hT1 hc2 L 1 Iχ ηt hpos hpos1
  set ψη := ((2 * Real.pi) ^ d * Iχ) /
      ((L ^ d * 1 ^ 2 / Iχ + ηt) * (1 + ηt) * ((2 * Real.pi) ^ d * Iχ)) *
    (((2 * Real.pi) ^ d * Iχ) / ((1 + ηt) * ((2 * Real.pi) ^ d * Iχ))) with hψη
  have hψe : ψη = 1 / ((a0 + ηt) * (1 + ηt) ^ 2) := by
    rw [hψη, ha0]
    have h1 : (L ^ d * 1 ^ 2 / Iχ + ηt) ≠ 0 := by positivity
    have h2 : (1 + ηt) ≠ 0 := by positivity
    have h3 : (2 * Real.pi) ^ d * Iχ ≠ 0 := hKp0.ne'
    field_simp
  have hψpos : 0 < ψη := by rw [hψe]; positivity
  have hψlo : 2 * (4 * cl) ≤ ψη := by
    rw [hψe, hcl]
    have hD1 : (a0 + ηt) * (1 + ηt) ^ 2 ≤ (a0 + 1) * 4 := by
      have k1 : a0 + ηt ≤ a0 + 1 := by linarith
      have k2 : (1 + ηt) ^ 2 ≤ 4 := by nlinarith
      exact mul_le_mul k1 k2 (by positivity) (by positivity)
    have : 1 / ((a0 + 1) * 4) ≤ 1 / ((a0 + ηt) * (1 + ηt) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hD1
    have e : 2 * (4 * (1 / 4 * (1 / (8 * (a0 + 1))))) = 1 / ((a0 + 1) * 4) := by field_simp; ring
    linarith
  have hψhi : ψη ≤ 4 * cu / 2 := by
    rw [hψe, hcu]
    have hD1 : a0 ≤ (a0 + ηt) * (1 + ηt) ^ 2 := by
      have k1 : a0 ≤ a0 + ηt := by linarith
      have k2 : 1 ≤ (1 + ηt) ^ 2 := by nlinarith
      nlinarith
    have : 1 / ((a0 + ηt) * (1 + ηt) ^ 2) ≤ 1 / a0 := one_div_le_one_div_of_le ha00 hD1
    have e : 4 * (1 / 4 * (2 / a0)) / 2 = 1 / a0 := by field_simp
    linarith
  have hratio := hlim.eventually (Ioo_mem_nhds (half_lt_self hψpos) (show ψη < 2 * ψη by linarith))
  -- the alias term
  have hX' : Tendsto (fun n => h n ^ (Nn - r0) * (p * IGm / (κ * h n ^ P.s) * (1 + p * (Kf n).card))) atTop
      (𝓝 0) := by
    have := (hT4.const_mul (p * IGm)).add (hT3.const_mul (p * IGm * p))
    rw [mul_zero, mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    simp only [Nat.cast_one, one_mul]
    ring
  have hQlim := Pat.tendsto_A_sq_qKapS_mul hh hh0 (Cχ := Cχ) hκ''0 hNr' hX'
  have hQev := hQlim.eventually (gt_mem_nhds (show (0 : ℝ) < εr * Kp by positivity))
  -- `t → ∞` and the geometry
  have htev := ev_le_const_div hh hh0 hκ''0 (C / ηt)
  have hr1ev := ev_le_const_div hh hh0 (k := (cs - (1 - τ)) * (2 * π) / F) (by rw [hcsc]; positivity) (2 * ρc)
  have hr2ev := ev_le_const_div hh hh0 hκ''0 ρc
  filter_upwards [hh1ev, hr1ev, hr2ev, htev, hQev, hratio] with n hn1 hr1n hr2n htn hQn hrn
  intro θ hθ hne0
  have hhn := hh n
  have hθU := hΘU hθ
  -- the design
  have hcov : ∀ r₀ l, cplx χ (WithLp.toLp 2 (Pat.tpt (h n) r₀ l)) ≠ 0 → ∃ j, r n j = r₀ ∧ lam n j = l := by
    intro r₀ l hne0
    refine hfull n r₀ l (hts (subset_tsupport χ ?_))
    intro h0
    exact hne0 (by simp only [cplx, h0, Complex.ofReal_zero])
  have hinj : ∀ i j, r n i = r n j → lam n i = lam n j → i = j := by
    intro i j h1 h2; apply hinj0 n; simp only [h1, h2]
  have hPD := specCov_posDef (hinj0 n) P.f0R_ofLp_integrable (fun ω => P.f0R_pos _)
  -- the geometry
  have hr1 : 2 * ρc ≤ (cs - (1 - τ)) * (2 * π / h n / F) := by
    have e : (cs - (1 - τ)) * (2 * π / h n / F) = (cs - (1 - τ)) * (2 * π) / F / h n := by ring
    rw [e]; exact hr1n
  set t := κ'' / h n with ht
  have ht_eq : (1 - cs) * π / (h n * F) = t := by rw [ht, hκ'']; field_simp
  have hr2 : ρc ≤ (1 - cs) * (π / (h n * F)) := by
    have e : (1 - cs) * (π / (h n * F)) = t := by rw [← ht_eq]; ring
    rw [e]; exact hr2n
  have hKin : ∀ m ∈ Kf n, WithLp.ofLp (lat L m) ∈ cs • Pat.cell (h n) := fun m hm => ((hKf n m).1 hm).1
  have hKρ : ∀ m ∈ Kf n, ρ₀ ≤ ‖lat L m‖ := fun m hm => ((hKf n m).1 hm).2
  have hKall : ∀ m, WithLp.ofLp (lat L m) ∈ cs • Pat.cell (h n) → ρ₀ ≤ ‖lat L m‖ → m ∈ Kf n :=
    fun m h1 h2 => (hKf n m).2 ⟨h1, h2⟩
  have hc'half : 1 / 2 ≤ 1 - τ := by linarith
  have hc'cs : 1 - τ ≤ cs := by show 1 - τ ≤ 1 - τ / 2; linarith
  have Hb := Hn θ hθ hne0 hhn hn1 hc'half hc'cs hcs1 hr1 hr2 (r n) (lam n) hcov hinj hPD (Kf n) hKin hKρ hKall
    (Fintype.equivFin (↥(Kf n) × Fin p)).symm (show (0 : ℝ) < εr by norm_num [hεr])
    (show εr ≤ 1 by norm_num [hεr]) hτ0
  rw [YlowG_tau hτ0 hν0] at Hb
  have hPl := integral_norm_sq_angFT_cplx hχ
  rw [← hIχdef, ← hKp] at hPl
  set A := h n ^ d * |Pat.B.det| with hA
  have hA0 : 0 < A := mul_pos (pow_pos hhn d) (abs_pos.2 Pat.B_det)
  rw [ht_eq, hPl, ← hIχdef, mul_div_assoc] at Hb
  set ratio := (A⁻¹ ^ 2 * Kp) ^ 2 /
      (Pat.sharpGS (h n) r0 Nn Cχ L 1 Iχ ηt If (Kf n).card (κ * h n ^ P.s) t *
        Pat.sharpG1 (h n) r0 Nn Cχ Iχ ηt If (κ * h n ^ P.s) t) with hratio_def
  have hrn' : ψη / 2 < ratio ∧ ratio < 2 * ψη := hrn
  have he4 : (1 - εr) ^ 2 = 1 / 4 := by rw [hεr]; norm_num
  have hcellm := Pat.cell_measurable (h n)
  have hWa : ∀ a, 0 ≤ ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 := fun a =>
    setIntegral_nonneg hcellm fun _ _ => sq_nonneg _
  have hqK : 0 ≤ Pat.qKapS (h n) r0 Nn Cχ t := Pat.qKapS_nonneg hhn hCχ (div_pos hκ''0 hhn).le
  have hκh : 0 < κ * h n ^ P.s := mul_pos hκ (Real.rpow_pos_of_pos hhn _)
  have hIG := P.integral_abs_rThR_f0_le hθU
  have hIG0 : 0 ≤ ∫ ω, |P.rThR θ ω * P.f0R ω| := integral_nonneg fun _ => abs_nonneg _
  have ha' : 0 < εr * (A⁻¹ ^ 2 * Kp) := by rw [hεr]; positivity
  have hCt : C * (1 + t) ^ (-(1 : ℝ)) ≤ ηt := by
    rw [Real.rpow_neg_one]
    have ht0 : 0 < t := div_pos hκ''0 hhn
    have h1 : C ≤ ηt * t := by rw [div_le_iff₀ hηt0] at htn; linarith
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    nlinarith
  have hCt0 : 0 ≤ C * (1 + t) ^ (-(1 : ℝ)) :=
    mul_nonneg hC0 (Real.rpow_nonneg (by have := div_pos hκ''0 hhn; linarith) _)
  refine out_assembly (cl := cl) (cu := cu) (c' := c') (C' := C') (G := G4) (e2 := e2) (Bmax := Bmax) Hb
    ?_ ?_ hcl0.le ?_ ?_ ?_ ?_ ?_ ?_ hτ0 (by linarith) hν0 (Nat.cast_nonneg _) hCsh0 ?_ ?_ rfl hτs he2 ?_
  · rw [he4]; linarith [hrn'.1]
  · rw [he4]; linarith [hrn'.2]
  · exact setIntegral_nonneg hcellm fun ω _ => Pat.trace_G_sq_nonneg
      (Pat.G_posDef hD hhn.ne' (Pat.summable_als hhn P.s_gt P.f0R_le ω) fun _ => P.f0R_pos _)
  · exact Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (hWa a)
  · exact P.W2_le_W _ _ hWa
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun a _ =>
      mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hWa a)))
  · have hS : ∑ a, (θ - P.θ0) a ^ 2 ≤ q * P.RU ^ 2 := by
      have hb := P.U_bd θ hθU
      calc ∑ a, (θ - P.θ0) a ^ 2 ≤ ∑ _a : Fin q, P.RU ^ 2 := Finset.sum_le_sum fun a _ => by
            have k := norm_le_pi_norm (θ - P.θ0) a
            rw [Real.norm_eq_abs] at k
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (k.trans hb) 2
        _ = q * P.RU ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hv : 0 ≤ (volume (Metric.ball (0 : E) (ρ₀ + ρc))).toReal := ENNReal.toReal_nonneg
    rw [hBmax]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hS (by positivity)) (Nat.cast_nonneg _)) hv
  · positivity
  · -- the alias term
    set κ1 := p / (κ * h n ^ P.s) * Pat.qKapS (h n) r0 Nn Cχ t * (∫ ω, |P.rThR θ ω * P.f0R ω|) *
      √(p * (Kf n).card) with hκ1
    have hpk : (0 : ℝ) ≤ p * (Kf n).card := by positivity
    have hκ10 : 0 ≤ κ1 := by positivity
    have hQ : A ^ 2 * κ1 ≤ εr * Kp := by
      have h3 : κ1 ≤ Pat.qKapS (h n) r0 Nn Cχ t * (p * IGm / (κ * h n ^ P.s) * (1 + p * (Kf n).card)) := by
        rw [hκ1]
        have k1 : √(p * (Kf n).card) ≤ 1 + p * (Kf n).card := sqrt_le_one_add hpk
        have k2 : (0 : ℝ) ≤ p / (κ * h n ^ P.s) := by positivity
        calc p / (κ * h n ^ P.s) * Pat.qKapS (h n) r0 Nn Cχ t * (∫ ω, |P.rThR θ ω * P.f0R ω|) *
              √(p * (Kf n).card) ≤ p / (κ * h n ^ P.s) * Pat.qKapS (h n) r0 Nn Cχ t * IGm *
                (1 + p * (Kf n).card) := by
              gcongr
          _ = _ := by ring
      have hQn' : A ^ 2 * Pat.qKapS (h n) r0 Nn Cχ t * (p * IGm / (κ * h n ^ P.s) * (1 + p * (Kf n).card)) <
          εr * Kp := hQn
      have := mul_le_mul_of_nonneg_left h3 (sq_nonneg A)
      linarith
    rw [out_h1 hA0.ne']
    have h0 : 0 ≤ A ^ 2 * κ1 / (εr * Kp) := by positivity
    have h1 : A ^ 2 * κ1 / (εr * Kp) ≤ 1 := by
      rw [div_le_one (by rw [hεr]; positivity)]; exact hQ
    exact pow_le_one₀ h0 h1
  · -- the taper term
    have hW2' : (q : ℝ) * ∑ a, (θ - P.θ0) a ^ 2 * ((2 ^ P.γ a) ^ 2 *
        ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) ≤ G4 *
        ∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 :=
      P.W2_le_W _ _ hWa
    set W2 := (q : ℝ) * ∑ a, (θ - P.θ0) a ^ 2 * ((2 ^ P.γ a) ^ 2 *
        ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2) with hW2d
    set W := ∑ a, (θ - P.θ0) a ^ 2 * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 with hWd
    have hW20 : 0 ≤ W2 := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun a _ =>
      mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hWa a)))
    set Cη := C * (1 + t) ^ (-(1 : ℝ)) + ηt with hCη
    have hCη0 : 0 ≤ Cη := by linarith
    have hCη2 : Cη ^ 2 ≤ 4 * ηt ^ 2 := by
      have k : Cη ≤ 2 * ηt := by rw [hCη]; linarith
      calc Cη ^ 2 ≤ (2 * ηt) ^ 2 := pow_le_pow_left₀ hCη0 k 2
        _ = 4 * ηt ^ 2 := by ring
    have hpW : 0 ≤ (p : ℝ) * (W2 / ν) := by positivity
    rw [out_h2 hA0.ne', div_pow, mul_pow, Real.sq_sqrt hpW, he2def]
    have hD2 : 0 < (εr * Kp) ^ 2 := by rw [hεr]; positivity
    rw [div_le_iff₀ hD2]
    have k1 : Cη ^ 2 * (p * (W2 / ν)) ≤ 4 * ηt ^ 2 * (p * (G4 * W / ν)) := by
      have k2 : p * (W2 / ν) ≤ p * (G4 * W / ν) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hW2' hν0.le) (Nat.cast_nonneg _)
      exact mul_le_mul hCη2 k2 hpW (by positivity)
    have k3 : 4 * ηt ^ 2 * (p * (G4 * W / ν)) = 4 * ηt ^ 2 * p * G4 / (ν * εr ^ 2 * Kp ^ 2) * W * (εr * Kp) ^ 2 :=
      out_h3 hν0.ne' (by rw [hεr]; norm_num) hKp0.ne'
    rw [← k3]; exact k1
  · rw [hC']; exact out_h4 hc'0.ne'

end MLEJets.Bridge.P1ScoreFamily
