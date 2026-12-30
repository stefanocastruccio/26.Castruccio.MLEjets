import MLEJets.Bridge.CounterPos_56f
import MLEJets.Bridge.PropNl_53x
import MLEJets.Bridge.ThmPart2Lin_55i

/-!
# `prop:densitycounter` (weak convergence of the design is not enough), complete statement

Paper: `supp/part2.tex`, Proposition `prop:densitycounter`. `D = (0,1)^d`, `ass:nlnondeg` at the truth, `τ` the coordinate `J`
of order `γ_J = 0`, `f ≍ (1+|ω|)^{-s}`, `s = 2β`. The design is `IsCounterDesign_56f` (`CounterDesign_56f.lean`).

* **`prop_densitycounter_paper_56f`**: all clauses, for the design with stacked observations and for a version with
  distinct locations. `C_*` is chosen from `d, σ_ε², s` and the constants of `ass:nlnondeg`, before the family, `θ` and
  the design.
* **`prop_densitycounter_part2b_56f`**: `thm:part2`(b) on the design (`θ > 0`), both versions.
* `prop_densitycounter_witness_56f`: the hypotheses are satisfiable (the Matérn family, `d ≤ 3`).
* `prop_densitycounter_bundle_56f`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option linter.unusedVariables false
set_option autoImplicit false

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean

namespace MLEJets.DensCounterR56f

open MLEJets.Bridge MLEJets.Part1Lower GaussianLean.Skeleton

/-- The constant `C_*`: a function of `d`, `σ_ε²`, `s = 2β` and the constants `c₀, C₀` (bounds of `f`), `C_s` (bound of the
score) and `c_b` (lower bound of `∫s_τ²`) of `ass:nlnondeg`. -/
def Cstar_56f (d : ℕ) (σ2 s c0 C0 Cs cb : ℝ) : ℝ :=
  max ((Cs ^ 2 + 1) * blockK_56f d (s / 2) C0 σ2 / (2 * whittleLow_56f d σ2 s c0 cb)) 1

lemma Cstar_pos_56f (d : ℕ) (σ2 s c0 C0 Cs cb : ℝ) : 0 < Cstar_56f d σ2 s c0 C0 Cs cb :=
  lt_of_lt_of_le one_pos (le_max_right _ _)

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The conclusions of `prop:densitycounter`** for the locations `x` (`n` observations at stage `n`), `D = (0,1)^d`,
`ρ ≡ 1`, `D₁ = (0,θ)×(0,1)^{d-1}`; `I_n` the information about the jet, `Ĩ^ρ_n` the noisy Whittle information `eq:Jrho`. -/
structure CounterConcl_56f (P : P1ScoreLocal' q (P2Vec r) d) (σ0sq : ℝ) (J : Fin q) (i0 : Fin d) (θ Cst : ℝ)
    (x : ∀ n : ℕ, Fin n → E) : Prop where
  /-- The empirical measure converges weakly to the uniform law on `D` (bounded continuous test functions). -/
  weak : ∀ g : E → ℝ, Continuous g → (∃ M, ∀ y, |g y| ≤ M) →
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j, g (x n j)) atTop (𝓝 (∫ y in unitBox_56f d, g y))
  /-- `limsup I_{n,ττ}/Ĩ^ρ_{n,ττ} ≤ C_*θ`. -/
  ratio : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, P.jetInfo_53x (fun n => n) x σ0sq n J J /
    P.whittleRho_56f σ0sq (unitBox_56f d) (fun _ => 1) n J J ≤ Cst * θ + ε
  ratio_limsup : limsup (fun n : ℕ => P.jetInfo_53x (fun n => n) x σ0sq n J J /
    P.whittleRho_56f σ0sq (unitBox_56f d) (fun _ => 1) n J J) atTop ≤ Cst * θ
  /-- `θ = 0`: `I_{n,ττ} = O(n^{d/(4β)}) = o(Ĩ^ρ_{n,ττ})`. -/
  zero : θ = 0 → (∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |P.jetInfo_53x (fun n => n) x σ0sq n J J| ≤ C * (n : ℝ) ^ ((d : ℝ) / (4 * (P.s / 2)))) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((d : ℝ) / (4 * (P.s / 2))) /
      P.whittleRho_56f σ0sq (unitBox_56f d) (fun _ => 1) n J J) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => P.jetInfo_53x (fun n => n) x σ0sq n J J /
      P.whittleRho_56f σ0sq (unitBox_56f d) (fun _ => 1) n J J) atTop (𝓝 0)
  /-- For `θ < 1/(2C_*)`, large `n`: the `(τ,τ)` entry of `Δ_n(I_n-Ĩ^ρ_n)Δ_n`, `Δ_n = diag(I_n)^{-1/2}`, is `≤ -1`, and that of
  `Δ(I_n-Ĩ^ρ_n)Δ`, `Δ = diag(Ĩ^ρ_n)^{-1/2}`, is `≤ -1/2`. -/
  entries : θ < 1 / (2 * Cst) → ∀ᶠ n : ℕ in atTop,
    (diagonal (fun a => (Real.sqrt (P.jetInfo_53x (fun n => n) x σ0sq n a a))⁻¹) *
      (P.jetInfo_53x (fun n => n) x σ0sq n - P.whittleRho_56f σ0sq (unitBox_56f d) (fun _ => 1) n) *
      diagonal (fun a => (Real.sqrt (P.jetInfo_53x (fun n => n) x σ0sq n a a))⁻¹)) J J ≤ -1 ∧
    (diagonal (fun a => (Real.sqrt (P.whittleRho_56f σ0sq (unitBox_56f d) (fun _ => 1) n a a))⁻¹) *
      (P.jetInfo_53x (fun n => n) x σ0sq n - P.whittleRho_56f σ0sq (unitBox_56f d) (fun _ => 1) n) *
      diagonal (fun a => (Real.sqrt (P.whittleRho_56f σ0sq (unitBox_56f d) (fun _ => 1) n a a))⁻¹)) J J ≤ -1 / 2
  /-- `θ > 0`: fill distance `O(n^{-1/d})` on a compact subset of `D₁` with nonempty interior. -/
  fill : 0 < θ → ∃ K₂ : Set E, IsCompact K₂ ∧ K₂ ⊆ boxL_56f i0 θ ∧ (interior K₂).Nonempty ∧ ∃ C : ℝ,
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ K₂, ∃ j, dist (x n j) y ≤ C * (n : ℝ) ^ (-(1 / (d : ℝ)))
  /-- `θ > 0`: `ass:infoeps` holds (three clauses). -/
  infoeps : 0 < θ → P.InfoEps_53x (fun n => n) x σ0sq

/-! ### Bounds for the design -/

lemma gridL_zero_56f (i0 : Fin d) (n : ℕ) : (gridL_56f i0 0 n).ncard = 0 := by
  have : gridL_56f i0 0 n = ∅ := by
    ext t
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, h2⟩, -⟩
    exact absurd h2 (not_lt.2 (h1 i0).1.le)
  rw [this, Set.ncard_empty]

/-- `I_{n,JJ} ≤ (C_ℓ²/2)(C_θ + C'θN_n^d + m_n)` for large `n` on the design. -/
theorem design_info_le_56f (P : P1ScoreLocal' q (P2Vec r) d) {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d)
    (hnd : P.NlNondegAt_53x) (J : Fin q) (i0 : Fin d) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) {x : ∀ n : ℕ, Fin n → E}
    (hxD : ∀ n j, x n j ∈ unitBox_56f d) (hx : ∀ᶠ n in atTop, IsCounterDesign_56f i0 θ (P.s / 2) n (x n)) :
    ∃ Cθ : ℝ, 0 ≤ Cθ ∧ ∀ᶠ n : ℕ in atTop, P.jetInfo_53x (fun n => n) x σ0sq n J J ≤ P.Cℓ ^ 2 / 2 *
      (Cθ + blockK_56f d (P.s / 2) P.C0 σ0sq * θ * ((n : ℝ) ^ P.s⁻¹) ^ d + (gridR_56f i0 θ (P.s / 2) n).ncard) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨Dr⟩ := P.exists_ext_53x
  have hI := P.rawInfo_ext_53x (fun n => n) x σ0sq Dr one_pos
  have hell := fun ω => P.ext_ell0_53x Dr one_pos ω
  have hsl := ((P.nlNondegAt_ext_53x Dr one_pos).2 hnd).1
  set Q := Dr.extend 1 one_pos
  have hs : (d : ℝ) < 2 * (P.s / 2) := by linarith [P.s_gt]
  have hsinv : (2 * (P.s / 2))⁻¹ = P.s⁻¹ := by congr 1; ring
  set f0 : E → ℝ := fun ω => Real.exp (Q.ℓ Q.θ0 Q.η0 ω)
  have hfi : Integrable f0 := Q.integrable_exp Q.θ0 Q.η0
  have hfm : Measurable f0 := Real.measurable_exp.comp (Q.meas _ _)
  -- the block bound
  have hblock : ∃ Cθ : ℝ, 0 ≤ Cθ ∧ ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (y : Fin m → E), m = (gridL_56f i0 θ n).ncard →
      (∀ j, y j ∈ boxL_56f i0 θ) →
      (specCov volume y f0 * (specCov volume y f0 + σ0sq • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹).trace ≤
        Cθ + blockK_56f d (P.s / 2) P.C0 σ0sq * θ * ((n : ℝ) ^ P.s⁻¹) ^ d := by
    rcases h0.eq_or_lt with rfl | hθ
    · refine ⟨0, le_rfl, Eventually.of_forall fun n m y hm hy => ?_⟩
      rw [gridL_zero_56f] at hm
      subst hm
      simp [Matrix.trace]
    · have hslow' : ∀ R' η' : ℝ, 0 < η' → ∃ ρ : ℝ, ∀ ω : E, ρ ≤ ‖ω‖ → ∀ ζ : E, ‖ζ‖ ≤ R' →
          f0 ω ≤ (1 + η') * f0 (ω - ζ) := by
        intro R' η' hη'
        obtain ⟨ρ, hρ⟩ := hsl R' η' hη'
        exact ⟨ρ, fun ω hω ζ hζ => by
          have := hρ ω (-ζ) hω (by rwa [norm_neg]); rwa [← sub_eq_add_neg] at this⟩
      have hvol : (volume (closure (boxL_56f i0 θ))).toReal = θ := by
        rw [measure_congr (closure_ae_eq_of_null_frontier (frontier_boxL_56f i0 h1.le)), volume_boxL_56f i0 h0 h1.le]
      obtain ⟨Cθ, hCθ, hb⟩ := block_trace_le_56f (bounded_boxL_56f i0 θ) hθ hvol (CF := Q.C0 / Q.c0) (M := Q.s)
        (div_nonneg Q.C0_pos.le Q.c0_pos.le) (Cf := P.C0) hσ hs (fun ω => Real.exp_pos _)
        (fun ω => by show Real.exp _ = Real.exp _; rw [Q.even]) hfm hfi Q.ratio0 hslow'
        (fun ω => by
          show Real.exp (Q.ℓ Q.θ0 Q.η0 ω) ≤ _
          rw [hell, show -(2 * (P.s / 2)) = -P.s by ring]; exact P.hi ω)
      refine ⟨Cθ, hCθ, ?_⟩
      filter_upwards [(n1_div_tendsto_56f i0 h0 h1.le).eventually_lt_const (by linarith : θ < 2 * θ),
        eventually_ge_atTop 1] with n hn hn1 m y hm hy
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
      rw [div_lt_iff₀ hn'] at hn
      have := hb y hn1 (by rw [hm]; exact hn.le) hy
      rwa [hsinv] at this
  obtain ⟨Cθ, hCθ, hb⟩ := hblock
  refine ⟨Cθ, hCθ, ?_⟩
  filter_upwards [hb, hx, eventually_ge_atTop 1] with n hbn hxn hn1
  have h2 := Q.info_le_trace_56f (fun n => n) x σ0sq hσ bounded_unitBox_56f hxD n J
  rw [hI] at h2
  obtain ⟨m, y, hm, hy, ht⟩ := design_trace_le_56f hn1 hxn (fun ω => (Real.exp_pos (Q.ℓ Q.θ0 Q.η0 ω)).le) hfi hσ
  refine h2.trans (mul_le_mul_of_nonneg_left (ht.trans ?_) (by positivity))
  exact add_le_add (hbn m y hm hy) le_rfl

/-- The entry `(J,J)` of a normalised difference. -/
lemma entry_56f (A B : Matrix (Fin q) (Fin q) ℝ) (w : Fin q → ℝ) (J : Fin q) :
    (diagonal w * (A - B) * diagonal w) J J = w J * (A J J - B J J) * w J := by
  rw [mul_diagonal, diagonal_mul, Matrix.sub_apply]

/-- **All conclusions for locations `x'` close to the design** (`x' = x` included). -/
theorem concl_of_close_56f (P : P1ScoreLocal' q (P2Vec r) d) {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d)
    (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt_53x) {J : Fin q} (hγ : P.γ J = 0) {cb : ℝ} (hcb : 0 < cb)
    (hlow : ∀ᶠ K' : ℝ in atTop, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ J)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2)
    (i0 : Fin d) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) {x x' : ∀ n : ℕ, Fin n → E}
    (hxD : ∀ n j, x n j ∈ unitBox_56f d) (hx : ∀ᶠ n in atTop, IsCounterDesign_56f i0 θ (P.s / 2) n (x n))
    (hxD' : ∀ n j, x' n j ∈ unitBox_56f d) (hdist : ∀ n j, dist (x' n j) (x n j) ≤ 1 / (n : ℝ))
    (hL : ∀ᶠ n in atTop, ∀ j, x n j ∈ boxL_56f i0 θ → x' n j = x n j)
    (hclose : ∀ n, |P.jetInfo_53x (fun n => n) x' σ0sq n J J - P.jetInfo_53x (fun n => n) x σ0sq n J J| ≤ 1)
    (hpos : ∀ n, 0 < P.jetInfo_53x (fun n => n) x σ0sq n J J → 0 < P.jetInfo_53x (fun n => n) x' σ0sq n J J) :
    CounterConcl_56f P σ0sq J i0 θ (Cstar_56f d σ0sq P.s P.c0 P.C0 P.Cℓ cb) x' := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < P.s := hdR.trans P.s_gt
  have hβ : 0 < P.s / 2 := by positivity
  have hβd : (d : ℝ) < 2 * (P.s / 2) := by linarith [P.s_gt]
  have hKt : Tendsto (fun n : ℕ => ((n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  set c := whittleLow_56f d σ0sq P.s P.c0 cb with hc
  have hc0 : 0 < c := by
    have := vB_pos_56f d; have := P.c0_pos
    simp only [hc, whittleLow_56f]; positivity
  set C' := blockK_56f d (P.s / 2) P.C0 σ0sq
  have hC' : 0 ≤ C' := blockK_nonneg_56f hβd
  set Cst := Cstar_56f d σ0sq P.s P.c0 P.C0 P.Cℓ cb with hCst
  have hCst0 : 0 < Cst := Cstar_pos_56f _ _ _ _ _ _ _
  have hCle : (P.Cℓ ^ 2 + 1) * C' / (2 * c) ≤ Cst := le_max_left _ _
  set Iv : ℕ → ℝ := fun n => P.jetInfo_53x (fun n => n) x' σ0sq n J J with hIv
  set Jv : ℕ → ℝ := fun n => P.whittleRho_56f σ0sq (unitBox_56f d) (fun _ => 1) n J J with hJv
  set Nd : ℕ → ℝ := fun n => ((n : ℝ) ^ P.s⁻¹) ^ d with hNd
  set mN : ℕ → ℝ := fun n => ((gridR_56f i0 θ (P.s / 2) n).ncard : ℝ) with hmN
  set a : ℝ := (d : ℝ) / (4 * (P.s / 2)) with ha
  have ha0 : 0 < a := by positivity
  have hNdt : Tendsto Nd atTop atTop :=
    (tendsto_pow_atTop (by omega)).comp ((tendsto_rpow_atTop (inv_pos.2 hs)).comp hKt)
  have hNda : ∀ n : ℕ, Nd n = (n : ℝ) ^ (2 * a) := fun n => by
    simp only [hNd]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1; simp only [ha]; field_simp; ring
  have hmle : ∀ᶠ n : ℕ in atTop, mN n ≤ 2 * (n : ℝ) ^ a := mn_le_56f i0 h0 h1.le hβ
  -- `n^a/N^d → 0`
  have haN : Tendsto (fun n : ℕ => (n : ℝ) ^ a / Nd n) atTop (𝓝 0) :=
    P2_mn_ratio (Cm := 1) ha0 (fun n => by positivity) (fun n => by rw [one_mul]) hNda
  have hm : Tendsto (fun n => mN n / Nd n) atTop (𝓝 0) := by
    have h2 := haN.const_mul 2
    rw [mul_zero] at h2
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) (hmle.mono fun n hn => ?_) h2
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn (by positivity)
  obtain ⟨Cθ, hCθ, hup⟩ := design_info_le_56f P hσ hd hnd J i0 h0 h1 hxD hx
  -- the bound for `x'`
  set Cs' := Real.sqrt (P.Cℓ ^ 2 + 1) with hCs'
  have hCs2 : Cs' ^ 2 = P.Cℓ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  set T1 : ℕ → ℝ := fun n => (Cθ + 2) + C' * θ * Nd n with hT1
  have hI : ∀ᶠ n in atTop, Iv n ≤ Cs' ^ 2 / 2 * (T1 n + mN n) := by
    filter_upwards [hup] with n hn
    have h2 := (abs_le.1 (hclose n)).2
    have h3 : 0 ≤ C' * θ * Nd n := by positivity
    have h4 : 0 ≤ mN n := Nat.cast_nonneg _
    have h5 : 0 ≤ P.Cℓ ^ 2 := sq_nonneg _
    rw [hCs2]
    simp only [hT1]
    simp only [hIv]
    nlinarith
  have hJ : ∀ᶠ n in atTop, c * Nd n ≤ Jv n := P.whittleRho_ge_56f σ0sq hσ hd hγ hcb hlow
  have hJpos : ∀ᶠ n in atTop, 0 < Jv n := by
    filter_upwards [hJ, hNdt.eventually_gt_atTop 0] with n hn hN
    exact lt_of_lt_of_le (mul_pos hc0 hN) hn
  -- the fill distance
  have hfill : 0 < θ → ∀ᶠ n : ℕ in atTop, ∀ y ∈ coreL_56f d θ, ∃ j,
      dist (x' n j) y ≤ Real.sqrt d * (n : ℝ) ^ (-(1 / (d : ℝ))) := fun hθ => by
    filter_upwards [counter_fill_56f i0 hθ h1 hx, hL] with n hn hLn y hy
    obtain ⟨j, hj, hj'⟩ := hn y hy
    exact ⟨j, by rw [hLn j hj]; exact hj'⟩
  have hQU : 0 < θ → P1ScoreFamily.QuasiUnifK2 (unitBox_56f d) (fun n => n) x' := fun hθ =>
    ⟨hxD', coreL_56f d θ, interior_coreL_56f hθ, Real.sqrt d, hfill hθ⟩
  have hIE : 0 < θ → P.InfoEps_53x (fun n => n) x' σ0sq := fun hθ =>
    (P.nlorders_local_53x hσ hd hγd hnd bounded_unitBox_56f (fun n => n) x' (hQU hθ) hKt).2
  -- positivity of the information
  have hIpos : ∀ᶠ n in atTop, 0 < Iv n := by
    rcases h0.eq_or_lt with hθ | hθ
    · subst hθ
      obtain ⟨Dr⟩ := P.exists_ext_53x
      have hp := (Dr.extend 1 one_pos).info_pos_stack_56f hσ hd hγd ((P.nlNondegAt_ext_53x Dr one_pos).2 hnd) J i0 hβ hβd hx
      rw [P.rawInfo_ext_53x (fun n => n) x σ0sq Dr one_pos] at hp
      exact hp.mono fun n hn => hpos n hn
    · obtain ⟨⟨⟨c1, hc1, hev⟩, -⟩, -⟩ := hIE hθ
      filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      refine lt_of_lt_of_le (mul_pos hc1 ?_) (hn J)
      have hN0 : 0 < ((n : ℕ) : ℝ) ^ P.s⁻¹ := Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
      unfold P1ScoreLocal'.Jε_53x
      rw [hγ]
      simp only [mul_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, lintegral_one, Measure.restrict_apply_univ]
      exact ENNReal.toReal_pos (measure_closedBall_pos volume _ hN0).ne' measure_closedBall_lt_top.ne
  have hTt : ∀ᶠ n in atTop, T1 n + mN n ≤ T1 n + mN n := Eventually.of_forall fun _ => le_rfl
  have hT1' : ∀ᶠ n in atTop, T1 n ≤ (Cθ + 2) + C' * θ * Nd n := Eventually.of_forall fun _ => le_rfl
  have hmN0 : ∀ n, 0 ≤ mN n := fun n => Nat.cast_nonneg _
  have hratio : ∀ ε > 0, ∀ᶠ n in atTop, Iv n / Jv n ≤ Cst * θ + ε := fun ε hε => by
    filter_upwards [P2_densitycounter_ratio hc0 h0 hC' (by linarith : 0 ≤ Cθ + 2) hmN0 hI hTt hT1' hJ hNdt hm ε hε]
      with n hn
    refine hn.trans ?_
    rw [hCs2]
    have := mul_le_mul_of_nonneg_right hCle h0
    linarith
  refine ⟨?_, hratio, ?_, ?_, ?_, ?_, hIE⟩
  · -- weak convergence
    rintro g hg ⟨M, hM⟩
    have hw := counter_weak_56f i0 h0 h1 hβ hβd hx hg hM
    have huc := (bounded_unitBox_56f (d := d)).isCompact_closure.uniformContinuousOn_of_continuous hg.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    have hdiff : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j, g (x' n j) - (n : ℝ)⁻¹ * ∑ j, g (x n j)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop']
      intro ε hε
      obtain ⟨δ, hδ, hgd⟩ := huc (ε / 2) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, fun n hn => ?_⟩
      have hnN : (1 / δ) < n := hN.trans (by exact_mod_cast hn)
      have hn' : (0 : ℝ) < n := lt_trans (by positivity) hnN
      have hnd' : 1 / (n : ℝ) < δ := by rw [div_lt_iff₀ hn']; rw [div_lt_iff₀ hδ] at hnN; linarith
      rw [Real.dist_eq, sub_zero, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hn')]
      have hb : |∑ j, (g (x' n j) - g (x n j))| ≤ n * (ε / 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have := Finset.sum_le_card_nsmul Finset.univ (fun j => |g (x' n j) - g (x n j)|) (ε / 2) fun j _ =>
          (hgd _ (subset_closure (hxD' n j)) _ (subset_closure (hxD n j)) ((hdist n j).trans_lt hnd')).le
        simpa using this
      calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * (n * (ε / 2)) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
    have := hdiff.add hw
    rw [zero_add] at this
    exact this.congr fun n => by ring
  · -- limsup
    have hcob : IsCoboundedUnder (· ≤ ·) atTop fun n : ℕ => Iv n / Jv n :=
      isCoboundedUnder_le_of_eventually_le atTop (x := 0)
        ((hIpos.and hJpos).mono fun n hn => (div_pos hn.1 hn.2).le)
    exact le_of_forall_pos_le_add fun ε hε => limsup_le_of_le hcob (hratio ε hε)
  · -- `θ = 0`
    intro hθ
    refine ⟨⟨Cs' ^ 2 / 2 * (Cθ + 4), ?_⟩, ?_, ?_⟩
    · filter_upwards [hI, hIpos, hmle, eventually_ge_atTop 1] with n hn hp hmn hn1
      have h1a : (1 : ℝ) ≤ (n : ℝ) ^ a := Real.one_le_rpow (by exact_mod_cast hn1) ha0.le
      show |Iv n| ≤ _
      rw [abs_of_pos hp, mul_assoc]
      refine hn.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simp only [hT1]; rw [hθ]
      nlinarith
    · have h2 := haN.const_mul c⁻¹
      rw [mul_zero] at h2
      refine squeeze_zero' (hJpos.mono fun n hn => div_nonneg (by positivity) hn.le) ?_ h2
      filter_upwards [hJ, hNdt.eventually_gt_atTop 0] with n hn hN
      calc (n : ℝ) ^ a / Jv n ≤ (n : ℝ) ^ a / (c * Nd n) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hc0 hN) hn
        _ = c⁻¹ * ((n : ℝ) ^ a / Nd n) := by field_simp
    · refine P2_densitycounter_zero hc0 hC' (by linarith : 0 ≤ Cθ + 2) hmN0 (hIpos.mono fun n hn => hn.le) hI hTt ?_
        hJ hNdt hm
      rw [← hθ]; exact hT1'
  · -- the entries
    intro hθ
    have hsm : Cs' ^ 2 * C' / (2 * c) * θ < 1 / 2 := by
      rw [hCs2]
      refine (mul_le_mul_of_nonneg_right hCle h0).trans_lt ?_
      rw [lt_div_iff₀ (by positivity)] at hθ; linarith
    filter_upwards [P2_prop_densitycounter hc0 h0 hC' (by linarith : 0 ≤ Cθ + 2) hmN0 hIpos hI hTt hT1' hJ hNdt hm hsm,
      hIpos, hJpos] with n hn hIp hJp
    rw [entry_56f, entry_56f]
    have key : ∀ {A X : ℝ}, 0 < A → (Real.sqrt A)⁻¹ * X * (Real.sqrt A)⁻¹ = X / A := fun {A X} hA => by
      have h2 := Real.mul_self_sqrt hA.le
      have h3 := Real.sqrt_pos.2 hA
      rw [eq_div_iff hA.ne']; nth_rw 3 [← h2]; field_simp
    refine ⟨?_, ?_⟩
    · rw [key hIp]
      have e : (Iv n - Jv n) / Iv n = 1 - Jv n / Iv n := by field_simp
      exact e.trans_le hn.1
    · rw [key hJp]
      have e : (Iv n - Jv n) / Jv n = Iv n / Jv n - 1 := by field_simp
      exact e.trans_le hn.2
  · intro hθ
    exact ⟨coreL_56f d θ, isCompact_coreL_56f i0 hθ h1, coreL_subset_56f i0 hθ h1, interior_coreL_56f hθ, Real.sqrt d,
      hfill hθ⟩

/-- The information is continuous in the locations. -/
lemma jetInfo_continuous_56f (P : P1ScoreLocal' q (P2Vec r) d) {σ0sq : ℝ} (hσ : 0 < σ0sq) (J : Fin q) (n : ℕ) :
    Continuous fun y : Fin n → E => P.jetInfo_53x (fun _ => n) (fun _ => y) σ0sq 0 J J := by
  obtain ⟨Dr⟩ := P.exists_ext_53x
  have h := (Dr.extend 1 one_pos).rawInfo_continuous_55i hσ n J.castSucc J.castSucc
  refine h.congr fun y => ?_
  show (Dr.extend 1 one_pos).rawInfo (fun _ => n) (fun _ => y) σ0sq 0 J.castSucc J.castSucc = _
  rw [P.rawInfo_ext_53x (fun _ => n) (fun _ => y) σ0sq Dr one_pos]; rfl

/-- **`prop:densitycounter`** (`supp/part2.tex`), complete. `D = (0,1)^d`, `d ≥ 1`, `σ_ε² > 0`. There is `C_* > 0`, depending
only on `d`, `σ_ε²`, `s = 2β` and the constants `c₀, C₀, C_s, c_b` of `ass:nlnondeg`, such that for every family
`P : P1ScoreLocal' q (P2Vec r) d` with these constants satisfying `ass:nlnondeg` at the truth, with orders `γ_a ≤ d/2`, every
coordinate `J` of order `0` (the leading coefficient `τ`), and every `θ ∈ [0,1)`:
* the design exists for all large `n`;
* for every sequence of designs `x` as in the paper (`IsCounterDesign_56f`, `s_n = n^{-1/(4β)}`), all conclusions
  `CounterConcl_56f` hold: weak convergence to the uniform law, `limsup I_{n,ττ}/Ĩ^ρ_{n,ττ} ≤ C_*θ`, the clause `θ = 0`, the two
  normalised entries for `θ < 1/(2C_*)`, the fill distance and `ass:infoeps` for `θ > 0`;
* the same holds with distinct locations: some `x'`, injective, equal to `x` in `D₁`, in `D₂` where `x` is, within `1/n` of `x`,
  with `I_{n,ττ}` changed by at most `1`.
(For small `n`, where the recipe cannot be carried out, `x n` is any set of `n` points of `D`.) -/
theorem prop_densitycounter_paper_56f (hd : 1 ≤ d) {σ0sq : ℝ} (hσ : 0 < σ0sq) (s c0 C0 Cs cb : ℝ) (hcb : 0 < cb) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ {q r : ℕ} (P : P1ScoreLocal' q (P2Vec r) d), P.s = s → P.c0 = c0 → P.C0 = C0 → P.Cℓ = Cs →
      P.NlNondegAt_53x → (∀ j, 2 * P.γ j ≤ d) → ∀ J : Fin q, P.γ J = 0 →
      (∀ᶠ K' : ℝ in atTop, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ J)) ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2) →
      ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
        (∀ᶠ n : ℕ in atTop, ∃ x : Fin n → E, IsCounterDesign_56f ⟨0, hd⟩ θ (s / 2) n x) ∧
        ∀ x : ∀ n : ℕ, Fin n → E, (∀ n j, x n j ∈ unitBox_56f d) →
          (∀ᶠ n in atTop, IsCounterDesign_56f ⟨0, hd⟩ θ (s / 2) n (x n)) →
          CounterConcl_56f P σ0sq J ⟨0, hd⟩ θ Cst x ∧
          ∃ x' : ∀ n : ℕ, Fin n → E, (∀ n, Function.Injective (x' n)) ∧ (∀ n j, x' n j ∈ unitBox_56f d) ∧
            (∀ n j, dist (x' n j) (x n j) ≤ 1 / (n : ℝ)) ∧
            (∀ᶠ n in atTop, ∀ j, (x n j ∈ boxL_56f ⟨0, hd⟩ θ → x' n j = x n j) ∧
              (x n j ∈ boxR_56f ⟨0, hd⟩ θ → x' n j ∈ boxR_56f ⟨0, hd⟩ θ)) ∧
            (∀ n, |P.jetInfo_53x (fun n => n) x' σ0sq n J J - P.jetInfo_53x (fun n => n) x σ0sq n J J| ≤ 1) ∧
            CounterConcl_56f P σ0sq J ⟨0, hd⟩ θ Cst x' := by
  classical
  refine ⟨Cstar_56f d σ0sq s c0 C0 Cs cb, Cstar_pos_56f _ _ _ _ _ _ _, ?_⟩
  intro q r P hs hc0 hC0 hCs hnd hγd J hγ hlow θ h0 h1
  subst hs hc0 hC0 hCs
  have hsP : 0 < P.s := lt_of_le_of_lt (Nat.cast_nonneg d) P.s_gt
  set i0 : Fin d := ⟨0, hd⟩
  refine ⟨exists_counterDesign_56f i0 h0 h1 (by positivity), fun x hxD hx => ⟨?_, ?_⟩⟩
  · exact concl_of_close_56f P hσ hd hγd hnd hγ hcb hlow i0 h0 h1 hxD hx hxD
      (fun n j => by rw [dist_self]; positivity) (Eventually.of_forall fun n j _ => rfl)
      (fun n => by rw [sub_self, abs_zero]; exact zero_le_one) (fun n h => h)
  · -- the choice at each stage
    have hG : ∀ n : ℕ, ∀ᶠ y in 𝓝 (x n), (∀ j, dist (y j) (x n j) ≤ 1 / (n : ℝ)) ∧
        |P.jetInfo_53x (fun _ => n) (fun _ => y) σ0sq 0 J J - P.jetInfo_53x (fun n => n) x σ0sq n J J| ≤ 1 ∧
        (0 < P.jetInfo_53x (fun n => n) x σ0sq n J J → 0 < P.jetInfo_53x (fun _ => n) (fun _ => y) σ0sq 0 J J) := by
      intro n
      have hcn := (jetInfo_continuous_56f P hσ J n).tendsto (x n)
      refine (eventually_all.2 fun j => ?_).and (Eventually.and ?_ ?_)
      · have hn : (0 : ℝ) < n := by exact_mod_cast (Fin.pos j)
        exact ((continuous_apply j).tendsto (x n)).eventually (closedBall_mem_nhds _ (by positivity))
      · exact hcn.eventually (closedBall_mem_nhds _ one_pos)
      · by_cases hp : 0 < P.jetInfo_53x (fun n => n) x σ0sq n J J
        · exact (hcn.eventually (lt_mem_nhds hp)).mono fun y hy _ => hy
        · exact Eventually.of_forall fun y h => absurd h hp
    have hch : ∀ n : ℕ, ∃ y : Fin n → E, Function.Injective y ∧ (∀ j, y j ∈ unitBox_56f d) ∧
        (IsCounterDesign_56f i0 θ (P.s / 2) n (x n) → ∀ j, (x n j ∈ boxL_56f i0 θ → y j = x n j) ∧
          (x n j ∈ boxR_56f i0 θ → y j ∈ boxR_56f i0 θ)) ∧
        (∀ j, dist (y j) (x n j) ≤ 1 / (n : ℝ)) ∧
        |P.jetInfo_53x (fun _ => n) (fun _ => y) σ0sq 0 J J - P.jetInfo_53x (fun n => n) x σ0sq n J J| ≤ 1 ∧
        (0 < P.jetInfo_53x (fun n => n) x σ0sq n J J → 0 < P.jetInfo_53x (fun _ => n) (fun _ => y) σ0sq 0 J J) := by
      intro n
      by_cases hdes : IsCounterDesign_56f i0 θ (P.s / 2) n (x n)
      · obtain ⟨y, hy1, hy2, hy3, hy4⟩ := exists_distinct_56f hd (x n) (isOpen_boxR_56f i0 θ) (boxL_disjoint_56f i0 θ)
          hdes.mem_or hdes.injOn_boxL (hG n)
        refine ⟨y, hy1, fun j => ?_, fun _ j => ⟨hy2 j, hy3 j⟩, hy4⟩
        rcases hdes.mem_or j with h | h
        · rw [hy2 j h]; exact h.1
        · exact (hy3 j h).1
      · obtain ⟨y, hy1, -, hy3, hy4⟩ := exists_distinct_56f hd (x n) (A := ∅) isOpen_unitBox_56f
          (Set.empty_disjoint _) (fun j => Or.inr (hxD n j)) (fun j hj => absurd hj (by simp)) (hG n)
        exact ⟨y, hy1, fun j => hy3 j (hxD n j), fun h => absurd h hdes, hy4⟩
    choose x' h1' h2' h3' h4' h5' h6' using hch
    refine ⟨x', h1', h2', h4', hx.mono fun n hn => h3' n hn, h5', ?_⟩
    exact concl_of_close_56f P hσ hd hγd hnd hγ hcb hlow i0 h0 h1 hxD hx h2' h4'
      (hx.mono fun n hn j => (h3' n hn j).1) h5' h6'

/-- The hypothesis of `prop:nlorders` from the conclusions of `prop:densitycounter`, `θ > 0`. -/
lemma CounterConcl_56f.quasiUnif {P : P1ScoreLocal' q (P2Vec r) d} {σ0sq : ℝ} {J : Fin q} {i0 : Fin d} {θ Cst : ℝ}
    {x : ∀ n : ℕ, Fin n → E} (h : CounterConcl_56f P σ0sq J i0 θ Cst x) (hxD : ∀ n j, x n j ∈ unitBox_56f d)
    (hθ : 0 < θ) : P1ScoreFamily.QuasiUnifK2 (unitBox_56f d) (fun n => n) x := by
  obtain ⟨K₂, -, -, hint, C, hC⟩ := h.fill hθ
  exact ⟨hxD, K₂, hint, C, hC⟩

/-- `ass:infoeps` (jet and eigenvalue clauses) for a `P1ScoreFamily`, from the fill distance. -/
theorem infoEpsJet_quasi_56f (P : P1ScoreFamily q (P2Vec r) d) {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d)
    (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt P.η0) {x : ∀ n : ℕ, Fin n → E}
    (hQ : P1ScoreFamily.QuasiUnifK2 (unitBox_56f d) (fun n => n) x) : P.InfoEpsJet (fun n => n) x σ0sq := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  exact NoisyScaleR52v.infoEpsJet_of_nlNondeg_52v P (fun n => n) x hσ hd hγd hnd bounded_unitBox_56f hQ
    tendsto_natCast_atTop_atTop

/-- **`prop:densitycounter`, "`thm:part2`(b) applies"** (`θ > 0`; both versions of the design, through
`CounterConcl_56f.quasiUnif`): the three statements of `thm:part2`(b) for the locations `x`, with `ass:infoeps` discharged.
(1) minimax bound at every value of the nuisance; (2) the one-step estimator; (3) maximum likelihood, under
`ass:identeps`, which `thm:part2`(b) itself assumes for it. -/
theorem prop_densitycounter_part2b_56f (P : P1ScoreFamily q (P2Vec r) d) {σ0sq : ℝ} (hσ : 0 < σ0sq)
    (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt P.η0) {x : ∀ n : ℕ, Fin n → E}
    (hQ : P1ScoreFamily.QuasiUnifK2 (unitBox_56f d) (fun n => n) x) :
    (type_of% (P.part2_b_lamMin_lin_55i (fun n => n) x σ0sq hσ hU hd hγd tendsto_natCast_atTop_atTop
      bounded_unitBox_56f hQ.1 (infoEpsJet_quasi_56f P hσ hd hγd hnd hQ))) ∧
    (type_of% (@P1ScoreFamily.part2_b_onestep_lin_55i q r d P (fun n => n) x σ0sq hσ hU hd hγd _
      tendsto_natCast_atTop_atTop bounded_unitBox_56f hQ.1 (infoEpsJet_quasi_56f P hσ hd hγd hnd hQ))) ∧
    (type_of% (@P1ScoreFamily.part2_b_ml_lin_55i q r d P (fun n => n) x σ0sq hσ hU hd hγd _
      tendsto_natCast_atTop_atTop bounded_unitBox_56f hQ.1 (infoEpsJet_quasi_56f P hσ hd hγd hnd hQ))) :=
  ⟨P.part2_b_lamMin_lin_55i (fun n => n) x σ0sq hσ hU hd hγd tendsto_natCast_atTop_atTop
      bounded_unitBox_56f hQ.1 (infoEpsJet_quasi_56f P hσ hd hγd hnd hQ),
    @P1ScoreFamily.part2_b_onestep_lin_55i q r d P (fun n => n) x σ0sq hσ hU hd hγd _
      tendsto_natCast_atTop_atTop bounded_unitBox_56f hQ.1 (infoEpsJet_quasi_56f P hσ hd hγd hnd hQ),
    @P1ScoreFamily.part2_b_ml_lin_55i q r d P (fun n => n) x σ0sq hσ hU hd hγd _
      tendsto_natCast_atTop_atTop bounded_unitBox_56f hQ.1 (infoEpsJet_quasi_56f P hσ hd hγd hnd hQ)⟩

/-- A sequence of designs exists: the recipe for all large `n`, points of `D` for the others. -/
theorem exists_counterSeq_56f (i0 : Fin d) {θ β : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (hβ : 0 < β) :
    ∃ x : ∀ n : ℕ, Fin n → E, (∀ n j, x n j ∈ unitBox_56f d) ∧ ∀ᶠ n in atTop, IsCounterDesign_56f i0 θ β n (x n) := by
  classical
  have h := exists_counterDesign_56f i0 h0 h1 hβ
  refine ⟨fun n => if hn : ∃ x : Fin n → E, IsCounterDesign_56f i0 θ β n x then hn.choose
    else fun _ => WithLp.toLp 2 fun _ => 1 / 2, fun n j => ?_, h.mono fun n hn => ?_⟩
  · by_cases hn : ∃ x : Fin n → E, IsCounterDesign_56f i0 θ β n x
    · simp only [hn, dite_true]; exact hn.choose_spec.mem_box j
    · simp only [hn, dite_false]
      intro i
      show (1 / 2 : ℝ) ∈ _
      constructor <;> norm_num
  · simp only [hn, dite_true]; exact hn.choose_spec

/-- **Non-vacuity**: the Matérn family with noise (`d ≤ 3`, any `s = 2β > d`) satisfies every hypothesis of
`prop_densitycounter_paper_56f` with its leading coefficient, and a sequence of designs exists for every `θ ∈ [0,1)`. -/
theorem prop_densitycounter_witness_56f (s : ℝ) (hs : (d : ℝ) < s) (hd4 : (d : ℝ) < 4) (hd : 1 ≤ d) {σ0sq : ℝ}
    (hσ : 0 < σ0sq) : ∃ Cst : ℝ, 0 < Cst ∧ ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ x : ∀ n : ℕ, Fin n → E,
      (∀ n j, x n j ∈ unitBox_56f d) ∧ (∀ᶠ n in atTop, IsCounterDesign_56f ⟨0, hd⟩ θ (s / 2) n (x n)) ∧
      CounterConcl_56f (NoisyScaleR52v.maternNoisyLocal_52v s hs hd4) σ0sq 0 ⟨0, hd⟩ θ Cst x := by
  set P := NoisyScaleR52v.maternNoisyLocal_52v s hs hd4
  have hnd : P.NlNondegAt_53x := maternNoisyLocal_nlNondeg_53x s hs hd4
  obtain ⟨cb, hcb, hlow⟩ := hnd.2.2.2.1
  obtain ⟨Cst, hC, h⟩ := prop_densitycounter_paper_56f hd hσ P.s P.c0 P.C0 P.Cℓ cb hcb
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  refine ⟨Cst, hC, fun θ h0 h1 => ?_⟩
  obtain ⟨x, hxD, hx⟩ := exists_counterSeq_56f (⟨0, hd⟩ : Fin d) h0 h1 (by positivity : 0 < s / 2)
  exact ⟨x, hxD, hx, ((h P rfl rfl rfl rfl hnd (fun j => by show 2 * (0 : ℝ) ≤ d; simp) 0 rfl
    (hlow.mono fun K' hK' => hK' 0) θ h0 h1).2 x hxD hx).1⟩

/-- ** bundle, `prop:densitycounter`** (clause → declaration):
* the design, the constant `C_*` before the family, `θ` and the design, weak convergence, `limsup ≤ C_*θ`, the clause
  `θ = 0`, both normalised entries, fill distance and `ass:infoeps` for `θ > 0`, and the same with distinct locations →
  `prop_densitycounter_paper_56f` (fields of `CounterConcl_56f`);
* "`thm:part2`(b) applies" → `prop_densitycounter_part2b_56f`, with `CounterConcl_56f.quasiUnif` for both versions;
* non-vacuity → `prop_densitycounter_witness_56f`, `exists_counterSeq_56f`. -/
theorem prop_densitycounter_bundle_56f :
    (type_of% @prop_densitycounter_paper_56f) ∧ (type_of% @prop_densitycounter_part2b_56f) ∧
    (type_of% @CounterConcl_56f.quasiUnif) ∧ (type_of% @prop_densitycounter_witness_56f) ∧
    (type_of% @exists_counterSeq_56f) :=
  ⟨@prop_densitycounter_paper_56f, @prop_densitycounter_part2b_56f, @CounterConcl_56f.quasiUnif,
    @prop_densitycounter_witness_56f, @exists_counterSeq_56f⟩

end MLEJets.DensCounterR56f
