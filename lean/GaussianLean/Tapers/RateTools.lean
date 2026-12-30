import GaussianLean.Tapers.SparseGram
import GaussianLean.Tapers.LaurentSymbol

/-!
# Rate tools for sparse taper Gram matrices

* `tauR_le_rpow`: **`τ_R ≤ C(1+R)^{-M}`** for a rapidly decaying `G` (`τ_R` of `gd-lem:taperc`(1)).
* `sep_sum_le`: sums `∑_{a∈A}(1+|w_a|)^{-M} ≤ C s^{-M}` over points `w_a = s·q_a` with `q_a` distinct nonzero
  integer vectors (any index type; also used for `lem:far-sparse`).
* `lat_sep_rows`: for `S ⊆ Rℤ^d`, the separated row sums `∑_{m≠n}(1+|k_n-k_m|)^{-M}` and, if `n+m ≠ 0` on `S`
  (half-space), `∑_m(1+|k_n+k_m|)^{-M}` are `≤ C(2πR/L)^{-M}`, `k_n = (2π/L)n`.
* `far_rate`: the scalar bookkeeping `e_C + e_P + 2δ ≤ K x` when `e, ρ, ρ', η ≤ Bx`, `0 ≤ x ≤ 1`.
* `eventually_log_affine_le`: `A log x + B ≤ γx` eventually (`γ > 0`), for "negative power of `n`" steps.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory GaussianLean.TaperGrid GaussianLean.Poisson

section Tau

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **`τ_R ≤ C(1+R)^{-M}`**: if `|G(ζ)| ≤ C_G(1+|ζ|)^{-N}` with `2N - a - 2M > dim V`. -/
theorem tauR_le_rpow {G : V → ℂ} {CG N a M : ℝ} (hM : 0 ≤ M)
    (hN : (Module.finrank ℝ V : ℝ) < 2 * N - a - 2 * M) (hG : ∀ ζ, ‖G ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-N)) :
    ∃ C, 0 ≤ C ∧ ∀ R, 0 ≤ R → tauR G a R ≤ C * (1 + R) ^ (-M) := by
  set r := 2 * N - a - 2 * M
  have hI := integrable_one_add_norm (E := V) (μ := volume) hN
  set I := ∫ ζ : V, (1 + ‖ζ‖) ^ (-r)
  refine ⟨Real.sqrt (CG ^ 2 * I), Real.sqrt_nonneg _, fun R hR => ?_⟩
  have hR1 : 0 < 1 + R := by linarith
  have hpt : ∀ ζ : V, R < ‖ζ‖ → (1 + ‖ζ‖) ^ a * ‖G ζ‖ ^ 2 ≤
      CG ^ 2 * (1 + R) ^ (-(2 * M)) * (1 + ‖ζ‖) ^ (-r) := by
    intro ζ hζ
    have hx : 0 < 1 + ‖ζ‖ := by positivity
    have h1 : ‖G ζ‖ ^ 2 ≤ CG ^ 2 * (1 + ‖ζ‖) ^ (-(2 * N)) := by
      calc ‖G ζ‖ ^ 2 ≤ (CG * (1 + ‖ζ‖) ^ (-N)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG ζ) 2
        _ = CG ^ 2 * (1 + ‖ζ‖) ^ (-(2 * N)) := by
          rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ζ‖) ^ (-N)) 2, ← Real.rpow_mul hx.le]
          congr 2; push_cast; ring
    have h2 : (1 + ‖ζ‖) ^ (-(2 * M)) ≤ (1 + R) ^ (-(2 * M)) := by
      exact Real.rpow_le_rpow_of_nonpos hR1 (by linarith) (by linarith)
    have e : (1 + ‖ζ‖) ^ a * (1 + ‖ζ‖) ^ (-(2 * N)) = (1 + ‖ζ‖) ^ (-(2 * M)) * (1 + ‖ζ‖) ^ (-r) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; simp only [r]; ring
    calc (1 + ‖ζ‖) ^ a * ‖G ζ‖ ^ 2 ≤ (1 + ‖ζ‖) ^ a * (CG ^ 2 * (1 + ‖ζ‖) ^ (-(2 * N))) := by gcongr
      _ = CG ^ 2 * ((1 + ‖ζ‖) ^ (-(2 * M)) * (1 + ‖ζ‖) ^ (-r)) := by rw [← e]; ring
      _ ≤ CG ^ 2 * ((1 + R) ^ (-(2 * M)) * (1 + ‖ζ‖) ^ (-r)) := by gcongr
      _ = _ := by ring
  have hint : ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ a * ‖G ζ‖ ^ 2 ≤
      CG ^ 2 * (1 + R) ^ (-(2 * M)) * I := by
    calc ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ a * ‖G ζ‖ ^ 2
        ≤ ∫ ζ in {ζ : V | R < ‖ζ‖}, CG ^ 2 * (1 + R) ^ (-(2 * M)) * (1 + ‖ζ‖) ^ (-r) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ζ => by positivity)
            (hI.const_mul _).integrableOn ?_
          exact (ae_restrict_iff' (measurableSet_tail R)).2 (Filter.Eventually.of_forall fun ζ hζ => hpt ζ hζ)
      _ ≤ ∫ ζ, CG ^ 2 * (1 + R) ^ (-(2 * M)) * (1 + ‖ζ‖) ^ (-r) :=
          setIntegral_le_integral (hI.const_mul _) (Filter.Eventually.of_forall fun ζ => by positivity)
      _ = _ := integral_const_mul _ _
  unfold tauR
  calc Real.sqrt (∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ a * ‖G ζ‖ ^ 2)
      ≤ Real.sqrt (CG ^ 2 * I * ((1 + R) ^ (-M)) ^ 2) := by
        refine Real.sqrt_le_sqrt (hint.trans (le_of_eq ?_))
        rw [← Real.rpow_natCast ((1 + R) ^ (-M)) 2, ← Real.rpow_mul hR1.le]
        push_cast; ring_nf
    _ = _ := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **The taper error with rate** (`gd-lem:taperc`(1)): `taperErr ≤ C_e(R/K₀ + R^{-M})` for `R ≥ 1`, from
`τ_R ≤ C(1+R)^{-M}` (`tauR_le_rpow`); `C_e` depends on `χ`, `C_f`, `C_g`, `a`, `M`. -/
theorem taperErr_le {χ : V → ℝ} (hχ : IsTaper χ) (Cf Cg a : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ Ce, 0 ≤ Ce ∧ ∀ R K₀ : ℝ, 1 ≤ R → 0 < K₀ → taperErr χ Cf Cg a R K₀ ≤ Ce * (R / K₀ + R ^ (-M)) := by
  set N := ((Module.finrank ℝ V : ℝ) + |a| + 2 * M + 1) / 2
  have hN : (Module.finrank ℝ V : ℝ) < 2 * N - a - 2 * M := by
    simp only [N]; linarith [le_abs_self a]
  obtain ⟨CG, -, hG⟩ := hχ.cplx.decay N
  obtain ⟨Ct, hCt, ht⟩ := tauR_le_rpow hM hN hG
  set A1 := |2 * Cg * Real.exp Cg|
  set A2 := |(Cf + 1) * tauR (angFT (cplx χ)) a (-1) / tN2 χ|
  refine ⟨A1 + A2 * Ct, by positivity, fun R K₀ hR hK₀ => ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have hq : 0 ≤ R / K₀ := by positivity
  have hp : 0 ≤ R ^ (-M) := by positivity
  have ht' : tauR (angFT (cplx χ)) a R ≤ Ct * R ^ (-M) :=
    (ht R hR0).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)) hCt)
  have h1 : 2 * Cg * Real.exp Cg * (R / K₀) ≤ A1 * (R / K₀) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hq
  have h2 : (Cf + 1) * (tauR (angFT (cplx χ)) a (-1) * tauR (angFT (cplx χ)) a R) / tN2 χ ≤
      A2 * (Ct * R ^ (-M)) := by
    calc (Cf + 1) * (tauR (angFT (cplx χ)) a (-1) * tauR (angFT (cplx χ)) a R) / tN2 χ
        = ((Cf + 1) * tauR (angFT (cplx χ)) a (-1) / tN2 χ) * tauR (angFT (cplx χ)) a R := by ring
      _ ≤ A2 * tauR (angFT (cplx χ)) a R :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (tauR_nonneg _ _ _)
      _ ≤ A2 * (Ct * R ^ (-M)) := mul_le_mul_of_nonneg_left ht' (abs_nonneg _)
  unfold taperErr
  nlinarith [abs_nonneg (2 * Cg * Real.exp Cg), mul_nonneg (abs_nonneg ((Cf + 1) * tauR (angFT (cplx χ)) a (-1) /
    tN2 χ)) hCt]

end Tau

section Lattice

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Separated sums over any index set**: `∑_{x∈A}(1+|w_x|)^{-M} ≤ C s^{-M}` if `w_x = s·q_x` with the `q_x`
distinct nonzero integer vectors (`lattice_sep_sum`). -/
theorem sep_sum_le {M : ℝ} (hM : (d : ℝ) < M) :
    ∃ C, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → ∀ {α : Type*} (A : Finset α) (q : α → (Fin d → ℤ)), Set.InjOn q A →
      (∀ x ∈ A, q x ≠ 0) → ∀ w : α → E, (∀ x ∈ A, w x = s • zE (q x)) →
        ∑ x ∈ A, (1 + ‖w x‖) ^ (-M) ≤ C * s ^ (-M) := by
  obtain ⟨C3, hC3, hsep⟩ := lattice_sep_sum hM
  refine ⟨C3, hC3, fun s hs α A q hinj hq0 w hw => ?_⟩
  have hT : (0 : Fin d → ℤ) ∉ A.image q := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro x hx h0; exact hq0 x hx h0
  calc ∑ x ∈ A, (1 + ‖w x‖) ^ (-M) = ∑ p ∈ A.image q, (1 + ‖s • zE p‖) ^ (-M) := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun x hx => by rw [hw x hx]
    _ ≤ C3 * s ^ (-M) := hsep s hs _ hT

lemma lat_eq_smul_div {L : ℝ} {R : ℕ} (hR : 0 < R) {v : Fin d → ℤ} (hv : ∀ i, (R : ℤ) ∣ v i) :
    lat L v = (2 * Real.pi * R / L) • zE (fun i => v i / (R : ℤ)) := by
  rw [lat_eq]
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, zE, zvec_apply]
  have h := Int.ediv_mul_cancel (hv i)
  have h' : (v i : ℝ) = ((v i / (R : ℤ) : ℤ) : ℝ) * R := by exact_mod_cast h.symm
  rw [h']
  ring

lemma div_inj_of_dvd {R : ℕ} (hR : 0 < R) {v w : Fin d → ℤ} (hv : ∀ i, (R : ℤ) ∣ v i)
    (hw : ∀ i, (R : ℤ) ∣ w i) (h : (fun i => v i / (R : ℤ)) = fun i => w i / (R : ℤ)) : v = w := by
  funext i
  have := congrFun h i
  rw [← Int.ediv_mul_cancel (hv i), ← Int.ediv_mul_cancel (hw i), this]

/-- **Separated lattice row sums** on `S ⊆ Rℤ^d`, `k_n = (2π/L)n`: `∑_{m≠n}(1+|k_n-k_m|)^{-M} ≤ C(2πR/L)^{-M}`
and, if `n + m ≠ 0` on `S` (a half-space), `∑_m(1+|k_n+k_m|)^{-M} ≤ C(2πR/L)^{-M}` (`gd-lem:taperc`(2) with the
Schur test over the `R`-separated set; `C` depends only on `d`, `M`). -/
theorem lat_sep_rows {M : ℝ} (hM : (d : ℝ) < M) :
    ∃ C, 0 ≤ C ∧ ∀ {L : ℝ}, 0 < L → ∀ (R : ℕ), 0 < R → ∀ S : Finset (Fin d → ℤ),
      (∀ n ∈ S, ∀ i, (R : ℤ) ∣ n i) →
      (∀ n : S, ∑ m ∈ Finset.univ.erase n, (1 + ‖lat L (n : Fin d → ℤ) - lat L (m : Fin d → ℤ)‖) ^ (-M) ≤
        C * (2 * Real.pi * R / L) ^ (-M)) ∧
      ((∀ n ∈ S, ∀ m ∈ S, n + m ≠ 0) →
        ∀ n : S, ∑ m : S, (1 + ‖lat L (n : Fin d → ℤ) + lat L (m : Fin d → ℤ)‖) ^ (-M) ≤
          C * (2 * Real.pi * R / L) ^ (-M)) := by
  obtain ⟨C, hC, hs⟩ := sep_sum_le (d := d) hM
  refine ⟨C, hC, fun {L} hL R hR S hdiv => ⟨fun n => ?_, fun hhalf n => ?_⟩⟩
  · have hd : ∀ m : S, ∀ i, (R : ℤ) ∣ ((n : Fin d → ℤ) - m) i := fun m i =>
      dvd_sub (hdiv n n.2 i) (hdiv m m.2 i)
    refine hs _ (by positivity) _ (fun m : S => fun i => ((n : Fin d → ℤ) - m) i / (R : ℤ)) ?_ ?_ _ ?_
    · intro m _ m' _ h
      have := div_inj_of_dvd hR (hd m) (hd m') h
      exact Subtype.ext (by simpa using this)
    · intro m hm h0
      have h1 := div_inj_of_dvd hR (hd m) (fun i => dvd_zero _)
        (by funext i; simpa using congrFun h0 i)
      exact (Finset.mem_erase.1 hm).1 (Subtype.ext (sub_eq_zero.1 h1).symm)
    · intro m _
      rw [← lat_sub, lat_eq_smul_div hR (hd m)]
  · have hd : ∀ m : S, ∀ i, (R : ℤ) ∣ ((n : Fin d → ℤ) + m) i := fun m i =>
      dvd_add (hdiv n n.2 i) (hdiv m m.2 i)
    refine hs _ (by positivity) _ (fun m : S => fun i => ((n : Fin d → ℤ) + m) i / (R : ℤ)) ?_ ?_ _ ?_
    · intro m _ m' _ h
      have := div_inj_of_dvd hR (hd m) (hd m') h
      exact Subtype.ext (by simpa using this)
    · intro m _ h0
      have h1 := div_inj_of_dvd hR (hd m) (fun i => dvd_zero _)
        (by funext i; simpa using congrFun h0 i)
      exact hhalf n n.2 m m.2 h1
    · intro m _
      have : lat L (n : Fin d → ℤ) + lat L (m : Fin d → ℤ) = lat L ((n : Fin d → ℤ) + (m : Fin d → ℤ)) := by
        rw [← sub_neg_eq_add, ← lat_neg, ← lat_sub, sub_neg_eq_add, add_comm]
      rw [this, lat_eq_smul_div hR (hd m)]

end Lattice

/-- **Scalar rate bookkeeping for `far-H2`**: if `0 ≤ x ≤ 1` and `e, ρ, ρ', η ∈ [0, Bx]`, then with
`e_C = e + C(1+e)ρ`, `e_P = C(1+e)ρ'`, `η' = √(1+e)η`, `δ = 2√(1+e_C)η' + η'²`:
`e_C + e_P + 2δ ≤ K x`, `K` depending only on `B, C`. -/
theorem far_rate {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ K, 0 ≤ K ∧ ∀ {x e ρ ρ' η : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ e → e ≤ B * x → 0 ≤ ρ → ρ ≤ B * x → 0 ≤ ρ' →
      ρ' ≤ B * x → 0 ≤ η → η ≤ B * x →
      let eC := e + C * (1 + e) * ρ
      let eP := C * (1 + e) * ρ'
      let η' := Real.sqrt (1 + e) * η
      let δ := 2 * Real.sqrt (1 + eC) * η' + η' ^ 2
      eC + eP + 2 * δ ≤ K * x := by
  set B1 := 1 + B
  set D := 1 + B + C * B1 * B
  refine ⟨B + 2 * C * B1 * B + 2 * (2 * D * (B1 * B) + (B1 * B) ^ 2), by positivity,
    fun {x e ρ ρ' η} hx0 hx1 he0 he hρ0 hρ hρ'0 hρ' hη0 hη => ?_⟩
  intro eC eP η' δ
  have hBx : B * x ≤ B := by nlinarith
  have he1 : 1 + e ≤ B1 := by simp only [B1]; linarith
  have hs1 : Real.sqrt (1 + e) ≤ B1 := by
    refine (Real.sqrt_le_sqrt he1).trans ?_
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hη' : η' ≤ B1 * B * x := by
    simp only [η']
    calc Real.sqrt (1 + e) * η ≤ B1 * (B * x) := mul_le_mul hs1 hη hη0 (by positivity)
      _ = _ := by ring
  have hη'0 : 0 ≤ η' := by positivity
  have heC : eC ≤ B * x + C * B1 * (B * x) := by
    simp only [eC]
    have : C * (1 + e) * ρ ≤ C * B1 * (B * x) := by
      have := mul_le_mul he1 hρ hρ0 (by positivity); nlinarith
    linarith
  have heC0 : 0 ≤ eC := by positivity
  have heCD : 1 + eC ≤ D := by
    simp only [D]; nlinarith [mul_le_mul_of_nonneg_left hBx (by positivity : (0 : ℝ) ≤ C * B1)]
  have hsD : Real.sqrt (1 + eC) ≤ D := by
    have h1 : (1 : ℝ) ≤ 1 + eC := by linarith
    refine (Real.sqrt_le_sqrt heCD).trans ?_
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have heP : eP ≤ C * B1 * (B * x) := by
    simp only [eP]
    have := mul_le_mul he1 hρ' hρ'0 (by positivity); nlinarith
  have hδ : δ ≤ (2 * D * (B1 * B) + (B1 * B) ^ 2) * x := by
    simp only [δ]
    have h1 : 2 * Real.sqrt (1 + eC) * η' ≤ 2 * D * (B1 * B * x) :=
      mul_le_mul (by linarith) hη' hη'0 (by positivity)
    have h2 : η' ^ 2 ≤ (B1 * B * x) ^ 2 := pow_le_pow_left₀ hη'0 hη' 2
    have h3 : (B1 * B * x) ^ 2 ≤ (B1 * B) ^ 2 * x := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith
  nlinarith

/-- **`log = o(x)` in affine form**: for `γ > 0`, `A log x + B ≤ γ x` for all large `x`. The step behind
"a power of `log n` times a negative power of `n` is eventually below any power of `log n`" (write
`x^p = e^{p log x}` and compare exponents). -/
theorem eventually_log_affine_le {γ : ℝ} (hγ : 0 < γ) (A B : ℝ) :
    ∀ᶠ x in Filter.atTop, A * Real.log x + B ≤ γ * x := by
  have h1 : (fun x : ℝ => A * Real.log x + B) =o[Filter.atTop] (fun x : ℝ => x) :=
    (Real.isLittleO_log_id_atTop.const_mul_left A).add (Asymptotics.isLittleO_const_id_atTop B)
  filter_upwards [h1.bound hγ, Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hx0] at hx
  exact (le_abs_self _).trans hx

end GaussianLean.Taper
