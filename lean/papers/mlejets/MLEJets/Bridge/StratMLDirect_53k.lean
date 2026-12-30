import Mathlib
import MLEJets.Bridge.CorQuadStratInfo_53i
import MLEJets.Bridge.CorQuadBStratML_53i
import MLEJets.Bridge.P1CorVerifyAPaper
import MLEJets.Bridge.P1CorVerifyAMultiIdent

/-!
# F4 closed: maximum likelihood on design (II) in case (a), directly along the stratified designs

53i stated "maximum likelihood is efficient on design (II)" (`cor:quad`(a)) in an embedding form, because the
library's `cor:verify`(a) chain (`thm:gdlan`(a) → `ass:info`, `ass:ident` → `thm:main1`(b)) is stated for designs
indexed by their sample size (`ass:design` in the index `n`). Here the chain is generalised to design sequences of
sizes `K_m → ∞` (any indexing), and applied to the stratified designs themselves.

* **`infoAss_gdlanDelta_gen_53k`**: `ass:info` from `Δ_{K_m}I_mΔ_{K_m} → Γ` for any `K_m → ∞` (generalises the
  library's `infoAss_gdlanDelta`, which has `K_m = m + k`);
* **`eventually_along_53k`**: the transfer principle — any property `Φ(n, T_n)` of the `n`-point design that holds
  eventually along **every** full design sequence of `ass:design` holds eventually along any design family `y_i` of
  sizes `n_i → ∞` with `ass:design` along `l` (subsequence + `exists_full_design_53i`);
* **`quad_two_sided_along_53k`**: the two-sided bound `c|v|²log n_i ≤ vᵀI_θθ(y_i)v ≤ C|v|²log n_i` of the boundary
  block (from `Iθ_sub_dir_unif` by transfer; constants independent of the design);
* **`ml_efficient_strat_direct_53k`**: on design (II), for every realisation, the model built on the stratified
  designs themselves (`K_m = #{cells}`, `x_m` = the stratified points, `m ≥ m₀`): `ΔIΔ → Γ`, `ass:info`, `ass:ident`
  and both clauses of `thm:main1`(b) (efficiency of maximum likelihood, nuisance fixed or maximised).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix Set Asymptotics
open scoped Topology

namespace MLEJets.Bridge.P1ScoreFamily.GenR53k

open GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.Bridge.P1ScoreFamily

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`ass:info` from the `thm:gdlan` normalisation, any sizes `K_m → ∞`.** -/
theorem infoAss_gdlanDelta_gen_53k (P : P1ScoreFamily (q + 1) N d) (hd : 0 < d) (K : ℕ → ℕ)
    (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (hKt : Tendsto K atTop atTop)
    (hγ0 : P.γ 0 = 0) (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    {cD : ℝ} (hcD : 0 < cD) {A : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosDef) (hAs : A.IsSymm)
    (hconv : ∀ a b : Fin (q + 1), Tendsto (fun n => gdlanDelta cD A (K n) (finSuccEquiv q a) *
      P.Iθ K x hx n a b * gdlanDelta cD A (K n) (finSuccEquiv q b)) atTop
        (𝓝 (gdlanGamma A (finSuccEquiv q a) (finSuccEquiv q b))))
    (Θ : Set (Fin (q + 1) → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) (q + 1) N)
    (trE2 kl₁ kl₂ : ℕ → (Fin (q + 1) → ℝ) → ℝ) :
    InfoAss (P.model K x hx Θ Dset O trE2 kl₁ kl₂) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hAd : ∀ j, 0 < A j j := fun j => hA.diag_pos
  set f := finSuccEquiv q
  have hV : 0 < volume.real (ball (0 : E) 1) := by
    show 0 < ((volume : Measure E) (ball (0 : E) 1)).toReal
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set K₀ := max (volume.real (ball (0 : E) 1)) (d * volume.real (ball (0 : E) 1))
  have hK₀ : 0 ≤ K₀ := le_max_of_le_left hV.le
  set Cθ : Fin q → ℝ := fun j => K₀ * (1 + 1 / d) / (cD * A j j / 2) with hCθ
  have hCθ0 : ∀ j, 0 ≤ Cθ j := fun j => by have := hAd j; simp only [hCθ]; positivity
  have hL : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (K n) :=
    hKt.eventually ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)
  have hDev : ∀ᶠ n : ℕ in atTop, gdlanDeltaPos cD A (K n) = gdlanDelta cD A (K n) :=
    hKt.eventually (gdlanDeltaPos_eventually cD A)
  have hJm : ∀ n a, P.Jm K n a = P.Jm (fun n => n) (K n) a := fun n a => rfl
  refine Partials19b.cor_verify_info (P.model K x hx Θ Dset O trE2 kl₁ kl₂)
    (fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0) (fun _ _ => rfl)
    (Δ' := fun n a => gdlanDeltaPos cD A (K n) (f a)) (Γ := (gdlanGamma A).submatrix f f)
    (fun n a => gdlanDeltaPos_pos hcD hAd (K n) (f a)) (fun a b => ?_) (fun a => ?_)
    ((gdlanGamma_posDef A hA hAs).submatrix f.injective)
    (C := 2 * volume.real (ball (0 : E) 1) + ∑ j, Cθ j + 1)
    (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hCθ0 j]) ?_ trivial
  · refine (hconv a b).congr' ?_
    filter_upwards [hDev] with n hn
    simp only [hn]
    rfl
  · show gdlanGamma A (f a) (f a) = 1
    rcases f a with _ | j
    · rfl
    · show A j j / √(A j j * A j j) = 1
      rw [Real.sqrt_mul_self (hAd j).le, div_self (hAd j).ne']
  · filter_upwards [hDev, hL, hKt.eventually_ge_atTop 1] with n hn hLn hn1 a
    set m := K n with hm
    have hm1 : 1 ≤ m := hn1
    have hn0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hLp : 0 < Real.log m := by linarith
    show gdlanDeltaPos cD A m (f a) ^ 2 * P.Jm K n a ≤ _
    rw [hn, hJm]
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [f, finSuccEquiv_zero, gdlanDelta]
      rw [Real.sq_sqrt (by positivity)]
      have hJ := P.Jm_le_order0 0 hγ0 m hm1
      have : 2 / (m : ℝ) * P.Jm (fun n => n) m 0 ≤ 2 * volume.real (ball (0 : E) 1) := by
        calc 2 / (m : ℝ) * P.Jm (fun n => n) m 0 ≤ 2 / m * (volume.real (ball (0 : E) 1) * m) :=
              mul_le_mul_of_nonneg_left hJ (by positivity)
          _ = 2 * volume.real (ball (0 : E) 1) := by field_simp
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hCθ0 j]
    · simp only [f, finSuccEquiv_succ, gdlanDelta]
      have hkj : 0 < cD * A j j / 2 := by have := hAd j; positivity
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have hJ := P.Jm_le_half hd j.succ (hγ j) m hm1
      have h1 : 1 / (cD * A j j / 2 * Real.log m) * P.Jm (fun n => n) m j.succ ≤ Cθ j := by
        calc 1 / (cD * A j j / 2 * Real.log m) * P.Jm (fun n => n) m j.succ
            ≤ 1 / (cD * A j j / 2 * Real.log m) * (K₀ * (1 + Real.log m / d)) :=
              mul_le_mul_of_nonneg_left hJ (by positivity)
          _ = K₀ * (1 / Real.log m + 1 / d) / (cD * A j j / 2) := by field_simp
          _ ≤ Cθ j := by
              simp only [hCθ]
              gcongr
              rw [div_le_one hLp]; exact hLn
      have h2 : Cθ j ≤ ∑ j, Cθ j := Finset.single_le_sum (fun j _ => hCθ0 j) (Finset.mem_univ j)
      linarith [hV]

end MLEJets.Bridge.P1ScoreFamily.GenR53k

namespace MLEJets.StratMLR53k

open GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.StratInfoR53i AsymptoticStats.RandomDesign

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Transfer principle**: a property of the `n`-point design that holds eventually along every full design
sequence of `ass:design` (distinct points of `D`) holds eventually along any design family `y_i` of sizes `n_i → ∞`
with `ass:design` along `l`. -/
theorem eventually_along_53k (hd : 0 < d) {D : Set E} (hDb : Bornology.IsBounded D)
    (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal)
    (Φ : ∀ n, (Fin n → E) → Prop)
    (hfull : ∀ x : ∀ n, Fin n → E, (∀ n, Function.Injective (x n)) → (∀ n i, x n i ∈ D) →
      Part1Lower.AssDesign D x → ∀ᶠ n in atTop, Φ n (x n))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n : ι → ℕ} (hn : Tendsto n l atTop)
    {y : ∀ i, Fin (n i) → E} (hy : ∀ i, Function.Injective (y i)) (hyD : ∀ i j, y i j ∈ D)
    (hfill : AssDesignAlong_53i l D n y) :
    ∀ᶠ i in l, Φ (n i) (y i) := by
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨u, hu, hbad⟩ := exists_seq_forall_of_frequently hcon
  obtain ⟨φ, hφ, hmono⟩ := strictMono_subseq_of_tendsto_atTop (hn.comp hu)
  obtain ⟨x, hx, hxD, hdes, hxy⟩ := exists_full_design_53i hd hDb hfr hvol hy hyD hfill
    (hu.comp hφ.tendsto_atTop) hmono
  have h2 : Tendsto (fun k => n (u (φ k))) atTop atTop := hmono.tendsto_atTop
  obtain ⟨k, hk⟩ := (h2.eventually (hfull x hx hxD hdes)).exists
  apply hbad (φ k)
  have e : x (n (u (φ k))) = y (u (φ k)) := hxy k
  rw [e] at hk
  exact hk

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

set_option maxHeartbeats 2000000 in
/-- **The two-sided bound of the boundary block along any design family of `ass:design`**:
`c|v|² log n_i ≤ vᵀ(I(y_i))_{ιι}v ≤ C|v|² log n_i` eventually, with constants independent of the designs
(`Iθ_sub_dir_unif` for full sequences, then `eventually_along_53k`). -/
theorem quad_two_sided_along_53k {Q : ℕ} (P : P1ScoreFamily Q N d) {p : ℕ} (ιc : Fin p → Fin Q) (hd : 0 < d)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {β : ℝ} (hDen : Part1Lower.BoundaryDensityAss d (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) β)
    (hdiff : ∀ i, Differentiable ℝ (P.sc (ιc i))) {Cg : ℝ}
    (hgrad : ∀ i ω, ‖fderiv ℝ (P.sc (ιc i)) ω‖ ≤ Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {σ : Fin p → E → ℝ} {M : ℝ} (hσm : ∀ i, Measurable (σ i)) (hσb : ∀ i ω, |σ i ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ i ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.sc (ιc i) ω - Part1Lower.dirN (σ i) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n : ι → ℕ} (hn : Tendsto n l atTop)
    {y : ∀ i, Fin (n i) → E} (hy : ∀ i, Function.Injective (y i)) (hyD : ∀ i j, y i j ∈ D)
    (hfill : AssDesignAlong_53i l D n y) :
    ∃ c > 0, ∃ C, ∀ᶠ i in l, ∀ v : Fin p → ℝ,
      c * (∑ j, v j ^ 2) * Real.log (n i) ≤ v ⬝ᵥ ((designInfo_53i P (y i) (hy i)).submatrix ιc ιc *ᵥ v) ∧
      v ⬝ᵥ ((designInfo_53i P (y i) (hy i)).submatrix ιc ιc *ᵥ v) ≤ C * (∑ j, v j ^ 2) * Real.log (n i) := by
  set A := Part1Lower.gramDir σ
  set κD : ℝ := (volume (closure D)).toReal / (2 * d * (2 * π) ^ d) with hκD
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hκ0 : 0 < κD := by positivity
  obtain ⟨lam, hlam, hlow⟩ := Part1Lower.gramDir_quad_lower hA
  set CA : ℝ := ∑ j, ∑ k, |A j k| with hCA
  have hupA : ∀ v : Fin p → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ CA * ∑ i, v i ^ 2 := fun v => by
    set S := ∑ i, v i ^ 2
    have hvj : ∀ j, |v j| ≤ √S := fun j =>
      Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j))
    have hS : √S * √S = S := Real.mul_self_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have e : v ⬝ᵥ (A *ᵥ v) = ∑ j, ∑ k, v j * A j k * v k := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e, hCA, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    calc v j * A j k * v k ≤ |v j * A j k * v k| := le_abs_self _
      _ = |A j k| * (|v j| * |v k|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |A j k| * (√S * √S) := by
          gcongr
          · exact hvj j
          · exact hvj k
      _ = |A j k| * S := by rw [hS]
  set ε := κD * lam / 2
  have hε : 0 < ε := by positivity
  let Φ : ∀ m, (Fin m → E) → Prop := fun m z => ∀ hz : Function.Injective z, ∀ v : Fin p → ℝ,
    |v ⬝ᵥ ((designInfo_53i P z hz).submatrix ιc ιc *ᵥ v) - κD * (v ⬝ᵥ (A *ᵥ v)) * Real.log m| ≤
      ε * (∑ i, v i ^ 2) * Real.log m
  have hfull : ∀ x : ∀ n, Fin n → E, (∀ n, Function.Injective (x n)) → (∀ n i, x n i ∈ D) →
      Part1Lower.AssDesign D x → ∀ᶠ m in atTop, Φ m (x m) := by
    intro x hx hxD hdes
    filter_upwards [P.Iθ_sub_dir_unif ιc hd hx hDb hfr hvol hxD hdes hDen hdiff hgrad hσm hσb hlim ε hε] with m hm
    intro hz v
    have e : designInfo_53i P (x m) hz = P.Iθ (fun n => n) x hx m := (Iθ_eq_designInfo_53i P x hx m).symm
    rw [e]
    exact hm v
  have hev := eventually_along_53k hd hDb hfr hvol Φ hfull hn hy hyD hfill
  refine ⟨κD * lam / 2, by positivity, κD * CA + κD * lam / 2, ?_⟩
  filter_upwards [hev, hn.eventually_ge_atTop 1] with i hi hi1 v
  have hL : 0 ≤ Real.log (n i) := Real.log_nonneg (by exact_mod_cast hi1)
  have hS0 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨h1, h2⟩ := abs_le.1 (hi (hy i) v)
  have hl := hlow v
  have hu := hupA v
  have hl' : κD * (lam * (∑ i, v i ^ 2)) * Real.log (n i) ≤ κD * (v ⬝ᵥ (A *ᵥ v)) * Real.log (n i) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hκ0.le) hL
  have hu' : κD * (v ⬝ᵥ (A *ᵥ v)) * Real.log (n i) ≤ κD * (CA * ∑ i, v i ^ 2) * Real.log (n i) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hκ0.le) hL
  have hεd : ε = κD * lam / 2 := rfl
  have k1 : κD * (lam * (∑ i, v i ^ 2)) * Real.log (n i) = 2 * (ε * (∑ i, v i ^ 2) * Real.log (n i)) := by
    rw [hεd]; ring
  have k2 : (κD * CA + κD * lam / 2) * (∑ i, v i ^ 2) * Real.log (n i) =
      κD * (CA * ∑ i, v i ^ 2) * Real.log (n i) + ε * (∑ i, v i ^ 2) * Real.log (n i) := by
    rw [hεd]; ring
  have k3 : κD * lam / 2 * (∑ i, v i ^ 2) * Real.log (n i) = ε * (∑ i, v i ^ 2) * Real.log (n i) := by
    rw [hεd]
  constructor
  · rw [k3]; linarith
  · rw [k2]; linarith

set_option maxHeartbeats 8000000 in
/-- **`cor:quad`(a), design (II): maximum likelihood is efficient, directly on the stratified designs** (every
realisation `T` of the stratified points, cell sizes `h_m → 0`): for `m ≥ m₀` every cell set is nonempty, and on the
model built on the stratified designs themselves (`K_m = #{cells ⊆ D}` points, `x_m` = the stratified points,
`m ↦ T_{m+m₀}`), with the family `P` of `ass:L` in the coordinates `τ`, `θ₁, …, θ_q` (the hypotheses of the
library's `cor_verify_a_paper`): `Δ_{K_m}I_mΔ_{K_m} → Γ`, `ass:info`, `ass:ident` and both clauses of `thm:main1`(b)
— every maximiser selection, nuisance fixed or maximised, satisfies `Δ⁻¹(ϑ̂ - ϑ₀) = Γ⁻¹Z + o_P(1)`, expands and
attains the minimax bound. No embedding into a sample-size-indexed sequence. -/
theorem ml_efficient_strat_direct_53k (P : P1ScoreLocal' (q + 1) N d) {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {D : Set E} {lo hi : Fin (q + 1) → ℝ} (hbox : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal)
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0)
    (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {Cω ρ1 : ℝ} (hCω : 0 ≤ Cω) (hℓd : ∀ ω, ρ1 ≤ ‖ω‖ → DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) ω)
    (hℓb : ∀ ω, ρ1 ≤ ‖ω‖ → ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ Cω / (1 + ‖ω‖))
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (G : (Fin q → ℝ) → E → ℝ) (hfac : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω = ϑ 0 + G (Fin.tail ϑ) ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m) (T : ℕ → (Fin d → ℤ) → E)
    (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j) :
    ∃ m₀ : ℕ, (∀ m, 1 ≤ (stratCells_53i D (h (m + m₀))).ncard) ∧
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
    let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
    let hx : ∀ m, Function.Injective (x m) := fun m =>
      stratInj_53i hDb (fun m => hhpos (m + m₀)) (fun m => hT (m + m₀)) m
    let M := P1ScoreFamily.model Pe K x hx (Icc lo hi) D (P1ScoreFamily.fieldO Pe K x hx D)
      (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
    let cD := 2 * ((volume (closure D)).toReal / (2 * d * (2 * π) ^ d))
    (∀ a b : Fin (q + 1), Tendsto (fun m => gdlanDelta cD (Part1Lower.gramDir σ) (K m) (finSuccEquiv q a) *
          Pe.Iθ K x hx m a b * gdlanDelta cD (Part1Lower.gramDir σ) (K m) (finSuccEquiv q b)) atTop
        (𝓝 (gdlanGamma (Part1Lower.gramDir σ) (finSuccEquiv q a) (finSuccEquiv q b)))) ∧
    InfoAss M ∧ IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  have := MLEJets.PolarR53e.nontrivial_freq_53e hd
  obtain ⟨hn, -⟩ := tendsto_n_strat_53i hd hDb hfr hvol hh
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hn.eventually_ge_atTop 1)
  refine ⟨m₀, fun m => hm₀ _ (Nat.le_add_left _ _), ?_⟩
  intro Pe K x hx M cD
  have hh' : Tendsto (fun m => h (m + m₀)) atTop (𝓝[>] 0) := hh.comp (tendsto_add_atTop_nat m₀)
  have hhpos' : ∀ m, 0 < h (m + m₀) := fun m => hhpos _
  have hT' : ∀ m j, cube (h (m + m₀)) j ⊆ D → T (m + m₀) j ∈ cube (h (m + m₀)) j := fun m => hT _
  have hKt : Tendsto K atTop atTop := hn.comp (tendsto_add_atTop_nat m₀)
  have hK1 : ∀ m, 1 ≤ K m := fun m => hm₀ _ (Nat.le_add_left _ _)
  have hxD : ∀ m k, x m k ∈ D := fun m k =>
    stratDesign_mem_53i (stratCells_finite_53i hDb (hhpos _)) (hT _) k
  have hΘc : IsCompact (Icc lo hi) := isCompact_Icc
  have hΘcv : Convex ℝ (Icc lo hi) := convex_Icc lo hi
  have hΘ : Icc lo hi ∈ 𝓝 P.θ0 := box_nhds hbox
  have hΘproj : ∀ ϑ ∈ Icc lo hi, P.θ0 + P1ScoreFamily.bdir P.θ0 ϑ ∈ Icc lo hi :=
    fun ϑ hϑ => box_proj (box_mem hbox) hϑ
  have hslow := hslow_of_gradLog hCω hℓd hℓb
  have hscale : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω =
      (ϑ 0 - P.θ0 0) + P.ℓ (P.θ0 + P1ScoreFamily.bdir P.θ0 ϑ) P.η0 ω := fun ϑ hϑ ω =>
    hscale_of_factor (ℓ := fun ϑ => P.ℓ ϑ P.η0 ω) (fun t => G t ω) (fun ϑ hϑ => hfac ϑ hϑ ω) hΘproj ϑ hϑ
  set Dr := P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hsc : ∀ a ω, Pe.sc a ω = P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := P1ScoreLocal'.ret_sc_q P Dr hR
  have hscf : ∀ a, Pe.sc a = fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1) := fun a => funext (hsc a)
  have hℓ : ∀ ω, Pe.ℓ Pe.θ0 Pe.η0 ω = P.ℓ P.θ0 P.η0 ω := P1ScoreLocal'.ret_ℓ_truth_q P Dr hR
  have hγ0' : Pe.γ 0 = 0 := hγ0
  have hγ' : ∀ j : Fin q, Pe.γ j.succ = (d : ℝ) / 2 := hγ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hcD : 0 < cD := by positivity
  -- `ΔIΔ → Γ` along the stratified designs
  have hconv0 := info_strat_53i Pe hd hDb hfr hvol (fun ω => (hsc 0 ω).trans (hu ω)) hγ0' hγ'
    (fun j => by rw [hscf]; exact hdiff j) (Cg := Cg) (fun j ω => by rw [hscf]; exact hgrad j ω) hσm hσb
    (fun η hη => by simpa only [hsc] using hlim η hη) hA
    (fun R' hR' ε hε => by simpa only [hℓ] using hslow R' hR' ε hε) hh' hhpos' (fun m => T (m + m₀)) hT'
  have hconv : ∀ a b : Fin (q + 1), Tendsto (fun m => gdlanDelta cD (Part1Lower.gramDir σ) (K m)
      (finSuccEquiv q a) * Pe.Iθ K x hx m a b * gdlanDelta cD (Part1Lower.gramDir σ) (K m) (finSuccEquiv q b))
      atTop (𝓝 (gdlanGamma (Part1Lower.gramDir σ) (finSuccEquiv q a) (finSuccEquiv q b))) := by
    intro a b
    refine (hconv0 a b).congr fun m => ?_
    rw [Iθ_eq_designInfo_53i]
  have hinfo : InfoAss M :=
    P1ScoreFamily.GenR53k.infoAss_gdlanDelta_gen_53k Pe hd K x hx hKt hγ0' hγ' hcD hA
      (Part1Lower.gramDir_symm σ) hconv _ D _ _ _ _
  -- `ass:ident`
  have hs2 : 2 * (Pe.s / 2) = Pe.s := by ring
  have hDen : Part1Lower.BoundaryDensityAss d (fun ω => Real.exp (Pe.ℓ Pe.θ0 Pe.η0 ω)) (Pe.s / 2) :=
    ⟨by rw [hs2]; exact Pe.s_gt,
      ⟨Pe.c0, Pe.C0, Pe.c0_pos, fun ω => ⟨by rw [hs2]; exact Pe.lo ω, by rw [hs2]; exact Pe.hi ω⟩⟩,
      fun R' hR' ε hε => by simpa only [hℓ] using hslow R' hR' ε hε⟩
  obtain ⟨clo, hclo, Cup, hquad⟩ := quad_two_sided_along_53k Pe Fin.succ hd hDb hfr hvol hDen
    (fun j => by rw [hscf]; exact hdiff j) (Cg := Cg) (fun j ω => by rw [hscf]; exact hgrad j ω) hσm hσb
    (fun η hη => by simpa only [hsc] using hlim η hη) hA hKt hx hxD
    (assDesignAlong_strat_53i hd hDb hfr hvol hh' (fun m => T (m + m₀)) hT')
  have hquad' : ∀ᶠ m in atTop, ∀ w : Fin q → ℝ,
      clo * (∑ i, w i ^ 2) * Real.log (K m) ≤
        w ⬝ᵥ ((Pe.Iθ K x hx m).submatrix Fin.succ Fin.succ *ᵥ w) ∧
      w ⬝ᵥ ((Pe.Iθ K x hx m).submatrix Fin.succ Fin.succ *ᵥ w) ≤ Cup * (∑ i, w i ^ 2) * Real.log (K m) := by
    filter_upwards [hquad] with m hm w
    rw [Iθ_eq_designInfo_53i]; exact hm w
  have hΘW : ∀ ϑ ∈ Icc lo hi, ϑ ∈ Dr.W := fun ϑ hϑ => by
    obtain ⟨ε, hε, hW⟩ := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
    exact hW ϑ hϑ ϑ (by simpa using hε)
  have hη0R : P.η0 ∈ P.toLocal.HR R := ⟨P.η0_mem, mem_ball_self hR⟩
  obtain ⟨Tb, hT0, hTb⟩ := P1ScoreLocal'.coord_bound_of_compact_q hΘc P.θ0
  have hscaleE : ∀ ϑ ∈ Icc lo hi, ∀ ω, Pe.ℓ ϑ Pe.η0 ω =
      (ϑ 0 - Pe.θ0 0) + Pe.ℓ (Pe.θ0 + P1ScoreFamily.bdir Pe.θ0 ϑ) Pe.η0 ω := by
    intro ϑ hϑ ω
    show Dr.ℓe R ϑ P.η0 ω = (ϑ 0 - P.θ0 0) + Dr.ℓe R (P.θ0 + P1ScoreFamily.bdir P.θ0 ϑ) P.η0 ω
    rw [Dr.ℓe_eq R hR (hΘW ϑ hϑ) hη0R, Dr.ℓe_eq R hR (hΘW _ (hΘproj ϑ hϑ)) hη0R]
    exact hscale ϑ hϑ ω
  have hid : IdentAss M H :=
    Pe.identAss_multi hd K x hx hDb hxD hK1 (tendsto_natCast_atTop_atTop.comp hKt)
      (fun ω => (hsc 0 ω).trans (hu ω)) hγ' hclo hquad' hT0 (fun ϑ hϑ => hΘW _ (hΘproj ϑ hϑ)) hscaleE hTb D
      _ _ _ (fun h hh => ⟨hH hh, hHR hh⟩) hHc hHv hη₀ hint
  have hγd : ∀ a : Fin (q + 1), 2 * P.γ a ≤ d := fun a => by
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [hγ0, mul_zero]; exact Nat.cast_nonneg d
    · rw [hγ j]; linarith
  have hml := genmle_paper_F5 P hR (K := K) (x := x) hx (Dset := D) hΘc hΘcv hΘU hΘ hC2 hDb hxD hK1 hKt hγd
    hinfo hid hH hHR hηs
  exact ⟨hconv, hinfo, hid, hml.1⟩

end MLEJets.StratMLR53k
