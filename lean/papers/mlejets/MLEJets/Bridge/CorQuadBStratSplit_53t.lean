import Mathlib
import MLEJets.Bridge.VClauseInterior_53t
import MLEJets.Bridge.CorQuadBStratLower_53i
import MLEJets.Bridge.P1CorVerifyDInfo51r

/-!
# `cor:quad`(b), design (II): the exact order and `ass:info` without `ass:nlglobal`

Paper, proof of `prop:quad`(c): "for design (II), `I^eff_n(θ_j)V_j ≥ c(n/N^d)^{1-2γ_j/d}`, and the maximum
likelihood estimator attains `I^eff_n` under Assumption `ass:nlglobal`"; `ass:info` (hence the lower bound) comes from
`prop:quorders` (known smoothness, first part of `ass:quasi`); `cor:verify`(d): "`ass:info` holds [under
`ass:ellip`, `ass:scorebounds`, `ass:nlnondeg`], and `ass:ident` holds under … `ass:nlglobal`".

`cor_quad_b_strat_d_53i` proved the lower bound, the upper bound, `InfoAss`, `IdentAss` and ML together, all under
`ass:nlglobal`. It is split here into:

* **`cor_quad_b_strat_pre_gen_53t`** (preamble of (b) only, any shift `m₀` after which every design has a cell):
  lower and upper bounds `c(n/N^d)^{1-2γ_j/d} ≤ I^eff_n(θ_b)V_j ≤ C(n/N^d)^{1-2γ_j/d}` eventually, and `InfoAss`, for
  every realisation. `InfoAss` comes from `cor_verify_d_info_paper_51r` (`hfill` from `strat_quasi_53i`, `SlowVar`
  from `hfd`/`hlog` via `slowVar_of_logGrad_53t`). `V` is any sequence with `V ∼ K_V N^{-(d-2γ_j)}`, `K_V > 0`.
* **`cor_quad_b_strat_ml_gen_53t`** (adds `C²`, `ass:nlglobal` and the `H` data): `IdentAss` and maximum likelihood
  (`thm:main1`(b)) for the **same** model (same `m₀`), from `cor_verify_d_paper`.
* **`cor_quad_b_strat_pre_53t`**, **`cor_quad_b_strat_ml_53t`**: the same with the canonical shift
  `m₀ = stratM0_53t D h` and, for the preamble part, the paper's `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}` under the Theorem-3
  hypotheses (`V_clause_interior_paper_53t`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix Set Asymptotics
open scoped Topology

namespace MLEJets.CorQuadR53t

open GaussianLean MLEJets.Bridge AsymptoticStats.RandomDesign GaussianLean.Skeleton.LK MLEJets.StratInfoR53i
open GaussianLean.ContPathR52s MLEJets.ContPathBridgeR52y MLEJets.ContPathBridgeR53b MLEJets.PolarR53e

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- The first part of `ass:quasi` for the shifted stratified designs, on a ball inside `D°`. -/
lemma strat_fill_shift_53t (hd : 0 < d) {D : Set E} (hDb : Bornology.IsBounded D)
    (hfr : volume (frontier D) = 0) (hvol : 0 < (volume (closure D)).toReal)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m) (T : ℕ → (Fin d → ℤ) → E)
    (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j) (m₀ : ℕ) :
    ∃ K₂ : Set E, (interior K₂).Nonempty ∧ ∃ Cf : ℝ, ∀ᶠ m in atTop, ∀ y ∈ K₂, ∃ i,
      dist (stratDesign_53i D (h (m + m₀)) (T (m + m₀)) i) y ≤
        Cf * (((stratCells_53i D (h (m + m₀))).ncard : ℕ) : ℝ) ^ (-(1 / (d : ℝ))) := by
  have hh' : Tendsto (fun m => h (m + m₀)) atTop (𝓝[>] 0) := hh.comp (tendsto_add_atTop_nat m₀)
  obtain ⟨c, r, hr, hball⟩ := exists_ball_interior_53i hfr hvol
  obtain ⟨Cf, hCf⟩ := strat_quasi_53i hd hDb hfr hvol (isCompact_closedBall c r) hball hh'
    (fun _ => hhpos _) (fun m => T (m + m₀)) (fun _ => hT _)
  have hK₂ : (interior (closedBall c r)).Nonempty :=
    ⟨c, interior_mono ball_subset_closedBall (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr)⟩
  exact ⟨closedBall c r, hK₂, Cf, hCf⟩

set_option maxHeartbeats 8000000 in
/-- **`cor:quad`(b), design (II), preamble of (b) only** (no `ass:nlglobal`, no `C²`, no `H`): for any shift `m₀`
after which every design has a cell, every realisation, a coordinate `θ_b` of order `γ_b = γ_j < d/2` and any `V`
with `V ∼ K_V N^{-(d-2γ_j)}`, `K_V > 0`: `c(n/N^d)^{1-2γ_j/d} ≤ I^eff_n(θ_b)V_j ≤ C(n/N^d)^{1-2γ_j/d}` eventually,
and `ass:info`. -/
theorem cor_quad_b_strat_pre_gen_53t (P : P1ScoreLocal' q N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hd : 1 ≤ d)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m) (T : ℕ → (Fin d → ℤ) → E)
    (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j)
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP (P.γ b + 1) ω)
    (hfd : Differentiable ℝ fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) {Cl : ℝ}
    (hlog : ∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (Real.exp (P.ℓ P.θ0 P.η0 ξ))) ω
      (EuclideanSpace.single k 1)| ≤ Cl / (1 + ‖ω‖))
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {aN γj KV : ℝ} (hj : γj < d / 2) (hKV : 0 < KV) {V : ℕ → ℝ}
    (hV : V ~[atTop] fun m => KV * (h m ^ (-aN)) ^ (-((d : ℝ) - 2 * γj)))
    (b : Fin q) (hγb : P.γ b = γj)
    (m₀ : ℕ) (hK1 : ∀ m, 1 ≤ (stratCells_53i D (h (m + m₀))).ncard) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
    let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
    let hx : ∀ m, Function.Injective (x m) := fun _ =>
      stratDesign_injective_53i (stratCells_finite_53i hDb (hhpos _)) (hhpos _) (hT _)
    let M := P1ScoreFamily.model Pe K x hx Θ D (P1ScoreFamily.fieldO Pe K x hx D)
      (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
    (∃ c > (0 : ℝ), ∀ᶠ m in atTop,
      c * ((K m : ℝ) / (h (m + m₀) ^ (-aN)) ^ (d : ℝ)) ^ (1 - 2 * γj / d) ≤ 1 / (M.I m)⁻¹ b b * V (m + m₀)) ∧
    (∃ C : ℝ, ∀ᶠ m in atTop,
      1 / (M.I m)⁻¹ b b * V (m + m₀) ≤ C * ((K m : ℝ) / (h (m + m₀) ^ (-aN)) ^ (d : ℝ)) ^ (1 - 2 * γj / d)) ∧
    InfoAss M := by
  intro Pe K x hx M
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  -- `ass:info`, from the preamble of (b) only
  have hKt : Tendsto K atTop atTop :=
    (tendsto_n_strat_53i hd0 hDb hfr hvol hh).1.comp (tendsto_add_atTop_nat m₀)
  have hxD : ∀ m k, x m k ∈ D := fun m k =>
    stratDesign_mem_53i (stratCells_finite_53i hDb (hhpos _)) (hT _) k
  obtain ⟨K₂, hK₂, Cf, hCf⟩ := strat_fill_shift_53t hd0 hDb hfr hvol hh hhpos T hT m₀
  have hslow := slowVar_of_logGrad_53t hfd hlog
  have hinfo : InfoAss M := P.cor_verify_d_info_paper_51r hR hΘc hΘcv hΘU hΘ hd hx hKt hDb hxD hK₂ hCf hγd
    hslow hdiff hgrad hbl hgr D _ _ _ _
  obtain ⟨⟨c₁, hc₁, hdiag⟩, ⟨c₂, hc₂, heig⟩, -⟩ := id hinfo
  have hΓ : ∀ m, M.E.Γ m M.E.η₀ = diagonal (M.Δ m) * M.I m * diagonal (M.Δ m) := fun m =>
    Pe.info_scale K x hx (Pe.Δn K x hx) m Pe.η0
  set B1 := (volume (ball (0 : E) 1)).toReal
  have hB1 : 0 < B1 := by
    have := MLEJets.PolarR53e.nontrivial_freq_53e hd0
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hJpos : ∀ m a, 0 < M.Jm m a := fun m a => by
    have hJ := Jm_ge_53i Pe hd0 a (Pe.γ_nonneg a) K m (hK1 m)
    have hK0 : (0 : ℝ) < (K m : ℝ) := by exact_mod_cast hK1 m
    exact lt_of_lt_of_le (by positivity) hJ
  -- `V ∼ K_V N^{-(d-2γ_j)}` along the shifted index
  have hh' : Tendsto (fun m => h (m + m₀)) atTop (𝓝[>] 0) := hh.comp (tendsto_add_atTop_nat m₀)
  have hV' : (fun m => V (m + m₀)) ~[atTop] fun m => KV * (h (m + m₀) ^ (-aN)) ^ (-((d : ℝ) - 2 * γj)) :=
    hV.comp_tendsto (tendsto_add_atTop_nat m₀)
  have hf : ∀ᶠ m in atTop, 0 < (h (m + m₀) ^ (-aN)) ^ (-((d : ℝ) - 2 * γj)) := by
    filter_upwards [hh' self_mem_nhdsWithin] with m hm
    exact rpow_pos_of_pos (rpow_pos_of_pos hm _) _
  have hVb := MLEJets.Quad.bounds_of_isEquivalent hKV hf hV'
  refine ⟨?_, ?_, hinfo⟩
  swap
  · -- the upper bound: `I^eff ≤ I_{bb} ≤ C J_b ≤ C' n^{1-2γ_j/d}`
    obtain ⟨CI, hCI, hIle⟩ := Pe.Iθ_diag_le_Jm hd0 hDb hx hxD
    have hγbj : Pe.γ b < (d : ℝ) / 2 := by rw [show Pe.γ b = γj from hγb]; exact hj
    obtain ⟨CJ, hCJ⟩ := Jm_le_53i Pe hd0 b (Pe.γ_nonneg b) hγbj
    refine ⟨CI * max CJ 0 * (2 * KV), ?_⟩
    filter_upwards [hdiag, heig, hVb, hh' self_mem_nhdsWithin] with m hdm heigm hVm hhm
    have hIpos : ∀ a, 0 < M.I m a a := fun a => lt_of_lt_of_le (mul_pos hc₁ (hJpos m a)) (hdm a)
    have hsym : (M.I m).IsHermitian := by
      have hs := Pe.Iθ_isSymm K x hx m
      ext i k
      rw [Matrix.conjTranspose_apply, star_trivial]
      exact congrFun (congrFun hs i) k
    have hPD : (M.I m).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun v hv => ?_
      have heig' := heigm (fun a => v a * √(M.I m a a))
      rw [hΓ m, quad_diag_53i] at heig'
      have e1 : (fun a => M.Δ m a * (v a * √(M.I m a a))) = v := funext fun a => by
        have : √(M.I m a a) ≠ 0 := (Real.sqrt_pos.2 (hIpos a)).ne'
        show 1 / √(M.I m a a) * (v a * √(M.I m a a)) = v a
        field_simp
      rw [e1] at heig'
      obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hv (funext hcon)
      have hpos : 0 < (fun a => v a * √(M.I m a a)) ⬝ᵥ (fun a => v a * √(M.I m a a)) := by
        simp only [dotProduct]
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ => mul_self_nonneg (v i * √(M.I m i i)))
          (Finset.mem_univ a))
        have hw : v a * √(M.I m a a) ≠ 0 := mul_ne_zero ha (Real.sqrt_pos.2 (hIpos a)).ne'
        exact mul_self_pos.2 hw
      have : 0 < quad (M.I m) v := lt_of_lt_of_le (mul_pos hc₂ hpos) heig'
      simpa [quad, star_trivial] using this
    have h1 := MLEJets.Bridge.PosDef.one_le_diag_mul_inv_diag hPD b
    have hinvpos : 0 < (M.I m)⁻¹ b b := by
      have := hPD.inv.diag_pos (i := b)
      simpa using this
    have hEffle : 1 / (M.I m)⁻¹ b b ≤ M.I m b b := by
      rw [div_le_iff₀ hinvpos]; linarith
    have hK0 : (0 : ℝ) < (K m : ℝ) := by exact_mod_cast hK1 m
    have hN : 0 < h (m + m₀) ^ (-aN) := rpow_pos_of_pos hhm _
    have hJb := hCJ K m (hK1 m)
    rw [show Pe.γ b = γj from hγb] at hJb
    have hIb : M.I m b b ≤ CI * max CJ 0 * (K m : ℝ) ^ (1 - 2 * γj / d) := by
      have h2 := hIle m (hK1 m) b
      have h3 : M.Jm m b ≤ max CJ 0 * (K m : ℝ) ^ (1 - 2 * γj / d) :=
        hJb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      calc M.I m b b ≤ CI * M.Jm m b := h2
        _ ≤ CI * (max CJ 0 * (K m : ℝ) ^ (1 - 2 * γj / d)) := mul_le_mul_of_nonneg_left h3 hCI.le
        _ = _ := by ring
    have hV0 : 0 ≤ V (m + m₀) := le_trans (by positivity) hVm.1
    exact MLEJets.Quad.quad_c_upper hK0 hN hdR hV0 (by positivity) (hEffle.trans hIb) hVm.2
  set cJ := (2 : ℝ) ^ (-(2 * γj)) * B1
  refine ⟨c₂ * (c₁ * cJ) * (KV / 2), by positivity, ?_⟩
  filter_upwards [hdiag, heig, hVb, hh' self_mem_nhdsWithin] with m hdm heigm hVm hhm
  have hIpos : ∀ a, 0 < M.I m a a := fun a => lt_of_lt_of_le (mul_pos hc₁ (hJpos m a)) (hdm a)
  have heig' : ∀ v : Fin q → ℝ, c₂ * (v ⬝ᵥ v) ≤
      quad (diagonal (fun a => 1 / √(M.I m a a)) * M.I m * diagonal (fun a => 1 / √(M.I m a a))) v := by
    intro v
    have := heigm v
    rw [hΓ m] at this
    exact this
  have hEff := effInfo_ge_53i hIpos hc₂ heig' b
  have hJb := Jm_ge_53i Pe hd0 b (Pe.γ_nonneg b) K m (hK1 m)
  have hγb' : Pe.γ b = γj := hγb
  rw [hγb'] at hJb
  have hn0 : (0 : ℝ) < (K m : ℝ) := by exact_mod_cast hK1 m
  have hN : 0 < h (m + m₀) ^ (-aN) := rpow_pos_of_pos hhm _
  have hIeff : c₂ * (c₁ * cJ) * (K m : ℝ) ^ (1 - 2 * γj / d) ≤ 1 / (M.I m)⁻¹ b b := by
    have h1 : c₁ * (cJ * (K m : ℝ) ^ (1 - 2 * γj / d)) ≤ M.I m b b :=
      le_trans (mul_le_mul_of_nonneg_left hJb hc₁.le) (hdm b)
    calc c₂ * (c₁ * cJ) * (K m : ℝ) ^ (1 - 2 * γj / d) = c₂ * (c₁ * (cJ * (K m : ℝ) ^ (1 - 2 * γj / d))) := by
          ring
      _ ≤ c₂ * M.I m b b := mul_le_mul_of_nonneg_left h1 hc₂.le
      _ ≤ _ := hEff
  have hI0 : 0 ≤ 1 / (M.I m)⁻¹ b b := le_trans (by positivity) hIeff
  exact MLEJets.Quad.quad_c_lower hn0 hN hdR (by positivity) hI0 hIeff hVm.1

set_option maxHeartbeats 4000000 in
/-- **`cor:quad`(b), design (II), the `ass:nlglobal` part**: for the same shifted model as
`cor_quad_b_strat_pre_gen_53t` (any `m₀` after which every design has a cell), under in addition `C²`,
`ass:nlglobal` (`hLd, hLb, hSd, hSb, hglob`) and the `H` data of `ass:ident`: `ass:ident` and the efficiency of
maximum likelihood (`thm:main1`(b)), every realisation. -/
theorem cor_quad_b_strat_ml_gen_53t (P : P1ScoreLocal' q N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hC2 : P.ScoreC2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m) (T : ℕ → (Fin d → ℤ) → E)
    (hT : ∀ m j, cube (h m) j ⊆ D → T m j ∈ cube (h m) j)
    (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b,
      cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ v : Fin q → ℝ,
      lam * ∑ b, v b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, v b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {AL : ℝ} (hAL : 0 ≤ AL)
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLb : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → ‖Lω θ ω‖ ≤ AL * GaussianLean.R1.wP 1 ω)
    (Sω : (Fin q → ℝ) → Fin q → E → (E →L[ℝ] ℝ))
    (hSd : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
      HasFDerivAt (fun ω' : E => P.Dℓ θ P.η0 ω' (Pi.single a 1)) (Sω θ a ω) ω)
    (hSb : ∀ θ ∈ Θ, ∀ a, ∀ ω : E, ω ≠ 0 →
      ‖Sω θ a ω‖ ≤ AL * (GaussianLean.R1.wP (P.γ a) ω * GaussianLean.R1.wP 1 ω))
    (hglob : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
      c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', GaussianLean.R1.wP (P.γ a) ω ^ 2) - C ≤
        ∫ ω in closedBall (0 : E) K', (Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1) ^ 2)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {H : Set N}
    (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hint : (intrinsicInterior ℝ H).Nonempty) {ηs : N} (hηs : ηs ∈ H)
    (m₀ : ℕ) (hK1 : ∀ m, 1 ≤ (stratCells_53i D (h (m + m₀))).ncard) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)).extend R hR
    let K : ℕ → ℕ := fun m => (stratCells_53i D (h (m + m₀))).ncard
    let x : ∀ m, Fin (K m) → E := fun m => stratDesign_53i D (h (m + m₀)) (T (m + m₀))
    let hx : ∀ m, Function.Injective (x m) := fun _ =>
      stratDesign_injective_53i (stratCells_finite_53i hDb (hhpos _)) (hhpos _) (hT _)
    let M := P1ScoreFamily.model Pe K x hx Θ D (P1ScoreFamily.fieldO Pe K x hx D)
      (P1ScoreFamily.trG Pe K x hx) (P1ScoreFamily.klG Pe K x hx) (P1ScoreFamily.klM' Pe K x hx)
    IdentAss M H ∧
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  intro Pe K x hx M
  have hd0 : 0 < d := hd
  have hKt : Tendsto K atTop atTop :=
    (tendsto_n_strat_53i hd0 hDb hfr hvol hh).1.comp (tendsto_add_atTop_nat m₀)
  obtain ⟨K₂, hK₂, Cf, hCf⟩ := strat_fill_shift_53t hd0 hDb hfr hvol hh hhpos T hT m₀
  obtain ⟨-, hid, hml, -⟩ := P.cor_verify_d_paper hR hΘc hΘcv hΘU hΘ hd hC2 (K := K) (x := x) hx
    hK1 hKt hDb
    (fun m k => stratDesign_mem_53i (stratCells_finite_53i hDb (hhpos _)) (hT _) k) hK₂ hCf hγd hdiff hgrad
    hbl hgr Lω hAL hLd hLb Sω hSd hSb hglob hH hHR hHc hHv hη₀ hint hηs
  exact ⟨hid, hml⟩

end MLEJets.CorQuadR53t
