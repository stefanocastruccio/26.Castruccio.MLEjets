import MLEJets.Bridge.P3PcLocalS
import MLEJets.Bridge.P3L2NuisLink

/-!
# `lem:pc-local`: (E) on the growing balls `𝒰_h = {|u| ≤ T_h}`

Paper: `supp/part3.tex`, `lem:pc-local`; (E) of `supp/tool_lik.tex` (`sec:lk-hyp`) on `𝒰ₙ × H` with `𝒰ₙ = 𝒰_h`.

`P3_lem_pc_local_paper` and `P3_lem_pc_local_S` give (E) through `Local`, i.e. on every fixed ball `{|u| ≤ T}`. The
lemma states it on `𝒰_h = {|u| ≤ T_h}`, `T_h = min{(max_aΔ_aa)^{-1/2}, log(1/h)} → ∞`. The (V2) bounds hold at every
`u` whose parameter stays in `Θ'` (resp. in `Θ'ₙ` with `|Δ_ββu_β|log(1/h) ≤ 1`), and on `𝒰_h`:
`|Δ_aau_a| ≤ (max_bΔ_bb)·T_h ≤ (max_bΔ_bb)^{1/2} → 0` and `|Δ_ββu_β|log(1/h) ≤ Δ_ββlog²(1/h) → 0`.

* `abs_mul_le_of_norm_le_Th`: `|Δ_aau_a| ≤ ε` on `{‖u‖ ≤ T}` for `T ≤ (max_bΔ_bb)^{-1/2}`, `max_bΔ_bb ≤ ε²`.
* `P3FoldModelAB.sub_Uc_of_small`, `centModel_sub_of_small`: the (V2) sets contain `𝒰_h` for large `n`.
* `P3FoldModelAB.P3_lem_pc_local_paper_E`: known smoothness, all of `P3_lem_pc_local_paper` plus (E) on `𝒰_h × {η₀}`.
* `P3_lem_pc_local_S_E`: E–G case, all of `P3_lem_pc_local_S` plus (E) on `𝒰_h × {η₀}`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.Poisson
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.TaperGrid MLEJets.Partials19b

set_option linter.unusedSectionVars false

/-- On `{‖u‖ ≤ T}` with `T ≤ (max_bΔ_b)^{-1/2}` and `max_bΔ_b ≤ ε²` (`Δ > 0`): `|Δ_au_a| ≤ ε`. -/
lemma abs_mul_le_of_norm_le_Th {q : ℕ} {Δ : Fin q → ℝ} (hΔp : ∀ a, 0 < Δ a) {ε T : ℝ} (hε : 0 ≤ ε)
    (hΔε : ∀ a, Δ a ≤ ε ^ 2) (hT : T ≤ (⨆ a, Δ a) ^ (-(1 : ℝ) / 2)) {u : Fin q → ℝ} (hu : ‖u‖ ≤ T)
    (a : Fin q) : |Δ a * u a| ≤ ε := by
  haveI : Nonempty (Fin q) := ⟨a⟩
  set s := ⨆ b, Δ b
  have hΔs : Δ a ≤ s := le_ciSup (Set.finite_range _).bddAbove a
  have hs0 : 0 < s := (hΔp a).trans_le hΔs
  have hsε : s ≤ ε ^ 2 := ciSup_le hΔε
  have hua : |u a| ≤ ‖u‖ := by have := norm_le_pi_norm u a; rwa [Real.norm_eq_abs] at this
  have key : s * s ^ (-(1 : ℝ) / 2) = √s := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hs0.le (by norm_num)]; norm_num
  rw [abs_mul, abs_of_pos (hΔp a)]
  calc Δ a * |u a| ≤ s * ‖u‖ := mul_le_mul hΔs hua (abs_nonneg _) hs0.le
    _ ≤ s * s ^ (-(1 : ℝ) / 2) := mul_le_mul_of_nonneg_left (hu.trans hT) hs0.le
    _ = √s := key
    _ ≤ √(ε ^ 2) := Real.sqrt_le_sqrt hsε
    _ = ε := Real.sqrt_sq hε

/-- Eventual form: `Δₙ → 0` (`Δ > 0`) and `Tₙ ≤ (max_bΔₙ_b)^{-1/2}` give, for every `ε > 0`, `|Δₙ_au_a| ≤ ε` on
`{‖u‖ ≤ Tₙ}` for large `n`. -/
lemma eventually_abs_mul_le_of_Th {q : ℕ} {Δ : ℕ → Fin q → ℝ} (hΔp : ∀ n a, 0 < Δ n a)
    (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, Δ n a ≤ ε) {T : ℕ → ℝ}
    (hT : ∀ n, T n ≤ (⨆ a, Δ n a) ^ (-(1 : ℝ) / 2)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T n → ∀ a, |Δ n a * u a| ≤ ε := by
  filter_upwards [eventually_all.2 fun a => hΔ a (ε ^ 2) (by positivity)] with n hn u hu a
  exact abs_mul_le_of_norm_le_Th (hΔp n) hε.le hn (hT n) hu a

/-- The sup norm of `u.ofLp` is at most the Euclidean norm of `u`. -/
lemma norm_ofLp_le {q : ℕ} (u : P3Vec q) : ‖(WithLp.ofLp u : Fin q → ℝ)‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i => PiLp.norm_apply_le u i

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Known smoothness -/

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

/-- The (V2) set `Uₙ = {u : (ϑ₀+Δₙu, η₀) ∈ Θ'}` contains `Sₙ` for large `n` when `Δₙu` is uniformly small on `Sₙ`. -/
lemma sub_Uc_of_small {S : ℕ → Set (Fin q → ℝ)}
    (hS : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ S n, ∀ a, |M.Δ n a * u a| ≤ ε) :
    ∀ᶠ n in atTop, S n ⊆ M.Uc n := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 M.isOpen _ M.mem0
  set δ := ε / (√q + 1) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [hS δ hδ0] with n hn u hu
  show (WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u), M.η0) ∈ M.Θ'
  refine hball ?_
  rw [Metric.mem_ball, M.toLp_p3Loc, dist_prod_same_right, dist_eq_norm, add_sub_cancel_left]
  have hw : ‖(fun b => M.Δ n b * u b)‖ ≤ δ :=
    (pi_norm_le_iff_of_nonneg hδ0.le).2 fun b => by rw [Real.norm_eq_abs]; exact hn u hu b
  calc ‖(WithLp.toLp 2 (fun b => M.Δ n b * u b) : P3Vec q)‖ ≤ √q * ‖(fun b => M.Δ n b * u b)‖ :=
        norm_toLp_le_sqrt _
    _ ≤ (√q + 1) * δ := mul_le_mul (by linarith) hw (norm_nonneg _) (by positivity)
    _ = ε / 2 := by rw [hδ]; field_simp
    _ < ε := by linarith

/-- **(E) on `𝒰_h × {η₀}`** for the concrete representation `l2RepN C_s` (`C_s ≥ max(C_b,1)`), when `Δₙ → 0` and
`Tₙ ≤ (max_aΔₙ_aa)^{-1/2}`. -/
theorem l2RepN_HE_Th (hB : M.AssBC2) {Cs : ℝ} (hCs : max M.CbAB 1 ≤ Cs)
    (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε) {T : ℕ → ℝ}
    (hT : ∀ n, T n ≤ (⨆ a, M.Δ n a) ^ (-(1 : ℝ) / 2)) :
    ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T n → (M.l2RepN Cs).Ept n u M.η0 := by
  filter_upwards [sub_Uc_of_small (M := M) (S := fun n => {u | ‖u‖ ≤ T n})
    (fun ε hε => (eventually_abs_mul_le_of_Th M.Δ_pos hΔ hT ε hε).mono fun n hn u hu => hn u hu)]
    with n hn u hu
  exact l2RepN_ept hB hCs M.mem0 (hn hu)

/-- **`lem:pc-local` (known smoothness) in paper form, with (E) on `𝒰_h`**: the conclusions of
`P3_lem_pc_local_paper` and (E) on `𝒰_h × {η₀}`, `𝒰_h = {|u| ≤ T_h}`. -/
theorem P3_lem_pc_local_paper_E (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hd : 1 ≤ d) (h0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    P.HypP (fun n => Metric.closedBall 0 (M'.Th n)) (fun n => Metric.closedBall 0 (M'.Th n - √(q : ℝ)))
        {P.η0} {P.η0} ∧
      P.HypF1 (fun n => Metric.closedBall 0 (M'.Th n)) {P.η0} ∧
      P.HypE (fun n => Metric.closedBall 0 (M'.Th n)) {P.η0} ∧
      (Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) → P.Local nobs ∧ P.HypF5 ∧ P.baseB P.η0) := by
  intro M' P
  obtain ⟨hP, hF1, hrest⟩ := P3_lem_pc_local_paper (M := M) hq hN A hB hDd hDd0 hgrid hAω hfω hfω' hd h0 hγd hC1
    hnoise nobs hΓ
  refine ⟨hP, hF1, ?_, hrest⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := gridEnvSys_paper (M := M') hd h0 hγd (withJNorm_Δ hcD hC1) hC1
  have hE := l2RepN_HE_Th (M := M') hB le_rfl (Δ_small hES) (T := M'.Th) (fun n => min_le_left _ _)
  filter_upwards [hE] with n hn u hu η hη
  rw [Set.mem_singleton_iff.1 hη]
  exact hn u.ofLp ((norm_ofLp_le u).trans (mem_closedBall_zero_iff.1 hu))

end P3FoldModelAB

/-! ### Unknown smoothness (Assumptions E–G, centred coordinates) -/

section centE

variable {p : ℕ} {r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω)
    (N : ℕ → ℕ) (η0 : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- The (V2) set `{u : ϑ₀+Δₙu ∈ Θ'ₙ, |Δ_ββu_β|log(1/h) ≤ 1}` of `centModel` contains `Sₙ` for large `n` when `Δₙu`
and `Δ_ββu_βlog(1/h)` are uniformly small on `Sₙ` (`centModel_ball_sub` for moving sets). -/
theorem centModel_sub_of_small {S : ℕ → Set (Fin (p + 2) → ℝ)}
    (hS : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ S n, (∀ a, |Δ n a * u a| ≤ ε) ∧
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ ε) :
    ∀ᶠ n in atTop, S n ⊆
      {u | (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).pt n (WithLp.toLp 2 u) ∈
        (centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm).Θ' n ∧
        |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1} := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have heps : 0 < cmEps d x₀ := by have := hE.decay; unfold cmEps; linarith
  set κ := min (min ρ 1) (cmEps d x₀ / 2)
  have hκ : 0 < κ := lt_min (lt_min hρ one_pos) (by linarith)
  have hκρ : κ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hκ1 : κ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hκε : κ ≤ cmEps d x₀ / 2 := min_le_right _ _
  filter_upwards [hS (κ / 4) (by positivity)] with n hn u hu
  obtain ⟨hb', hbl'⟩ := hn u hu
  have hlog0 : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [le_div_iff₀ (hh n)]; linarith [hh1 n])
  have hb : ∀ a, |Δ n a * u a| < κ / 3 := fun a => by linarith [hb' a]
  have hbl : |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) * Real.log (1 / h n)| < κ / 3 := by
    rw [abs_mul, abs_of_nonneg hlog0]; linarith
  refine ⟨?_, by linarith⟩
  set M := centModel hE hF hU hUc hx₀ hLS N η0 Δ noise h m hΔ hh hh1 hm
  set y := cent x₀.2.2 (h n) (M.pt n (WithLp.toLp 2 u))
  have hpt : ∀ i, WithLp.ofLp (M.pt n (WithLp.toLp 2 u)) i =
      WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)) i + Δ n i * u i := fun i => rfl
  have j0 : WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)) 0 = x₀.1 := by simp [ofJet]
  have jθ : ∀ j, WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)) (Fin.succ (Fin.castSucc j)) = x₀.2.1 j := fun j => by
    simp [ofJet]
  have jβ : WithLp.ofLp (ofJet x₀ : P3Vec (p + 2)) (Fin.succ (Fin.last p)) = x₀.2.2 := by simp [ofJet]
  have e1 : y.1 - x₀.1 = Δ n 0 * u 0 +
      2 * (Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))) * Real.log (1 / h n) := by
    simp only [y, cent, jetOf, hpt, j0, jβ]; ring
  have e2 : ∀ j, y.2.1 j - x₀.2.1 j = Δ n (Fin.succ (Fin.castSucc j)) * u (Fin.succ (Fin.castSucc j)) :=
    fun j => by simp only [y, cent, jetOf, hpt, jθ]; ring
  have e3 : y.2.2 - x₀.2.2 = Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p)) := by
    simp only [y, cent, jetOf, hpt, jβ]; ring
  have hd : dist y x₀ < κ := by
    refine dist_lt_of_abs_sub hκ ?_ (fun j => ?_) ?_
    · rw [e1]
      have h1 := hb 0
      have h2 : |2 * (Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))) * Real.log (1 / h n)| <
          2 * (κ / 3) := by
        rw [mul_assoc, abs_mul, abs_two]; linarith
      have := abs_add_le (Δ n 0 * u 0)
        (2 * (Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))) * Real.log (1 / h n))
      linarith
    · rw [e2]; linarith [hb (Fin.succ (Fin.castSucc j))]
    · rw [e3]; linarith [hb (Fin.succ (Fin.last p))]
  refine ⟨⟨hball (hd.trans_le hκρ), hd.trans_le hκ1⟩, ?_⟩
  show |(jetOf (M.pt n (WithLp.toLp 2 u))).2.2 - x₀.2.2| < cmEps d x₀ / 2
  rw [centModel_beta_sub]; linarith [hb (Fin.succ (Fin.last p))]

/-- On `{‖u‖ ≤ T_h}` (sup norm), `|Δ_aau_a| → 0` and `|Δ_ββu_β|log(1/h) → 0` uniformly. -/
lemma ThG_small (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) {Δ : ℕ → Fin (p + 2) → ℝ} (hΔp : ∀ n a, 0 < Δ n a)
    (hΔt : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hlim : Tendsto (fun n => Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n) ^ 2) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ {u : Fin (p + 2) → ℝ | ‖u‖ ≤ ThG Δ h n}, (∀ a, |Δ n a * u a| ≤ ε) ∧
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ ε := by
  filter_upwards [eventually_abs_mul_le_of_Th hΔp
      (fun a ε hε => (hΔt a).eventually (ge_mem_nhds hε)) (T := ThG Δ h) (fun n => min_le_left _ _) ε hε,
    hlim.eventually (ge_mem_nhds hε)] with n h1 h2 u hu
  refine ⟨h1 u hu, ?_⟩
  have hl : 0 ≤ Real.log (1 / h n) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (hh n)).2 (hh1 n))
  have hub : |u (Fin.succ (Fin.last p))| ≤ Real.log (1 / h n) := by
    have := norm_le_pi_norm u (Fin.succ (Fin.last p))
    rw [Real.norm_eq_abs] at this
    exact this.trans (hu.trans (min_le_right _ _))
  rw [abs_mul, abs_of_pos (hΔp n _)]
  calc Δ n (Fin.succ (Fin.last p)) * |u (Fin.succ (Fin.last p))| * Real.log (1 / h n)
      ≤ Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n) * Real.log (1 / h n) := by
        gcongr; exact (hΔp n _).le
    _ = Δ n (Fin.succ (Fin.last p)) * Real.log (1 / h n) ^ 2 := by ring
    _ ≤ ε := h2

end centE

/-- **`lem:pc-local`, E–G case, with (E) on `𝒰_h`**: the conclusions of `P3_lem_pc_local_S` and (E) on
`𝒰_h × {η₀}`, `𝒰_h = {|u| ≤ T_h}`, for the same `C_1 = max(C_b,1)`. -/
theorem P3_lem_pc_local_S_E {p r : ℕ} {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
    {γ : Fin p → ℝ} (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (η0 : P3Vec r) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    (A : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ} (hΓ : Γ.PosDef) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧
      let M := centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) none h m
        (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm
      let R := M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h))
        (fun n a x => max Cb 1 * (centDelta Dd L x₀ h n a *
          P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)) (fun _ x => ‖WithLp.ofLp x.1‖)
      let P := M.toFoldCov.toCovData.toModel ((A.withL2Spec R).withL2Local R d M.toFoldCov.toCovData.SigU)
      P.HypP (fun n => Metric.closedBall 0 (ThG (centDelta Dd L x₀ h) h n))
          (fun n => Metric.closedBall 0 (ThG (centDelta Dd L x₀ h) h n - √((p + 2 : ℕ) : ℝ))) {P.η0} {P.η0} ∧
        P.HypF1 (fun n => Metric.closedBall 0 (ThG (centDelta Dd L x₀ h) h n)) {P.η0} ∧
        P.HypE (fun n => Metric.closedBall 0 (ThG (centDelta Dd L x₀ h) h n)) {P.η0} ∧
        (Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) → P.Local nobs ∧ P.HypF5 ∧ P.baseB P.η0) := by
  have hΔp := centDelta_pos hF hd hh hh1 hDd0 hG
  have hΔ0 : ∀ n a, 0 ≤ centDelta Dd L x₀ h n a := fun n a => (hΔp n a).le
  have hG' := hG
  obtain ⟨CG, hCG⟩ := hG'
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔp hcD (fun n a => rfl) hCG
  obtain ⟨Cb, hCb, hS⟩ := centModel_l2PcLocalSymbEnv hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) none h m
    hΔp hh hh1 hm (centDelta_tendsto_zero hΔ0 hES) (centDelta_log_tendsto_zero hh hh1 hΔ0 hES)
  refine ⟨Cb, hCb, ?_⟩
  intro M R P
  have hSR := hS (max Cb 1) (fun _ x => ‖WithLp.ofLp x.1‖)
  -- `LocalM` (as in `centModel_localM`)
  have hLoc : R.LocalM := by
    obtain ⟨c, C, hc, -, hb⟩ := hE.bounds
    obtain ⟨A', hA', hg⟩ := hasFDerivAt_f0 hF
    have hf0 : ∀ n, M.fθ n M.ϑ0 = fun ω => Real.exp (L x₀ ω) := fun n => by
      funext ω
      show Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) = _
      rw [cent_ofJet]
    exact M.l2Rep_localM_env hf0 hc (s := 2 * x₀.2.2)
      (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).1)
      (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).2) (by linarith [hE.decay])
      hDd hDd0 hgrid hA' (fun η => (hg η).1) (fun η => (hg η).2.2) hCb le_rfl hΔ0
      (fun n a => (continuous_centEnv (hh n) a).measurable) (fun n a ω => centEnv_nonneg _ a ω)
      (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω) hES hSR
  -- (E) on `{‖u‖ ≤ T_h}` (sup norm)
  have hsub := centModel_sub_of_small hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) none h m hΔp hh hh1 hm
    (ThG_small h hh hh1 hΔp (centDelta_tendsto_zero hΔ0 hES)
      (centDelta_beta_log_sq_tendsto_zero hd hh htend hΔ0 hES))
  have hEth : R.HE (fun n => {u : Fin (p + 2) → ℝ | ‖u‖ ≤ ThG (centDelta Dd L x₀ h) h n}) {R.η₀} :=
    R.hE_of_bounds (mₑ := P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω)) le_rfl (fun n a x => rfl)
      (fun n a x => mul_nonneg (hΔ0 n a) (centEnv_nonneg _ a _))
      ((hSR.2.2.and hsub).mono fun n hn u hu η hη x => by
        rw [Set.mem_singleton_iff.1 hη]; exact hn.1 u (hn.2 hu) x)
  -- (P)
  have hP := hypP_balls P (tendsto_ThG (by omega) hΔp hh htend (centDelta_tendsto_zero hΔ0 hES))
  -- regularity and measurability
  have hMm : ∀ (n : ℕ) (a : Fin (p + 2)), Measurable (fun ω : Fin d → ℝ => centEnv γ (h n) a ω) :=
    fun n a => (continuous_centEnv (hh n) a).measurable
  have hReg : R.Reg := M.l2Rep_reg_env (max Cb 1) hMm (fun n a ω => centEnv_nonneg _ a ω)
    (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω)
  -- (F1)
  obtain ⟨c, C, hc, hcC, hr⟩ := centModel_l2Rep_range hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) none h m
    hΔp hh hh1 hm
  have hF1 : P.HypF1 (fun n => Metric.closedBall 0 (ThG (centDelta Dd L x₀ h) h n)) {P.η0} :=
    hypF1_l2Spec_of_range (D := M.toFoldCov.toCovData) hN A R d _ _ hc hcC (fun n u η => hReg.1 n u)
      ((ThG_beta_small hh hh1 hΔ0 (centDelta_beta_log_sq_tendsto_zero hd hh htend hΔ0 hES)).mono
        fun n hn u hu x => hr n u.ofLp (hn u hu) _ _ _ _ _ x)
  refine ⟨hP, hF1, ?_, fun hΓn => ?_⟩
  · -- (E) on `𝒰_h`
    filter_upwards [hEth] with n hn u hu η hη
    exact hn u.ofLp ((norm_ofLp_le u).trans (mem_closedBall_zero_iff.1 hu)) η hη
  -- (F5)
  obtain ⟨c0, C0, hc0, -, hb⟩ := hE.bounds
  obtain ⟨Aω, hAω, hg⟩ := hasFDerivAt_f0 hF
  have hf0 : ∀ n, M.fθ n M.ϑ0 = fun ω => Real.exp (L x₀ ω) := fun n => by
    funext ω
    show Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) = _
    rw [cent_ofJet]
  obtain ⟨C₀, hC₀, hchr⟩ := M.l2Rep_chrW_bounded hf0 hc0 (s := 2 * x₀.2.2)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).1)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).2) (by linarith [hE.decay])
    hDd hDd0 hgrid hAω (fun η => (hg η).1) (fun η => (hg η).2.2)
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 := (WithLp.measurable_ofLp _ _).comp measurable_fst
  have h5 : R.HF5 (C₀ * max (2 * 2 ^ d) 1) d := R.hF5_of_chrW hC₀ d (fun n => hof.norm)
    (Eventually.of_forall fun n x => hchr _ _ _ _ n x)
    (Eventually.of_forall fun n A hA => M.l2Rep_vol_norm _ _ _ n (zero_le_one.trans hA))
  -- assembly
  have hW : R.WhitensCov M.toFoldCov.toCovData.SigU M.sqrtW :=
    P3FoldCov.l2Rep_whitens (hpos := M.F_zero_pos) (hmeas := M.F_zero_meas) (hW := M.sqrtW_unit)
      (hWW := M.sqrtW_mul)
  have hMm' : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n) := fun n a =>
    (measurable_const.mul (measurable_const.mul
      ((hMm n a).comp ((WithLp.measurable_ofLp _ _).comp measurable_fst)))).aestronglyMeasurable
  exact P3CovData.l2Local_of_localM (A.withL2Spec R) rfl rfl hW hLoc hReg hMm' h5 nobs hΓ hΓn

end MLEJets.Bridge
