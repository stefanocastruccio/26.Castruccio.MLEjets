import MLEJets.Bridge.NlBetaFarMatern_53h
import MLEJets.Bridge.MaternNlBetaWitness_53g

/-!
# `prop:nlbeta`(c) for the Matérn `(τ, a, β)` family in `d ≥ 4`

Paper: `supp/part2.tex`, `prop:nlbeta`(c), `thm:part2`(c) (nuisance fixed), with `prop:nlorders` designs.

The pieces are now all available:

* `nlbeta_c_paper_J_53h` (general jets): `prop:nlbeta`(c) from `NlBetaAss_52m`, `QuNearF3w`, `ass:infoeps`
  (`NlBetaInfoEps_52u`) and a quasi-uniform design (cor:far(c) and (ID1) discharged);
* `R53g.matern_nlbeta_infoEps_paper_53g`: `ass:infoeps` for Matérn `d ≥ 4` on `QuasiUnifK2` designs (`γ ≡ 2`);
* `R53c.maternOn_quNearF3w_53c`: `QuNearF3w` for Matérn (`γ ≡ 2`), given `a ≥ a_l > 0` and `|β| ≤ B` on `Θ'`.

Main results (namespace `MLEJets.Bridge.MaternNlBetaR53m`):

* **`matern_nlbeta_c_d4_paper_53m`**: `prop:nlbeta`(c) with the nuisance fixed at `η₀` for every
  `P : NlBetaFamily 3 r d` with `MaternOn_52t P Θ'`, `d ≥ 4`, under `ass:nlbeta` (`NlBetaAss_52m`, `γ ≡ 2`), with
  `Θ'` inside `{a ≥ a_l}` for some `a_l > 0`, on every `prop:nlorders` design (`QuasiUnifK2 D K x`, `D` bounded,
  `Kₙ → ∞`), `Lₙ = log N_n`: every maximiser over `Uₙ × {η₀}` satisfies `Expand`.
* **`matern_nlbeta_c_d4_star_paper_53m`**: the same with the nuisance fixed at ANY `η*` (in particular `η* ∈ H`):
  the Matérn log-density does not depend on the nuisance on `Θ'`, so the likelihood over `Uₙ × {η*}` is the
  likelihood over `Uₙ × {η₀}` (`isMax_inert_53m`).
* **`matern_nlbeta_c_d4_jointH_paper_53m`**: joint maximisation over any nuisance set `H₁` (same reason).
* **`matern_nlbeta_c_d4_cube_53m`**: non-vacuity: the Matérn instance
  `famW` (53h, truth `(0,1,d)`) on the cube grid `cubePt d` of `[0,1]^d` (`Kₙ = n`) satisfies every hypothesis; the
  conclusion holds for every `σ₀² > 0`, atoms, `w_N ≥ 0`, `C_n ≥ 0`, `κ > log 2`, `C_s` large, and design atoms
  `trivDesign`.

Generic (namespace `MLEJets.NlBeta.NlBetaFamily`):
* `noisyCov_Sig_inert_53m`: if `ℓ(ϑ,η,ω) = ℓ(ϑ,η₀,ω)` on `Θ`, then `Σₙ(u,η) = Σₙ(u,η₀)` for `u` in the raw set;
* `isMax_inert_53m`: then a maximiser over `Uₙ × H₁` is a maximiser over `Uₙ × {η₀}`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta.NlBetaFamily

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)

variable {d q r : ℕ}

/-- **A nuisance-inert family has nuisance-free covariances on the raw set.** -/
theorem noisyCov_Sig_inert_53m (P : NlBetaFamily q r d) {Θ : Set (Fin q → ℝ)}
    (hin : ∀ θ ∈ Θ, ∀ η ω, P.ℓ θ η ω = P.ℓ θ P.η0 ω) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) {S : Set ℝ} (n : ℕ) (u : P2Vec (q + 1))
    (hu : u ∈ P.noisyRawSet_52m L Δ σ0sq Θ S n) (η : P2Vec r) :
    (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u η = (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u P.η0 := by
  have hθ : P.cpt L Δ n u ∈ Θ := by
    have h1 := hu.1
    rw [← P.cpt_toLp_52m] at h1
    simpa using h1
  have hF : (fun ω => Real.exp (P.ℓ (P.cpt L Δ n u) η ω)) =
      fun ω => Real.exp (P.ℓ (P.cpt L Δ n u) P.η0 ω) := funext fun ω => by rw [hin _ hθ η ω]
  simp only [P2CovData.Sig, noisyCov]
  rw [hF]

/-- **Maximisers over `Uₙ × H₁` are maximisers over `Uₙ × {η₀}`** for a model whose covariances on `Uₙ × H₁` do
not see the nuisance (any `H₁`, e.g. `H₁ = H` for joint maximisation or `H₁ = {η*}`). -/
theorem isMax_inert_53m {q' : ℕ} (M : P2Model q' r) (U : ℕ → Set (P2Vec q')) (H1 : Set (P2Vec r))
    (hSig : ∀ n, ∀ u ∈ U n, ∀ η ∈ H1, M.Sig n u η = M.Sig n u M.η0)
    (uh : ℕ → M.Ω → P2Vec q') (eh : ℕ → M.Ω → P2Vec r) (hmax : M.IsMax M.L U H1 uh eh) :
    M.IsMax M.L U {M.η0} uh (fun _ _ => M.η0) := by
  intro n ω
  obtain ⟨hu, he, hle⟩ := hmax n ω
  have hL : ∀ u ∈ U n, ∀ η ∈ H1, M.L n u η ω = M.L n u M.η0 ω := fun u hu' η hη => by
    simp only [P2Model.L, P2Model.logLikY, hSig n u hu' η hη]
  refine ⟨hu, rfl, fun u hu' η hη => ?_⟩
  rw [Set.mem_singleton_iff] at hη
  subst hη
  have h1 := hle u hu' (eh n ω) he
  rw [hL u hu' _ he, hL _ hu _ he] at h1
  exact h1

end MLEJets.NlBeta.NlBetaFamily

namespace MLEJets.Bridge.MaternNlBetaR53m

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1 MLEJets.NlBeta GaussianLean.Skeleton
open MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge GaussianLean.Taper
open MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53c MLEJets.Bridge.MaternNlBetaR53g

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
/-- **`prop:nlbeta`(c) for the Matérn `(τ, a, β)` family in `d ≥ 4`, nuisance fixed at `η₀`**, on every
`prop:nlorders` design, from the paper's assumptions: `MaternOn_52t` (the family), `ass:nlbeta` (`NlBetaAss_52m`
with `γ ≡ 2`, the range being a power coordinate of order 2), `Θ' ⊆ {a ≥ a_l}`, `S ∈ 𝓝 σ₀²` with
`|log(s/σ₀²)| ≤ κ₀`, `Lₙ = log N_n`, `Kₙ → ∞`, locations in a bounded `D`, `QuasiUnifK2 D K x`. -/
theorem matern_nlbeta_c_d4_paper_53m {r : ℕ} {P : NlBetaFamily 3 r d}
    {Θ Θ' : Set (Fin 3 → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi γ' c C : ℝ}
    {D2ℓ : (Fin 3 → ℝ) → P2Vec r → E → Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ)}
    (hM : MaternOn_52t P Θ') (hd : 4 ≤ d)
    (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi (fun _ => 2) γ' D2ℓ c C)
    {al : ℝ} (hal : 0 < al) (hA : ∀ θ ∈ Θ', al ≤ θ 1)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {D : Set E} (hD : Bornology.IsBounded D) (hQ : MLEJets.Bridge.P1ScoreFamily.QuasiUnifK2 D K xd) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (3 + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun _ => GaussianLean.R1.wP 2) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    ∀ uh eh, (P.modelG_52m D2ℓ (fun _ => GaussianLean.R1.wP 2) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).IsMax
      (P.modelG_52m D2ℓ (fun _ => GaussianLean.R1.wP 2) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).L
      (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh →
    (P.modelG_52m D2ℓ (fun _ => GaussianLean.R1.wP 2) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).Expand uh P.η0 := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : 0 < d := by omega
  -- `ass:F`(iii) at every point (`QuNearF3w`)
  have hB : ∀ θ ∈ Θ', |θ 2| ≤ max |βlo| |βhi| := fun θ hθ => by
    have hr := h.βrange θ hθ
    rw [hM.iβ] at hr
    rw [abs_le]
    constructor
    · linarith [neg_abs_le βlo, le_max_left |βlo| |βhi|, hr.1]
    · linarith [le_abs_self βhi, le_max_right |βlo| |βhi|, hr.2]
  have hF3 := maternOn_quNearF3w_53c hM hal hA hB
  -- `ass:infoeps` (`prop:nlbeta`(a), 53g)
  have hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun _ => GaussianLean.R1.wP (2 : ℝ)) :=
    matern_nlbeta_infoEps_paper_53g hM hd L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hLn hD
      hQ (P2Atoms.triv (3 + 1) r K) hK
  obtain ⟨hxD, D₂, hDi, Ch, hfill⟩ := hQ
  -- the LPR degree
  have hβ : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hβ0 : 0 < P.β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd0
    linarith
  obtain ⟨m0, hmd0, -, ham0⟩ := MLEJets.Bridge.P1ScoreFamily.exists_lpr_degree (d := d) hβ
  set m := m0 + Nat.ceil P.β0
  have hmd : d ≤ m := le_trans hmd0 (Nat.le_add_right _ _)
  have hβm : 2 * P.β0 < 2 * (m : ℝ) + 2 := by
    have := Nat.le_ceil P.β0
    have : (Nat.ceil P.β0 : ℝ) ≤ m := by simp only [m]; push_cast; linarith [(Nat.cast_nonneg m0 : (0 : ℝ) ≤ m0)]
    linarith
  have ham : closeExp d m < 1 - d / (2 * P.β0) := by
    refine lt_of_le_of_lt ?_ ham0
    unfold closeExp
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have : (m0 : ℝ) ≤ m := by exact_mod_cast Nat.le_add_right m0 _
    linarith
  -- the fill distance with a positive constant and `max(Kₙ,1)`
  set Ch' : ℝ := max Ch 1
  have hCh' : 0 < Ch' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch' * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))) := by
    filter_upwards [hfill, hK.eventually_ge_atTop 1] with n hn hn1 y hy
    obtain ⟨i, hi⟩ := hn y hy
    refine ⟨i, hi.trans ?_⟩
    have : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hn1
    rw [max_eq_left this]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  obtain ⟨Cs0, hmain⟩ := nlbeta_c_paper_J_53h L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn Ds hb hdes uh eh hmax => ?_⟩
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd1 hD hxD hIE Ds hDi m hmd hβm ham hCh' hfill' hb hdes uh eh hmax

set_option maxHeartbeats 1000000 in
/-- **`prop:nlbeta`(c) for the Matérn `(τ, a, β)` family in `d ≥ 4`, joint maximisation over the nuisance**: for
ANY nuisance set `H₁` (e.g. `H₁ = H`, or `H₁ = {η*}`), every joint maximiser over `Uₙ × H₁` is efficient under `P₀`.
The Matérn log-density does not depend on the nuisance on `Θ'` (`MaternOn_52t.ell`), so the likelihood on
`Uₙ × H₁` is the one on `Uₙ × {η₀}` (`isMax_inert_53m`). -/
theorem matern_nlbeta_c_d4_jointH_paper_53m {r : ℕ} {P : NlBetaFamily 3 r d}
    {Θ Θ' : Set (Fin 3 → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi γ' c C : ℝ}
    {D2ℓ : (Fin 3 → ℝ) → P2Vec r → E → Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ)}
    (hM : MaternOn_52t P Θ') (hd : 4 ≤ d)
    (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi (fun _ => 2) γ' D2ℓ c C)
    {al : ℝ} (hal : 0 < al) (hA : ∀ θ ∈ Θ', al ≤ θ 1)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {D : Set E} (hD : Bornology.IsBounded D) (hQ : MLEJets.Bridge.P1ScoreFamily.QuasiUnifK2 D K xd) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (3 + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun _ => GaussianLean.R1.wP 2) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    ∀ (H1 : Set (P2Vec r)) uh eh, (P.modelG_52m D2ℓ (fun _ => GaussianLean.R1.wP 2) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).IsMax
      (P.modelG_52m D2ℓ (fun _ => GaussianLean.R1.wP 2) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).L
      (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H1 uh eh →
    (P.modelG_52m D2ℓ (fun _ => GaussianLean.R1.wP 2) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := matern_nlbeta_c_d4_paper_53m hM hd h hal hA L K xd σ0sq hσ hS hSκ hLn hK hD hQ
  refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn Ds hb hdes H1 uh eh hmax => ?_⟩
  have hin : ∀ θ ∈ Θ, ∀ η ω, P.ℓ θ η ω = P.ℓ θ P.η0 ω := fun θ hθ η ω => by
    rw [hM.ell θ (h.sub hθ) η ω, hM.ell θ (h.sub hθ) P.η0 ω]
  refine hmain Cs κ hCs hκ A0 wN Cn hwN hCn Ds hb hdes uh (fun _ _ => P.η0) ?_
  exact isMax_inert_53m _ _ H1 (fun n u hu η _ => P.noisyCov_Sig_inert_53m hin L K xd _ _ σ0sq hσ n u hu η) uh eh
    hmax

set_option maxHeartbeats 1000000 in
/-- **`prop:nlbeta`(c) for the Matérn `(τ, a, β)` family in `d ≥ 4`, nuisance fixed at `η*`** (any `η*`, e.g.
`η* ∈ H`): every maximiser over `Uₙ × {η*}` is efficient under `P₀` (`H₁ = {η*}` in
`matern_nlbeta_c_d4_jointH_paper_53m`). -/
theorem matern_nlbeta_c_d4_star_paper_53m {r : ℕ} {P : NlBetaFamily 3 r d}
    {Θ Θ' : Set (Fin 3 → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi γ' c C : ℝ}
    {D2ℓ : (Fin 3 → ℝ) → P2Vec r → E → Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ)}
    (hM : MaternOn_52t P Θ') (hd : 4 ≤ d)
    (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi (fun _ => 2) γ' D2ℓ c C)
    {al : ℝ} (hal : 0 < al) (hA : ∀ θ ∈ Θ', al ≤ θ 1)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {D : Set E} (hD : Bornology.IsBounded D) (hQ : MLEJets.Bridge.P1ScoreFamily.QuasiUnifK2 D K xd) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (3 + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun _ => GaussianLean.R1.wP 2) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    ∀ (ηs : P2Vec r) uh eh, (P.modelG_52m D2ℓ (fun _ => GaussianLean.R1.wP 2) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).IsMax
      (P.modelG_52m D2ℓ (fun _ => GaussianLean.R1.wP 2) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).L
      (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {ηs} uh eh →
    (P.modelG_52m D2ℓ (fun _ => GaussianLean.R1.wP 2) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := matern_nlbeta_c_d4_jointH_paper_53m hM hd h hal hA L K xd σ0sq hσ hS hSκ hLn hK hD hQ
  exact ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn Ds hb hdes ηs uh eh hmax =>
    hmain Cs κ hCs hκ A0 wN Cn hwN hCn Ds hb hdes {ηs} uh eh hmax⟩


/-! ### Non-vacuity: the Matérn instance `famW` on the cube grid -/

open MLEJets.Part1Lower MLEJets.Bridge.MaternNlBetaR53h in
set_option maxHeartbeats 4000000 in
/-- **The full hypothesis set of `matern_nlbeta_c_d4_paper_53m` is satisfiable**: its conclusion (in the joint form,
any nuisance set `H₁`) for the Matérn `(τ, a, β)` instance `famW` of 53h (`d ≥ 4`, truth `(0,1,d)`, `Θ = thWb`,
`Θ' = thW ⊆ {a ≥ 7/8}`), the cube grid `cubePt d` of `[0,1]^d` (`Kₙ = n`, `Lₙ = log N_n`), `S = [σ₀²/2, 2σ₀²]`,
`κ₀ = log 2`, design atoms `trivDesign`, every `σ₀² > 0`, atoms `A₀`, `w_N ≥ 0`, `C_n ≥ 0`, `κ > log 2` and `C_s`
large. -/
theorem matern_nlbeta_c_d4_cube_53m (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → Real.log 2 < κ →
    ∀ (A0 : P2Atoms (3 + 1) 0 (fun n => n)) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    ∀ (H1 : Set (P2Vec 0)) uh eh,
    ((famW hd).modelG_52m (fun θ _ ω a => mD2ℓ θ ω a) (fun _ => GaussianLean.R1.wP 2)
        (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d)
        ((famW hd).natΔ (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d) σ0sq)
        ((famW hd).natΔ_pos (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d)
          σ0sq) σ0sq hσ κ Cs A0 wN Cn).IsMax
      ((famW hd).modelG_52m (fun θ _ ω a => mD2ℓ θ ω a) (fun _ => GaussianLean.R1.wP 2)
        (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d)
        ((famW hd).natΔ (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d) σ0sq)
        ((famW hd).natΔ_pos (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d)
          σ0sq) σ0sq hσ κ Cs A0 wN Cn).L
      ((famW hd).noisyRawSet_52m (fun n => Lsc (famW hd).β0 n)
        ((famW hd).natΔ (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d) σ0sq)
        σ0sq (thWb d) (Icc (σ0sq / 2) (2 * σ0sq))) H1 uh eh →
    ((famW hd).modelG_52m (fun θ _ ω a => mD2ℓ θ ω a) (fun _ => GaussianLean.R1.wP 2)
        (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d)
        ((famW hd).natΔ (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d) σ0sq)
        ((famW hd).natΔ_pos (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d)
          σ0sq) σ0sq hσ κ Cs A0 wN Cn).Expand uh (famW hd).η0 := by
  have hd0 : 0 < d := by omega
  obtain ⟨c, h⟩ := famW_nlBetaAss hd4
  have hS : Icc (σ0sq / 2) (2 * σ0sq) ∈ 𝓝 σ0sq := Icc_mem_nhds (by linarith) (by linarith)
  have hSκ : ∀ s ∈ Icc (σ0sq / 2) (2 * σ0sq), |Real.log (s / σ0sq)| ≤ Real.log 2 := fun s hs => by
    refine abs_log_le_log_two ?_ ?_
    · rw [le_div_iff₀ hσ]; linarith [hs.1]
    · rw [div_le_iff₀ hσ]; linarith [hs.2]
  obtain ⟨Cs0, hmain⟩ := matern_nlbeta_c_d4_jointH_paper_53m (famW_maternOn hd) hd4 h (al := 7 / 8) (by norm_num)
    (fun θ hθ => (mem_thW.1 hθ).2.1.1.le) (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d) σ0sq hσ hS hSκ
    (fun n => rfl) tendsto_id unitCube_bounded (MLEJets.Bridge.NoisyScaleR52v.cube_quasiUnifK2_52v (d := d) hd0)
  exact ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn H1 uh eh hmax =>
    hmain Cs κ hCs hκ A0 wN Cn hwN hCn (MLEJets.NlBetaW.trivDesign _ (fun _ _ => 0)) trivial (Or.inl trivial)
      H1 uh eh hmax⟩

end MLEJets.Bridge.MaternNlBetaR53m
