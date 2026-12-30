import MLEJets.Bridge.NlBetaHdiff_53m
import MLEJets.Bridge.NlBetaFarMaternTB_53h

/-!
# witnesses for the joint-over-`H` inputs, Matérn

* `farBound_inert_53m` (generic): if the covariances on `Uₙ × H` do not see the nuisance, the far bound over
  `{|β−β₀| ≥ 2/L} × H` (FarH) follows from the far bound with the nuisance at `η₀` (cor:far(c)).
* **`matern_FarH_53m`**: (FarH) for every Matérn family (`MaternOn_52t`) under `ass:nlbeta`, any compact `H`, on
  quasi-uniform designs (from 53h's `corFar_c_53h`).
* **`famW_jointH_inputs_53m`**: for the Matérn instance `famW` (`d ≥ 4`) on the cube grid, the hypotheses of
  `nlbeta_c_jointH_paper_hd_53m` other than (d3H) and (ChH) hold simultaneously: the extended package
  `NlBetaAssH_53m`, `QuNearF3w`, `ass:infoeps`, the design, and (FarH).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta.NlBetaFamily

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge

/-- **(FarH) from cor:far(c) for a nuisance-inert model**: if `Σₙ(u,η) = Σₙ(u,η₀)` for `u ∈ Uₙ`, `η ∈ H`, then the
far bound on `{|β−β₀| ≥ C₀/L} × {η₀}` gives the one on `{|β−β₀| ≥ C₀/L} × H`. -/
theorem farBound_inert_53m {q r : ℕ} (M : P2Model q r) (iβ : Fin q) (Lh : ℕ → ℝ) (C0 : ℝ)
    (U : ℕ → Set (P2Vec q)) (H : Set (P2Vec r))
    (hSig : ∀ n, ∀ u ∈ U n, ∀ η ∈ H, M.Sig n u η = M.Sig n u M.η0)
    (h0 : P2FarBound M (P2far M iβ Lh C0 U {M.η0})) : P2FarBound M (P2far M iβ Lh C0 U H) := by
  intro Kc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h0 Kc) (fun _ => bot_le)
    (fun n => measure_mono ?_)
  intro ω hω
  obtain ⟨p, hp, hle⟩ := hω
  obtain ⟨hpU, hpβ, hpH⟩ := hp
  refine ⟨(p.1, M.η0), ⟨hpU, hpβ, rfl⟩, ?_⟩
  have hL : M.L n p.1 p.2 ω = M.L n p.1 M.η0 ω := by
    simp only [P2Model.L, P2Model.logLikY, hSig n p.1 hpU p.2 hpH]
  rw [← hL]
  exact hle

end MLEJets.NlBeta.NlBetaFamily

namespace MLEJets.Bridge.MaternNlBetaR53m

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1 MLEJets.NlBeta GaussianLean.Skeleton
open MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge GaussianLean.Taper
open MLEJets.Bridge.MaternNlBetaR52t

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
/-- **(FarH) for the Matérn family**: under `ass:nlbeta`, for any nuisance set `H₁`, on designs with fill distance
`O(Kₙ^{-1/d})` on a set with nonempty interior, the far bound on `{|β−β₀| ≥ 2/Lₙ} × H₁` holds for the model of
`prop:nlbeta`(c) (natural norming, any atoms). -/
theorem matern_FarH_53m {r : ℕ} {P : NlBetaFamily 3 r d}
    {Θ Θ' : Set (Fin 3 → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin 3 → ℝ} {γ' c C : ℝ}
    {D2ℓ : (Fin 3 → ℝ) → P2Vec r → E → Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ)}
    (hM : MaternOn_52t P Θ') (hd : 1 ≤ d) (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    {D₂ : Set E} (hD₂ : (interior D₂).Nonempty) {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))))
    (κ Cs : ℝ) (A0 : P2Atoms (3 + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ) (H1 : Set (P2Vec r)) :
    P2FarBound (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)
      (P2far (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H1) := by
  have hin : ∀ θ ∈ Θ, ∀ η ω, P.ℓ θ η ω = P.ℓ θ P.η0 ω := fun θ hθ η ω => by
    rw [hM.ell θ (h.sub hθ) η ω, hM.ell θ (h.sub hθ) P.η0 ω]
  refine farBound_inert_53m _ _ _ _ _ H1
    (fun n u hu η _ => P.noisyCov_Sig_inert_53m hin L K xd _ _ σ0sq hσ n u hu η) ?_
  exact h.corFar_c_53h hd L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hLn hK hS hSκ hD₂ hCh
    hfill _

open MLEJets.Part1Lower MLEJets.Bridge.MaternNlBetaR53h MLEJets.Bridge.MaternNlBetaR53g in
set_option maxHeartbeats 4000000 in
/-- **Joint satisfiability of the non-uniform inputs of `nlbeta_c_jointH_paper_hd_53m`** for the Matérn instance
`famW` (`d ≥ 4`, `H = H' = {0}`) on the cube grid `cubePt d` (`Kₙ = n`, `Lₙ = log N_n`): the extended package,
`QuNearF3w`, `ass:infoeps`, the quasi-uniform design (LPR degree `m = 4d`, `C_h = √d`) and (FarH) all hold. -/
theorem famW_jointH_inputs_53m (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    ∃ c CG : ℝ, (famW hd).NlBetaAssH_53m (thWb d) (thW d) {0} {0} ((d : ℝ) - 1 / 8) ((d : ℝ) + 1) (fun _ => 2) d
        (fun θ _ ω a => mD2ℓ θ ω a) c (CW d) ∧
      (famW hd).QuNearF3w (thW d) (fun _ => 2) CG ∧
      (famW hd).NlBetaInfoEps_52u (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d) σ0sq
        (fun _ => GaussianLean.R1.wP 2) ∧
      d ≤ 4 * d ∧ 2 * (famW hd).β0 < 2 * ((4 * d : ℕ) : ℝ) + 2 ∧
      closeExp d (4 * d) < 1 - d / (2 * (famW hd).β0) ∧
      (∀ᶠ n in atTop, ∀ y ∈ unitCube d, ∃ i, dist (cubePt d n i) y ≤
        √(d : ℝ) * max ((n : ℕ) : ℝ) 1 ^ (-(1 / (d : ℝ)))) ∧
      ∀ (κ Cs : ℝ) (A0 : P2Atoms (3 + 1) 0 (fun n => n)) (wN : ℝ → ℝ) (Cn : ℝ),
        P2FarBound ((famW hd).modelG_52m (fun θ _ ω a => mD2ℓ θ ω a) (fun _ => GaussianLean.R1.wP 2)
            (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d)
            ((famW hd).natΔ (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d) σ0sq)
            ((famW hd).natΔ_pos (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d) σ0sq) σ0sq hσ κ Cs A0 wN Cn)
          (P2far ((famW hd).modelG_52m (fun θ _ ω a => mD2ℓ θ ω a) (fun _ => GaussianLean.R1.wP 2)
            (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d)
            ((famW hd).natΔ (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d) σ0sq)
            ((famW hd).natΔ_pos (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d) σ0sq) σ0sq hσ κ Cs A0 wN Cn)
            (Fin.castSucc (famW hd).iβ) (fun n => Lsc (famW hd).β0 n) 2
            ((famW hd).noisyRawSet_52m (fun n => Lsc (famW hd).β0 n)
              ((famW hd).natΔ (fun n => Lsc (famW hd).β0 n) (fun n => n) (cubePt d) σ0sq) σ0sq (thWb d)
              (Icc (σ0sq / 2) (2 * σ0sq))) {0}) := by
  have hd0 : 0 < d := by omega
  obtain ⟨c, h⟩ := famW_nlBetaAss hd4
  obtain ⟨CG, hF3⟩ := famW_quNearF3w hd
  have hS : Icc (σ0sq / 2) (2 * σ0sq) ∈ 𝓝 σ0sq := Icc_mem_nhds (by linarith) (by linarith)
  have hSκ : ∀ s ∈ Icc (σ0sq / 2) (2 * σ0sq), |Real.log (s / σ0sq)| ≤ Real.log 2 := fun s hs => by
    refine abs_log_le_log_two ?_ ?_
    · rw [le_div_iff₀ hσ]; linarith [hs.1]
    · rw [div_le_iff₀ hσ]; linarith [hs.2]
  have hfill : ∀ᶠ n in atTop, ∀ y ∈ unitCube d, ∃ i, dist (cubePt d n i) y ≤
      √(d : ℝ) * max ((n : ℕ) : ℝ) 1 ^ (-(1 / (d : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hm : max ((n : ℕ) : ℝ) 1 = (n : ℝ) := max_eq_left (by exact_mod_cast hn)
    rw [hm]
    exact cubePt_fill hd0 hn
  have hβm : 2 * (famW hd).β0 < 2 * ((4 * d : ℕ) : ℝ) + 2 := by
    rw [famW_β0]; push_cast
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hcl : closeExp d (4 * d) < 1 - d / (2 * (famW hd).β0) := by rw [famW_β0]; exact closeExp_witness hd
  refine ⟨c, CG, maternOn_nlBetaAssH_53m (famW_maternOn hd) h, hF3, ?_, by omega, hβm, hcl, hfill, ?_⟩
  · exact matern_nlbeta_infoEps_paper_53g (famW_maternOn hd) hd4 _ _ _ _ (fun _ _ => one_pos) σ0sq hσ
      (fun n => rfl) unitCube_bounded (MLEJets.Bridge.NoisyScaleR52v.cube_quasiUnifK2_52v (d := d) hd0)
      (P2Atoms.triv (3 + 1) 0 (fun n => n)) tendsto_id
  · intro κ Cs A0 wN Cn
    exact matern_FarH_53m (famW_maternOn hd) hd h _ _ _ σ0sq hσ (fun n => rfl) tendsto_id hS hSκ
      unitCube_interior_nonempty (Real.sqrt_pos.2 (by exact_mod_cast hd0)) hfill κ Cs A0 wN Cn {0}

end MLEJets.Bridge.MaternNlBetaR53m
