import MLEJets.Bridge.ComposePart3Global
import GaussianLean.Elementary.GramPerturb

/-!
# Part 3 (grids): link for `prop:uniform` (Whittle part); `HypUniformWhittle` derived

The named hypothesis `HypUniformWhittle nobs η*` of `MLEJets.Skeleton.Part3` (`prop:uniform`, Whittle part) says that
uniformly on `|u| ≤ T`, `Δ{J_h(θ_u,η*) - I_h(θ_u,η*)}Δ → 0`. Its proof (`supp/part3.tex`, proof of `prop:uniform`) splits
into the exact information (`thm:lk-main`(b) at `η*`, i.e. `M.InfoUnif η*`, derived in `MLEJets.DeriveP23Info`), the
Whittle information at the base point (`thm:info`, `thm:nuislan`(a)), and the **Whittle continuity**
`sup_{|u|≤T}‖Δ{J_h(θ_u) - J_h(θ₀)}Δ‖ → 0`, proved there by the envelope bound on the symbols and Cauchy–Schwarz.

Link (as in rounds 3a/12a/14a): `P3GridUnifLink` identifies the atom `Jw n u η*` with the Whittle information of
`θ_u = θ₀ + Δ_hu` at nuisance `η*`: `J_{h,ab}(θ_u) = (c_D/2)∫_{C_h}s_{θ_u,a}s_{θ_u,b}`, with the folded symbol
`s_{θ_u,a} = (∂_af_{θ_u,η*})_h/f_{θ_u,η*,h}` (`p3SymU`), `s ∈ L²(C_h)`.

Named inputs (class 2):
* `P3PcUnifDens`: the unfolded bounds (B1)–(B2) at `θ_u`, `|u| ≤ T`, nuisance `η*` (Assumptions A–B uniformly on `Θ'`;
  the structure `P3DensU` of round 15a with base density `f_{θ₀,η*}`);
* `P3PcUnifDiff`: differentiation under the lattice sum in `u` at `ω ∈ C_h` (the bounds of (B1)–(B2) as dominating
  functions): `∂_{u_a}F_{u,h} = Δ_{aa}(∂_af)_h`, `∂_{u_b}(∂_af)_h = Δ_{bb}(∂_a∂_bf)_h`.

Proved:
* `p3SymU_pert` (the displayed inequality of the proof of `prop:uniform`): with `r_u = F_{u,h}/F_{0,h} - 1`,
  `Δ_{aa}s_{θ_u,a} = ∂_{u_a}r_u/(1+r_u)`; `|r_u| ≤ ∑|u_b|M_b`, `|∂_{u_a}r_u - ∂_{u_a}r_0| ≤ ∑|u_b|M_aM_b` (mean value,
  `GaussianLean.R1.mvt_jet`), `1+r_u ≥ c` (`lem:fold`(1), `fold_ratio_bounds`), the bounds `|∂r| ≤ M_a`, `|∂²r| ≤ M_aM_b`
  (`lem:fold`(2), `fold_value_div_le`, `mEnv_add`), hence `|Δ_{aa}(s_{θ_u,a} - s_a)| ≤ CTM_a∑_bM_b`;
* `p3WhittleCont_of_link` (Whittle continuity): Gram perturbation (`abs_integral_mul_sub_le_env`) with
  `∫_{C_h}M_a² ≤ C` (e2) and `sup M_b → 0` (e3), the envelope system from `lem:pc-env` (`hypPcEnv_of_link`);
* `p3JwUnif_of_whittleCont`, `hypUniformWhittle_of_unif`: `HypUniformWhittle` from Whittle continuity, `thm:nuislan`(a),
  `thm:info` and `InfoUnif η*`;
* `P3_prop_uniform_paper` (**`prop:uniform`**, information part: `sup_{|u|≤T}{‖ΔI_h(θ_u)Δ - Γ‖ + ‖ΔJ_h(θ_u)Δ - Γ‖} → 0`);
* `P3_thm_grid_d_paper_uniform`: `thm:grid`(d) without `HypUniformWhittle` (on top of `P3_thm_grid_d_paper_global`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix

set_option linter.unusedSectionVars false

variable {d q r : ℕ} {M : P3Model q r}

/-! ### Definitions, link and named inputs -/

/-- The folded Whittle symbol `s_{θ_u,a} = (∂_af_{θ_u,η*})_h / f_{θ_u,η*,h}` at stage `n`. -/
noncomputable def p3SymU (h : ℕ → ℝ) (fu : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ)
    (du : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → (Fin d → ℝ) → ℝ) (ηs : P3Vec r) (n : ℕ) (u : Fin q → ℝ)
    (a : Fin q) (ω : Fin d → ℝ) : ℝ :=
  foldSum (h n) (du n u ηs a) ω / foldSum (h n) (fu n u ηs) ω

/-- The normalized envelope `M_a = Δ_{aa}m_{γ_a}` at stage `n`. -/
noncomputable def p3EnvN (M : P3Model q r) (h : ℕ → ℝ) (γ : Fin q → ℝ) (n : ℕ) (a : Fin q) (ω : Fin d → ℝ) : ℝ :=
  M.Δ n a * mEnv (h n) (γ a) ω

/-- **Structural link for `prop:uniform`** (Whittle part): the Whittle information at `θ_u = θ₀ + Δ_hu`, nuisance `η*`,
is `J_{h,ab}(θ_u) = (c_D/2)∫_{C_h}s_{θ_u,a}s_{θ_u,b}`, `s_{θ_u,a} ∈ L²(C_h)`. -/
structure P3GridUnifLink (G : P3Grid M) (ηs : P3Vec r) (h : ℕ → ℝ)
    (fu : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ)
    (du : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → (Fin d → ℝ) → ℝ) (cD : ℝ) : Prop where
  cD_nonneg : 0 ≤ cD
  memL2 : ∀ n u a, MemLp (p3SymU h fu du ηs n u a) 2 (volume.restrict (gridCube (d := d) (h n) 0))
  Jw_eq : ∀ n (u : P3Vec q) a b, G.Jw n u ηs a b = cD / 2 * ∫ ω in gridCube (d := d) (h n) 0,
    p3SymU h fu du ηs n (WithLp.ofLp u) a ω * p3SymU h fu du ηs n (WithLp.ofLp u) b ω

/-- **Named input: the unfolded bounds (B1)–(B2) at `θ_u`, `|u| ≤ T`, nuisance `η*`** (Assumptions A–B uniformly on
`Θ'`), in the form `P3DensU` with base density `f_{θ₀,η*}`; the bounds at `θ_u` are asked only for `n ≥ N(T)`
(eventually in `n`, as in the paper: `θ₀ + Δₙu ∈ Θ'` for large `n`; round-26 merge). -/
def P3PcUnifDens (fu : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ)
    (du : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → (Fin d → ℝ) → ℝ)
    (d2u : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → Fin q → (Fin d → ℝ) → ℝ) (γ : Fin q → ℝ) (ηs : P3Vec r) : Prop :=
  ∀ T : ℝ, ∃ c C A s : ℝ, ∃ N : ℕ,
    P3DensU fu du d2u (fun n => fu n 0 ηs) γ (fun n => {u | N ≤ n ∧ u ∈ Metric.closedBall 0 T}) {ηs} c C A s

/-- **Named input: differentiation under the lattice sum in `u`** at `ω ∈ C_h`, `|u| ≤ T` (the bounds of (B1)–(B2)
are the dominating functions): `∂_{u_a}F_{u,h} = Δ_{aa}(∂_af)_h`, `∂_{u_b}(∂_af)_h = Δ_{bb}(∂_a∂_bf)_h`. -/
def P3PcUnifDiff (M : P3Model q r) (h : ℕ → ℝ) (fu : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ)
    (du : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → (Fin d → ℝ) → ℝ)
    (d2u : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → Fin q → (Fin d → ℝ) → ℝ)
    (Df : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2f : ℕ → Fin q → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)) (ηs : P3Vec r) : Prop :=
  ∀ T : ℝ, ∀ᶠ n in atTop, ∀ ω ∈ gridCube (d := d) (h n) 0, ∀ v ∈ Metric.closedBall (0 : Fin q → ℝ) T,
    HasFDerivAt (fun w => foldSum (h n) (fu n w ηs) ω) (Df n v ω) v ∧
    (∀ a, Df n v ω (Pi.single a 1) = M.Δ n a * foldSum (h n) (du n v ηs a) ω) ∧
    ∀ a, HasFDerivAt (fun w => foldSum (h n) (du n w ηs a) ω) (D2f n a v ω) v ∧
      ∀ b, D2f n a v ω (Pi.single b 1) = M.Δ n b * foldSum (h n) (d2u n v ηs a b) ω

variable {h : ℕ → ℝ} {fu : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ}
  {du : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {d2u : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → Fin q → (Fin d → ℝ) → ℝ} {γ : Fin q → ℝ} {ηs : P3Vec r}
  {Df : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2f : ℕ → Fin q → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)}

/-! ### The symbol perturbation bound of the proof of `prop:uniform` -/

lemma foldOneConst_pos_of_densU {Us : ℕ → Set (Fin q → ℝ)} {c C A s : ℝ}
    (hD : P3DensU fu du d2u (fun n => fu n 0 ηs) γ Us {ηs} c C A s)
    {n : ℕ} (hh : 0 < h n) (hh1 : h n ≤ 1) : 0 < foldOneConst C s d := by
  have hblo : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ fu n 0 ηs ω := hD.base_lo n
  have hbhi : ∀ ω, fu n 0 ηs ω ≤ C * (1 + ‖ω‖) ^ (-s) := hD.base_hi n
  obtain ⟨l1, u1⟩ := fold_one hD.c_pos hblo hbhi hD.s_gt hh hh1 (0 : Fin d → ℝ)
  have hm := mEnv_pos (h n) s (0 : Fin d → ℝ)
  by_contra hK; push Not at hK
  nlinarith [mul_le_mul_of_nonneg_right hK hm.le, mul_pos hD.c_pos hm]

/-- **The symbol bound of the proof of `prop:uniform`**: with `K = A C₁/c`, `M_a = Δ_{aa}m_{γ_a}`, for `|v| ≤ T`,
`|Δ_{aa}s_a| ≤ KM_a` and `|Δ_{aa}(s_{θ_v,a} - s_a)| ≤ (C₁/c)(TK + K·TK)(∑_bM_b)M_a`. -/
lemma p3SymU_pert {Us : ℕ → Set (Fin q → ℝ)} {T c C A s : ℝ}
    (hD : P3DensU fu du d2u (fun n => fu n 0 ηs) γ Us {ηs} c C A s)
    {n : ℕ} (hUs : Metric.closedBall (0 : Fin q → ℝ) T ⊆ Us n) {ω : Fin d → ℝ} (hh : 0 < h n) (hh1 : h n ≤ 1) (hΔ : ∀ a, 0 ≤ M.Δ n a)
    (hdf : ∀ v ∈ Metric.closedBall (0 : Fin q → ℝ) T,
      HasFDerivAt (fun w => foldSum (h n) (fu n w ηs) ω) (Df n v ω) v ∧
      (∀ a, Df n v ω (Pi.single a 1) = M.Δ n a * foldSum (h n) (du n v ηs a) ω) ∧
      ∀ a, HasFDerivAt (fun w => foldSum (h n) (du n w ηs a) ω) (D2f n a v ω) v ∧
        ∀ b, D2f n a v ω (Pi.single b 1) = M.Δ n b * foldSum (h n) (d2u n v ηs a b) ω)
    {v : Fin q → ℝ} (hv : v ∈ Metric.closedBall (0 : Fin q → ℝ) T) (a : Fin q) :
    |M.Δ n a * p3SymU h fu du ηs n 0 a ω| ≤ A * (foldOneConst C s d / c) * p3EnvN M h γ n a ω ∧
    |M.Δ n a * p3SymU h fu du ηs n v a ω - M.Δ n a * p3SymU h fu du ηs n 0 a ω| ≤
      foldOneConst C s d / c * (T * (A * (foldOneConst C s d / c)) +
        A * (foldOneConst C s d / c) * (T * (A * (foldOneConst C s d / c)))) *
        (∑ b, p3EnvN M h γ n b ω) * p3EnvN M h γ n a ω := by
  have hC1 := foldOneConst_pos_of_densU hD hh hh1
  set C1 := foldOneConst C s d with hC1def
  set K := A * (C1 / c) with hKdef
  have hc := hD.c_pos
  have hK : 0 ≤ K := mul_nonneg hD.A_nonneg (div_nonneg hC1.le hc.le)
  have hT : 0 ≤ T := (norm_nonneg v).trans (mem_closedBall_zero_iff.1 hv)
  have h0mem : (0 : Fin q → ℝ) ∈ Metric.closedBall (0 : Fin q → ℝ) T := Metric.mem_closedBall_self hT
  have hηs : ηs ∈ ({ηs} : Set (P3Vec r)) := Set.mem_singleton ηs
  have hblo : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ fu n 0 ηs ω := hD.base_lo n
  have hbhi : ∀ ω, fu n 0 ηs ω ≤ C * (1 + ‖ω‖) ^ (-s) := hD.base_hi n
  set F0 := foldSum (h n) (fu n 0 ηs) ω with hF0def
  have hE : ∀ b, 0 ≤ p3EnvN M h γ n b ω := fun b => mul_nonneg (hΔ b) (mEnv_nonneg _ _ _)
  have hratio : ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) T,
      0 < F0 ∧ c / C1 ≤ foldSum (h n) (fu n w ηs) ω / F0 := fun w hw => by
    obtain ⟨p, l, -⟩ := fold_ratio_bounds hc (hD.lo n w (hUs hw) ηs hηs) (hD.hi n w (hUs hw) ηs hηs) hblo hbhi hD.s_gt hh hh1 ω
    exact ⟨p, l⟩
  have hF0 : 0 < F0 := (hratio 0 h0mem).1
  have hFw : ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) T, 0 < foldSum (h n) (fu n w ηs) ω := fun w hw => by
    have h1 := (hratio w hw).2
    have h2 : 0 < foldSum (h n) (fu n w ηs) ω / F0 := lt_of_lt_of_le (div_pos hc hC1) h1
    have := mul_pos h2 hF0
    rwa [div_mul_cancel₀ _ hF0.ne'] at this
  have hP1 : ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) T, ∀ b,
      |foldSum (h n) (du n w ηs b) ω / F0| ≤ K * mEnv (h n) (γ b) ω := fun w hw b =>
    fold_value_div_le hc (hD.lo n w (hUs hw) ηs hηs) (hD.hi n w (hUs hw) ηs hηs) hblo hbhi hD.s_gt (hD.γ_nonneg b) hh hh1
      hD.A_nonneg (hD.d1 n w (hUs hw) ηs hηs b) ω
  have hP2 : ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) T, ∀ b,
      |foldSum (h n) (d2u n w ηs a b) ω / F0| ≤ K * (mEnv (h n) (γ a) ω * mEnv (h n) (γ b) ω) := fun w hw b => by
    have := fold_value_div_le hc (hD.lo n w (hUs hw) ηs hηs) (hD.hi n w (hUs hw) ηs hηs) hblo hbhi hD.s_gt
      (add_nonneg (hD.γ_nonneg a) (hD.γ_nonneg b)) hh hh1 hD.A_nonneg (hD.d2 n w (hUs hw) ηs hηs a b) ω
    rwa [mEnv_add] at this
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ Metric.closedBall (0 : Fin q → ℝ) T := fun t ht =>
    (convex_closedBall (0 : Fin q → ℝ) T).smul_mem_of_zero_mem h0mem hv ht
  -- `|r_v| ≤ ∑|v_b|KM_b`
  have hR : |F0⁻¹ * foldSum (h n) (fu n v ηs) ω - F0⁻¹ * F0| ≤ ∑ b, |v b| * (K * p3EnvN M h γ n b ω) :=
    GaussianLean.R1.mvt_jet (fun w => F0⁻¹ * foldSum (h n) (fu n w ηs) ω) (fun w => F0⁻¹ • Df n w ω)
      (Metric.closedBall 0 T) v hseg (fun w hw => (hdf w hw).1.const_mul F0⁻¹) (fun b => K * p3EnvN M h γ n b ω)
      (fun w hw b => by
        rw [show (F0⁻¹ • Df n w ω) (Pi.single b 1) = F0⁻¹ * Df n w ω (Pi.single b 1) from rfl, (hdf w hw).2.1 b]
        have e : F0⁻¹ * (M.Δ n b * foldSum (h n) (du n w ηs b) ω) =
            M.Δ n b * (foldSum (h n) (du n w ηs b) ω / F0) := by rw [div_eq_mul_inv]; ring
        rw [e, abs_mul, abs_of_nonneg (hΔ b)]
        calc M.Δ n b * |foldSum (h n) (du n w ηs b) ω / F0| ≤ M.Δ n b * (K * mEnv (h n) (γ b) ω) :=
              mul_le_mul_of_nonneg_left (hP1 w hw b) (hΔ b)
          _ = K * p3EnvN M h γ n b ω := by unfold p3EnvN; ring)
  -- `|∂_ar_v - ∂_ar_0| ≤ ∑|v_b|KM_aM_b`
  have hPa : |F0⁻¹ * M.Δ n a * foldSum (h n) (du n v ηs a) ω - F0⁻¹ * M.Δ n a * foldSum (h n) (du n 0 ηs a) ω| ≤
      ∑ b, |v b| * (K * (p3EnvN M h γ n a ω * p3EnvN M h γ n b ω)) :=
    GaussianLean.R1.mvt_jet (fun w => F0⁻¹ * M.Δ n a * foldSum (h n) (du n w ηs a) ω)
      (fun w => (F0⁻¹ * M.Δ n a) • D2f n a w ω) (Metric.closedBall 0 T) v hseg
      (fun w hw => ((hdf w hw).2.2 a).1.const_mul (F0⁻¹ * M.Δ n a))
      (fun b => K * (p3EnvN M h γ n a ω * p3EnvN M h γ n b ω))
      (fun w hw b => by
        rw [show ((F0⁻¹ * M.Δ n a) • D2f n a w ω) (Pi.single b 1) = (F0⁻¹ * M.Δ n a) * D2f n a w ω (Pi.single b 1) from rfl,
          ((hdf w hw).2.2 a).2 b]
        have e : F0⁻¹ * M.Δ n a * (M.Δ n b * foldSum (h n) (d2u n w ηs a b) ω) =
            (M.Δ n a * M.Δ n b) * (foldSum (h n) (d2u n w ηs a b) ω / F0) := by rw [div_eq_mul_inv]; ring
        rw [e, abs_mul, abs_of_nonneg (mul_nonneg (hΔ a) (hΔ b))]
        calc M.Δ n a * M.Δ n b * |foldSum (h n) (d2u n w ηs a b) ω / F0| ≤
              M.Δ n a * M.Δ n b * (K * (mEnv (h n) (γ a) ω * mEnv (h n) (γ b) ω)) :=
              mul_le_mul_of_nonneg_left (hP2 w hw b) (mul_nonneg (hΔ a) (hΔ b))
          _ = K * (p3EnvN M h γ n a ω * p3EnvN M h γ n b ω) := by unfold p3EnvN; ring)
  have hvb : ∀ b, |v b| ≤ T := fun b => by
    have := norm_le_pi_norm v b
    rw [Real.norm_eq_abs] at this
    exact this.trans (mem_closedBall_zero_iff.1 hv)
  set SE := ∑ b, p3EnvN M h γ n b ω with hSE
  have hSE0 : 0 ≤ SE := Finset.sum_nonneg fun b _ => hE b
  have hs1 : ∑ b, |v b| * (K * p3EnvN M h γ n b ω) ≤ T * K * SE := by
    rw [hSE, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => by
      have := mul_le_mul_of_nonneg_right (hvb b) (mul_nonneg hK (hE b)); linarith
  have hs2 : ∑ b, |v b| * (K * (p3EnvN M h γ n a ω * p3EnvN M h γ n b ω)) ≤
      T * K * SE * p3EnvN M h γ n a ω := by
    rw [hSE, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ => by
      have := mul_le_mul_of_nonneg_right (hvb b) (mul_nonneg hK (mul_nonneg (hE a) (hE b))); linarith
  -- `Δ_{aa}s_{θ_w,a} = ∂_ar_w/(1+r_w)`
  have hsym : ∀ w ∈ Metric.closedBall (0 : Fin q → ℝ) T, M.Δ n a * p3SymU h fu du ηs n w a ω =
      (F0⁻¹ * M.Δ n a * foldSum (h n) (du n w ηs a) ω) / (F0⁻¹ * foldSum (h n) (fu n w ηs) ω) := fun w hw => by
    unfold p3SymU
    have h1 := (hFw w hw).ne'
    field_simp
  have hx0 : |F0⁻¹ * M.Δ n a * foldSum (h n) (du n 0 ηs a) ω| ≤ K * p3EnvN M h γ n a ω := by
    have e : F0⁻¹ * M.Δ n a * foldSum (h n) (du n 0 ηs a) ω = M.Δ n a * (foldSum (h n) (du n 0 ηs a) ω / F0) := by
      rw [div_eq_mul_inv]; ring
    rw [e, abs_mul, abs_of_nonneg (hΔ a)]
    calc M.Δ n a * |foldSum (h n) (du n 0 ηs a) ω / F0| ≤ M.Δ n a * (K * mEnv (h n) (γ a) ω) :=
          mul_le_mul_of_nonneg_left (hP1 0 h0mem a) (hΔ a)
      _ = K * p3EnvN M h γ n a ω := by unfold p3EnvN; ring
  have hs0 : M.Δ n a * p3SymU h fu du ηs n 0 a ω = F0⁻¹ * M.Δ n a * foldSum (h n) (du n 0 ηs a) ω := by
    rw [hsym 0 h0mem, ← hF0def, inv_mul_cancel₀ hF0.ne', div_one]
  refine ⟨by rw [hs0]; exact hx0, ?_⟩
  rw [hs0, hsym v hv]
  have hy : c / C1 ≤ F0⁻¹ * foldSum (h n) (fu n v ηs) ω := by
    exact ((hratio v hv).2).trans_eq (div_eq_inv_mul _ _)
  have hq := abs_div_sub_le_of_le (x := F0⁻¹ * M.Δ n a * foldSum (h n) (du n v ηs a) ω)
    (x0 := F0⁻¹ * M.Δ n a * foldSum (h n) (du n 0 ηs a) ω) (div_pos hc hC1) hy
  rw [inv_mul_cancel₀ hF0.ne'] at hR
  have hnum : |F0⁻¹ * M.Δ n a * foldSum (h n) (du n v ηs a) ω - F0⁻¹ * M.Δ n a * foldSum (h n) (du n 0 ηs a) ω| +
      |F0⁻¹ * M.Δ n a * foldSum (h n) (du n 0 ηs a) ω| * |F0⁻¹ * foldSum (h n) (fu n v ηs) ω - 1| ≤
      T * K * SE * p3EnvN M h γ n a ω + K * p3EnvN M h γ n a ω * (T * K * SE) :=
    add_le_add (hPa.trans hs2) (mul_le_mul hx0 (hR.trans hs1) (abs_nonneg _) (mul_nonneg hK (hE a)))
  refine hq.trans ?_
  rw [div_div_eq_mul_div, mul_comm _ C1, mul_div_assoc]
  calc C1 * ((|F0⁻¹ * M.Δ n a * foldSum (h n) (du n v ηs a) ω - F0⁻¹ * M.Δ n a * foldSum (h n) (du n 0 ηs a) ω| +
        |F0⁻¹ * M.Δ n a * foldSum (h n) (du n 0 ηs a) ω| * |F0⁻¹ * foldSum (h n) (fu n v ηs) ω - 1|) / c) ≤
        C1 * ((T * K * SE * p3EnvN M h γ n a ω + K * p3EnvN M h γ n a ω * (T * K * SE)) / c) := by gcongr
    _ = _ := by ring

/-! ### Whittle continuity and `HypUniformWhittle` -/

variable {G : P3Grid M} {cD Ae : ℝ}

/-- **Whittle continuity** (proof of `prop:uniform`, "Whittle information"): uniformly on `|u| ≤ T`,
`Δ{J_h(θ_u,η*) - J_h(θ₀,η*)}Δ → 0`, from the symbol bound `p3SymU_pert`, Cauchy–Schwarz
(`abs_integral_mul_sub_le_env`) and (e2)–(e3) of the envelope system. -/
theorem p3WhittleCont_of_link (U : P3GridUnifLink G ηs h fu du cD) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hΔ : ∀ n a, 0 ≤ M.Δ n a)
    (hES : ∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) Ae)
    (hdens : P3PcUnifDens fu du d2u γ ηs) (hdiff : P3PcUnifDiff M h fu du d2u Df D2f ηs) :
    ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ a b,
      |P3norm (M.Δ n) (G.Jw n u ηs - G.Jw n 0 ηs) a b| ≤ ε := by
  intro T ε hε
  obtain ⟨c, C, A, s, N, hD⟩ := hdens T
  have hC1 := foldOneConst_pos_of_densU hD (hh 0) (hh1 0)
  set C1 := foldOneConst C s d
  set K := A * (C1 / c) with hKdef
  have hK : 0 ≤ K := mul_nonneg hD.A_nonneg (div_nonneg hC1.le hD.c_pos.le)
  set Bc := C1 / c * (T * K + K * (T * K)) with hBc
  choose Ca hCa using fun a => (hES a).e2
  set Ce := ∑ a, |Ca a| with hCe
  have hCe0 : 0 ≤ Ce := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hCa' : ∀ a n, (M.Δ n a) ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (γ a) ω ^ 2 ≤ Ce := fun a n =>
    (hCa a n).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun a => |Ca a|)
      (fun a _ => abs_nonneg _) (Finset.mem_univ a)))
  set X := cD * (2 * K + 1) * Ce with hX
  have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg U.cD_nonneg (by linarith)) hCe0
  set δ := min 1 (ε / (X + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / (X + 1) := min_le_right _ _
  set ε' := δ / (|Bc| * q + 1) with hε'
  have hε'0 : 0 < ε' := div_pos hδ0 (by positivity)
  filter_upwards [hdiff T, Filter.eventually_all.2 fun a => (hES a).e3b ε' hε'0, Filter.eventually_ge_atTop N]
    with n hn he3 hNn u hu a b
  set v := WithLp.ofLp u with hvdef
  have hv : v ∈ Metric.closedBall (0 : Fin q → ℝ) T := mem_closedBall_zero_iff.2 ((norm_ofLp_le_euclid u).trans hu)
  have hT : 0 ≤ T := (norm_nonneg u).trans hu
  set μ := volume.restrict (gridCube (d := d) (h n) 0)
  have hI : ∀ w : Fin q → ℝ, ∫ ω in gridCube (d := d) (h n) 0,
      (M.Δ n a * p3SymU h fu du ηs n w a ω) * (M.Δ n b * p3SymU h fu du ηs n w b ω) =
      M.Δ n a * M.Δ n b * ∫ ω in gridCube (d := d) (h n) 0, p3SymU h fu du ηs n w a ω * p3SymU h fu du ηs n w b ω :=
    fun w => by rw [← integral_const_mul]; congr 1; ext ω; ring
  have hid : P3norm (M.Δ n) (G.Jw n u ηs - G.Jw n 0 ηs) a b = cD / 2 *
      ((∫ ω in gridCube (d := d) (h n) 0, (M.Δ n a * p3SymU h fu du ηs n v a ω) * (M.Δ n b * p3SymU h fu du ηs n v b ω)) -
       ∫ ω in gridCube (d := d) (h n) 0, (M.Δ n a * p3SymU h fu du ηs n 0 a ω) * (M.Δ n b * p3SymU h fu du ηs n 0 b ω)) := by
    rw [P3norm_apply, Matrix.sub_apply, U.Jw_eq, U.Jw_eq, hI, hI, WithLp.ofLp_zero]; ring
  have hEn : ∀ c' (ω : Fin d → ℝ), 0 ≤ p3EnvN M h γ n c' ω := fun c' ω => mul_nonneg (hΔ n c') (mEnv_nonneg _ _ _)
  have hSEle : ∀ ω, Bc * ∑ b', p3EnvN M h γ n b' ω ≤ δ := fun ω => by
    have h1 : ∑ b', p3EnvN M h γ n b' ω ≤ q * ε' := by
      calc ∑ b', p3EnvN M h γ n b' ω ≤ ∑ _b' : Fin q, ε' := Finset.sum_le_sum fun b' _ => he3 b' ω
        _ = q * ε' := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : Bc * ∑ b', p3EnvN M h γ n b' ω ≤ |Bc| * (q * ε') :=
      mul_le_mul (le_abs_self _) h1 (Finset.sum_nonneg fun b' _ => hEn b' ω) (abs_nonneg _)
    have h3 : |Bc| * (q * ε') = δ * (|Bc| * q / (|Bc| * q + 1)) := by rw [hε']; field_simp
    have h4 : |Bc| * q / (|Bc| * q + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hpt : ∀ c' ω, ω ∈ gridCube (d := d) (h n) 0 →
      |M.Δ n c' * p3SymU h fu du ηs n 0 c' ω| ≤ K * p3EnvN M h γ n c' ω ∧
      |M.Δ n c' * p3SymU h fu du ηs n v c' ω - M.Δ n c' * p3SymU h fu du ηs n 0 c' ω| ≤ δ * p3EnvN M h γ n c' ω :=
    fun c' ω hω => by
      obtain ⟨h1, h2⟩ := p3SymU_pert (Df := Df) (D2f := D2f) hD (fun _ hw => ⟨hNn, hw⟩) (hh n) (hh1 n) (hΔ n) (hn ω hω) hv c'
      exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (hSEle ω) (hEn c' ω))⟩
  have hint : ∀ c', Integrable (fun ω => p3EnvN M h γ n c' ω ^ 2) μ := fun c' =>
    integrableOn_gridCube ((continuous_const.mul (continuous_mEnv _ _)).pow 2) _ _
  have hiS : ∀ w, Integrable (fun ω => (M.Δ n a * p3SymU h fu du ηs n w a ω) *
      (M.Δ n b * p3SymU h fu du ηs n w b ω)) μ := fun w =>
    ((U.memL2 n w a).const_mul (M.Δ n a)).integrable_mul ((U.memL2 n w b).const_mul (M.Δ n b))
  have hG := abs_integral_mul_sub_le_env (ν := μ) hK hδ0.le (hiS v) (hiS 0) (hint a) (hint b)
    (ae_restrict_of_forall_mem (gridCube_measurable _ _) fun ω hω =>
      ⟨hEn a ω, hEn b ω, (hpt a ω hω).1, (hpt b ω hω).1, (hpt a ω hω).2, (hpt b ω hω).2⟩)
  have hIa : ∀ c', 0 ≤ ∫ ω, p3EnvN M h γ n c' ω ^ 2 ∂μ ∧ ∫ ω, p3EnvN M h γ n c' ω ^ 2 ∂μ ≤ Ce := fun c' => by
    refine ⟨integral_nonneg fun ω => sq_nonneg _, ?_⟩
    have e : ∫ ω, p3EnvN M h γ n c' ω ^ 2 ∂μ = (M.Δ n c') ^ 2 * ∫ ω in gridCube (d := d) (h n) 0,
        mEnv (h n) (γ c') ω ^ 2 := by
      rw [← integral_const_mul]; congr 1; ext ω; unfold p3EnvN; ring
    rw [e]; exact hCa' c' n
  rw [hid, abs_mul, abs_of_nonneg (div_nonneg U.cD_nonneg two_pos.le)]
  have hsum : ∫ ω, p3EnvN M h γ n a ω ^ 2 ∂μ + ∫ ω, p3EnvN M h γ n b ω ^ 2 ∂μ ≤ 2 * Ce := by
    linarith [(hIa a).2, (hIa b).2]
  have hsum0 : 0 ≤ ∫ ω, p3EnvN M h γ n a ω ^ 2 ∂μ + ∫ ω, p3EnvN M h γ n b ω ^ 2 ∂μ := by
    linarith [(hIa a).1, (hIa b).1]
  have hfac : δ * (2 * K + δ) / 2 ≤ δ * (2 * K + 1) / 2 := by gcongr
  have hstep : |(∫ ω in gridCube (d := d) (h n) 0, (M.Δ n a * p3SymU h fu du ηs n v a ω) *
      (M.Δ n b * p3SymU h fu du ηs n v b ω)) - ∫ ω in gridCube (d := d) (h n) 0,
      (M.Δ n a * p3SymU h fu du ηs n 0 a ω) * (M.Δ n b * p3SymU h fu du ηs n 0 b ω)| ≤
      δ * (2 * K + 1) / 2 * (2 * Ce) :=
    hG.trans (mul_le_mul hfac hsum hsum0 (by positivity))
  have hXδ : X * δ ≤ ε := by
    calc X * δ ≤ X * (ε / (X + 1)) := mul_le_mul_of_nonneg_left hδε hX0
      _ = ε * (X / (X + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) hε.le
      _ = ε := mul_one ε
  calc cD / 2 * |_| ≤ cD / 2 * (δ * (2 * K + 1) / 2 * (2 * Ce)) :=
        mul_le_mul_of_nonneg_left hstep (div_nonneg U.cD_nonneg two_pos.le)
    _ = X * δ / 2 := by rw [hX]; ring
    _ ≤ ε := by linarith

/-- **Uniform Whittle information approximation at `η*`** (relative to `Γₙ = Γₙ(η₀)`): from Whittle continuity,
`thm:nuislan`(a) (`Δ{J_h(η*) - J_h(η₀)}Δ → 0`) and `thm:info` (`Δ(I_h - J_h)Δ → 0` at `η₀`). -/
theorem p3JwUnif_of_whittleCont
    (hW : ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ a b,
      |P3norm (M.Δ n) (G.Jw n u ηs - G.Jw n 0 ηs) a b| ≤ ε)
    (hWN : Tendsto (fun n => P3norm (M.Δ n) (G.Jw n 0 ηs - G.Jw n 0 M.η0)) atTop (𝓝 0))
    (hI0 : Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 M.η0 - G.Jw n 0 M.η0)) atTop (𝓝 0)) :
    ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ i j,
      |(P3norm (M.Δ n) (G.Jw n u ηs) - M.Γn n M.η0) i j| ≤ ε := by
  intro T ε hε
  filter_upwards [hW T (ε / 3) (by positivity), eventually_entry_le_of_tendsto hWN (ε := ε / 3) (by positivity),
    eventually_entry_le_of_tendsto hI0 (ε := ε / 3) (by positivity)] with n h1 h2 h3 u hu i j
  have e : (P3norm (M.Δ n) (G.Jw n u ηs) - M.Γn n M.η0) i j =
      P3norm (M.Δ n) (G.Jw n u ηs - G.Jw n 0 ηs) i j + P3norm (M.Δ n) (G.Jw n 0 ηs - G.Jw n 0 M.η0) i j -
        P3norm (M.Δ n) (M.Info n 0 M.η0 - G.Jw n 0 M.η0) i j := by
    simp only [P3norm_apply, Matrix.sub_apply, P3Model.Γn]; ring
  rw [e]
  have a1 := abs_le.1 (h1 u hu i j); have a2 := abs_le.1 (h2 i j); have a3 := abs_le.1 (h3 i j)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **`HypUniformWhittle` from the uniform approximations** of the exact (`InfoUnif η*`) and the Whittle information. -/
theorem hypUniformWhittle_of_unif {nobs : ℕ → ℝ}
    (hJ : ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ i j,
      |(P3norm (M.Δ n) (G.Jw n u ηs) - M.Γn n M.η0) i j| ≤ ε)
    (hIU : M.InfoUnif ηs) : G.HypUniformWhittle nobs ηs := by
  intro _ T ε hε
  filter_upwards [hJ T (ε / 2) (by positivity), hIU T (ε / 2) (by positivity)] with n h1 h2 u hu i j
  have e : P3norm (M.Δ n) (G.Jw n u ηs - M.Info n u ηs) i j =
      (P3norm (M.Δ n) (G.Jw n u ηs) - M.Γn n M.η0) i j - (P3norm (M.Δ n) (M.Info n u ηs) - M.Γn n M.η0) i j := by
    simp only [P3norm_apply, Matrix.sub_apply]; ring
  rw [e]
  have a1 := abs_le.1 (h1 u hu i j); have a2 := abs_le.1 (h2 u hu i j)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Restated Part 3 statements without `HypUniformWhittle` -/

open P3Model P3Grid ProbabilityTheory GaussianLean.Skeleton.LK

variable {f : (Fin d → ℝ) → ℝ} {g : Fin q → (Fin d → ℝ) → ℝ} {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
  {s A : ℝ} {F : FinRep q (P3Vec r) M.N} {Fh : ℝ → (EuclideanSpace ℝ (Fin d)) → ℝ}
  {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {node : ∀ n, Fin (F.K n) → (EuclideanSpace ℝ (Fin d))}
  {lam : ∀ n, Fin (F.K n) → ℝ} {Cs : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))} {rc Cd CF Mx Cg : ℝ}
  {𝒰 : ℕ → Set (Fin q → ℝ)} {f0 : ℕ → (Fin d → ℝ) → ℝ}
  {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- `HypUniformWhittle` at `η* ∈ H` **derived** from the paper's hypotheses (the assembly used below):
Whittle continuity (`p3WhittleCont_of_link`, envelope system from `hypPcEnv_of_link`), `thm:info`
(`P3_thm_info_paper_info`), `HypWhittleNuis` at `η*`, and `InfoUnif η*` (`p3InfoUnif_of_paperHyps`). -/
theorem hypUniformWhittle_of_paperHyps (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    {cDu : ℝ} (U : P3GridUnifLink G ηs h fu du cDu) (hdens : P3PcUnifDens fu du d2u γ ηs)
    (hdiff : P3PcUnifDiff M h fu du d2u Df D2f ηs)
    (nobs : ℕ → ℝ) (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (H : Set (P3Vec r)) (hH : G.AssH H) (hnv : G.HypNuisVerif nobs H) (hwn : G.HypWhittleNuis H) (hηs : ηs ∈ H) :
    G.HypUniformWhittle nobs ηs ∧ ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ i j,
      |(P3norm (M.Δ n) (M.Info n u ηs) - M.Γn n M.η0) i j| ≤ ε ∧
      |(P3norm (M.Δ n) (G.Jw n u ηs) - M.Γn n M.η0) i j| ≤ ε := by
  have hW := p3WhittleCont_of_link U L.hh L.hh1 (Δ_nonneg_of_normJ hnorm)
    (LI.envSys_conc (hypPcEnv_of_link L hnorm hA hC1)) hdens hdiff
  have hJ := p3JwUnif_of_whittleCont hW (hwn hH ηs hηs) (P3_thm_info_paper_info hc.toP3IsCovAt L LI hin hnorm hA hC1)
  have hcfield := p3LkMain_c_of_paperHyps hc h0
      (hcond_of_p3RepMatches hM h0.η₀_eq fun n η => hc.SigN_pd n 0 η) hac
  have hIU := p3InfoUnif_of_paperHyps hc h0 hM (fun ηs hs => (hcfield ηs hs).1) ηs (hnv hH ηs hηs)
  refine ⟨hypUniformWhittle_of_unif hJ hIU, fun T ε hε => ?_⟩
  filter_upwards [hIU T ε hε, hJ T ε hε] with n h1 h2 u hu i j
  exact ⟨h1 u hu i j, h2 u hu i j⟩

/-- **`prop:uniform`** (information part) from the paper's hypotheses: for every `T`,
`sup_{|u|≤T}{‖Δ_hI_h(θ_u)Δ_h - Γ‖ + ‖Δ_hJ_h(θ_u)Δ_h - Γ‖} → 0`, `θ_u = (θ₀ + Δ_hu, η*)`, entrywise. The score part is
`thm:lk-main`(b) at `η*` (`P3Model.ScoreCubeWithin`, derived in `MLEJets.DeriveP23Paper`). -/
theorem P3_prop_uniform_paper (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hdes : P3ChristDesign Fh h Tg D rc Cd)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfin : G.AssAB M.η0 → P3PcFoldInput F M.Δ h γ node Cs 𝒰 {F.η₀} fu du d2u f0)
    {cDu : ℝ} (U : P3GridUnifLink G ηs h fu du cDu) (hdens : P3PcUnifDens fu du d2u γ ηs)
    (hdiff : P3PcUnifDiff M h fu du d2u Df D2f ηs)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1) (hC2 : G.AssC2 Γ)
    (H : Set (P3Vec r)) (hH : G.AssH H) (hnv : G.HypNuisVerif nobs H) (hwn : G.HypWhittleNuis H) (hηs : ηs ∈ H) :
    ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ i j,
      |(P3norm (M.Δ n) (M.Info n u ηs) - Γ) i j| ≤ ε ∧ |(P3norm (M.Δ n) (G.Jw n u ηs) - Γ) i j| ≤ ε := by
  have hΓn := (P3_thm_lan_paper_global hc.toP3IsCovAt h0 L LI hin LL hdes hfacts LS hfin nobs Γ hnorm hA hC1
    hC2).1
  have hU := (hypUniformWhittle_of_paperHyps hc h0 L LI hin U hdens hdiff nobs hM hac hnorm hA hC1 H hH hnv hwn
    hηs).2
  intro T ε hε
  filter_upwards [hU T (ε / 2) (by positivity),
    eventually_entry_le_of_tendsto (X := fun n => M.Γn n M.η0 - Γ) (by simpa using hΓn.sub_const Γ)
      (ε := ε / 2) (by positivity)] with n h1 h2 u hu i j
  obtain ⟨b1, b2⟩ := h1 u hu i j
  have b3 := abs_le.1 (h2 i j)
  simp only [Matrix.sub_apply] at b1 b2 b3 ⊢
  have a1 := abs_le.1 b1; have a2 := abs_le.1 b2
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **`thm:grid`(d)** without `HypUniformWhittle` (derived, `hypUniformWhittle_of_paperHyps`), on top of
`P3_thm_grid_d_paper_global`; new named inputs `P3PcUnifDens`, `P3PcUnifDiff` (link `P3GridUnifLink`). -/
theorem P3_thm_grid_d_paper_uniform (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hdes : P3ChristDesign Fh h Tg D rc Cd)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfin : G.AssAB M.η0 → P3PcFoldInput F M.Δ h γ node Cs 𝒰 {F.η₀} fu du d2u f0)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hη₀H : M.η0 ∈ H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) (hηs : ηs ∈ H)
    {cDu : ℝ} (U : P3GridUnifLink G ηs h fu du cDu) (hdens : P3PcUnifDens fu du d2u γ ηs)
    (hdiff : P3PcUnifDiff M h fu du d2u Df D2f ηs)
    (calU : ℕ → Set (P3Vec q)) (hconv : ∀ n, Convex ℝ (calU n))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n)
    (ut : ℕ → M.Ω → P3Vec q) (hpilot : P3OP (M.QM M.η0) ut)
    (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
    (hIh : Ihat = (fun n ω => M.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => G.Jw n (ut n ω) ηs))
    (T : ℕ → M.Ω → P3Vec q) (hT : M.IsOneStep ηs calU ut Ihat T) :
    ∀ η ∈ H, M.Expand T η ∧ ((∀ n, AEMeasurable (T n) (M.QM η)) →
      TendstoInDistribution T atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ⁻¹)) :=
  P3_thm_grid_d_paper_global hc h0 L LI hin LL hdes hfacts LS hfin nobs Γ hM hac hnorm hA hC1 hC2 H hH hη₀H hnv hwn
    ηs hηs calU hconv hballs
    (hypUniformWhittle_of_paperHyps hc h0 L LI hin U hdens hdiff nobs hM hac hnorm hA hC1 H hH hnv hwn hηs).1
    ut hpilot Ihat hIh T hT

end MLEJets.Bridge
