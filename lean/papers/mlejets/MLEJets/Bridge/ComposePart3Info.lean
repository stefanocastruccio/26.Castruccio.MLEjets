import MLEJets.Bridge.ComposePart3Env
import MLEJets.KLIdent
import GaussianLean.Matrices.WhitenedTrace
import GaussianLean.GaussianMeasures.KLMap

/-!
# Part 3 (grids): links for `lem:pc-info` and `lem:pc-K`; `HypPcInfo`, `HypPcK` derived

The named hypotheses `HypPcInfo : normJ → envSys → symb → Δ(I - J)Δ → 0` and
`HypPcK U : AssABunif → AssD U → (K) on U` of `MLEJets.Skeleton.Part3` are implications between opaque atoms.
As in `MLEJets.Bridge.ComposePart3Env` (round 3a), links identify the atoms with concrete statements:

* `P3GridInfoLink` (for `lem:pc-info`, known smoothness, symbols `s_a = (∂_a f)_h / f_h`, `p3Sym`):
  `J_{h,ab} = (c_D/2)∫_{C_h} s_a s_b` (`c_D = |D|/(2π)^d`), `s_a ∈ L²(C_h)`, and the converses of the round 3a
  link: `envSys` gives (e1)–(e4) for `(m_{γ_a}, Δ_{h,aa})`, `symb` gives the folded bounds `P3PcSymbA`.
  The information is `I_{ab} = ½tr(Σ⁻¹Σ'_aΣ⁻¹Σ'_b)` (`P3IsCovAt.Info_eq`, `lem:trace`).
* `P3GridKLink` (for `lem:pc-K`): `idInt n u = ∫_{C_h} r_u²`, `1 + r_u = f_{u,h}/f_{0,h}` (`p3RInt`).

Named inputs (class 2), each the exact consequence of an unformalized lemma of `supp/part3.tex`:

* `P3PcInfoInput` (`lem:pc-facts`(i)–(ii) with the Christoffel bound, upper; `lem:pc-lower`, lower, after the choice of
  `χ, η, δ, R, ρ` in the proof of `lem:pc-info`; the remainders `E_ρ` and `h^{2M-d}‖s‖²_∞` bounded by `C b²` for any
  `b ≥ sup m̄_u`), for `s = s_v`, `v = Δu`, under the hypotheses of `lem:pc-info` (envelope system, symbol bounds).
* `P3PcKLower` (`lem:pc-lower` for `s = r_u`, `η = ½`, after the choice of `δ, R, ρ` in the proof of `lem:pc-K`).
* `P3PcKSpec` (`1 + r_u ∈ [c,C]`: the spectrum condition `cΣ₀ ≤ Σ_u ≤ CΣ₀`).

Proved: `hypPcInfo_of_link` (proof of `lem:pc-info`: polarisation, Cauchy–Schwarz `W ≤ C|u|²` from the norming,
`sup m̄_u → 0` from (e3), choice of `ε`); `hypPcK_of_link` (proof of `lem:pc-K`: `prop:kl-ID`(a) without noise,
`kl_ID_a_noiseless`, and the divergences `kl_ID_klDiv` with the simultaneous diagonalisation
`exists_whiten_diag_bracket`). Restated: `P3_thm_info_paper_info`, `P3_thm_lan_paper_info`,
`P3_thm_nuislan_paper_info`, `P3_thm_mle_paper_info`, `P3_thm_grid_b_paper_info`, `P3_thm_grid_d_paper_info`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix

set_option linter.unusedSectionVars false

variable {d q : ℕ}

/-- The folded symbol `s_{a,h} = (∂_a f)_h / f_h` at stage `n`. -/
noncomputable def p3Sym (h : ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ) (n : ℕ) (a : Fin q)
    (ω : Fin d → ℝ) : ℝ :=
  foldSum (h n) (g a) ω / foldSum (h n) f ω

/-- `W_n(v) = ∫_{C_h} s_v²`, `s_v = ∑ v_a s_a`. -/
noncomputable def p3SymSq (h : ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ) (n : ℕ)
    (v : Fin q → ℝ) : ℝ :=
  ∫ ω in gridCube (d := d) (h n) 0, (∑ a, v a * p3Sym h f g n a ω) ^ 2

/-- `T_n(v) = tr(Σ⁻¹Σ'_vΣ⁻¹Σ'_v)`, `Σ'_v = ∑ v_aΣ'_a` (`= tr(S_vΠS_vΠ)` by `lem:trace`). -/
noncomputable def p3TrV {N : ℕ → ℕ} (Sig : ∀ n, P3Vec q → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (N n)) (Fin (N n)) ℝ) (n : ℕ) (v : Fin q → ℝ) : ℝ :=
  ((Sig n 0)⁻¹ * (∑ a, v a • dSig n a) * (Sig n 0)⁻¹ * (∑ a, v a • dSig n a)).trace

/-- **Named input for `lem:pc-info`**: the upper bound (`lem:pc-facts`(i)–(ii), Christoffel bound
`tr(S_vΠS_vΠ) ≤ ∫s_v²dμ ≤ (1+ε)c_D W + C₀∫_{C_h∩B(0,ρ₀(ε))} m̄_u²`) and the lower bound (`lem:pc-lower` with
`s = s_v`, `v = Δu`, after choosing `χ` (`eff(χ)` close to `1`), `η`, `δ`, `R`, `ρ`:
`tr(S_vΠS_vΠ) ≥ (1-ε)c_D W - ε|u|² - C(E_ρ + h^{2M-d}‖s_v‖²_∞)`), with `E_ρ` and `‖s_v‖_∞²` bounded by `Cb²` for any
`b ≥ sup m̄_u`, `m̄_u = ∑|u_a|Δ_{aa}m_{γ_a}`. -/
def P3PcInfoInput {N : ℕ → ℕ} (h : ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ) (γ : Fin q → ℝ)
    (Δ : ℕ → Fin q → ℝ) (Sig : ∀ n, P3Vec q → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (N n)) (Fin (N n)) ℝ) (cD : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ (u : Fin q → ℝ) (b : ℝ),
    (∀ ω : Fin d → ℝ, ∑ a, |u a| * (Δ n a * mEnv (h n) (γ a) ω) ≤ b) →
      p3TrV Sig dSig n (fun a => Δ n a * u a) ≤
          (1 + ε) * cD * p3SymSq h f g n (fun a => Δ n a * u a) + C * b ^ 2 ∧
        (1 - ε) * cD * p3SymSq h f g n (fun a => Δ n a * u a) - ε * ∑ a, u a ^ 2 - C * b ^ 2 ≤
          p3TrV Sig dSig n (fun a => Δ n a * u a)

/-- **Structural link for `lem:pc-info`** (known smoothness): Whittle information `J_{h,ab} = (c_D/2)∫_{C_h}s_as_b`,
`s_a ∈ L²(C_h)`; `envSys` and `symb` give their concrete forms (converses of `P3GridEnvLink.envSys`, `.symb`). -/
structure P3GridInfoLink {r : ℕ} {M : P3Model q r} (G : P3Grid M) (h : ℕ → ℝ) (f : (Fin d → ℝ) → ℝ)
    (g : Fin q → (Fin d → ℝ) → ℝ) (g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)
    (γ : Fin q → ℝ) (s A cD : ℝ) : Prop where
  cD_pos : 0 < cD
  memL2 : ∀ n a, MemLp (p3Sym h f g n a) 2 (volume.restrict (gridCube (d := d) (h n) 0))
  Jw_eq : ∀ n a b, G.Jw n 0 M.η0 a b =
    cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, p3Sym h f g n a ω * p3Sym h f g n b ω
  envSys_conc : G.envSys →
    ∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A
  symb_conc : G.symb → P3PcSymbA h f g g' γ s

/-! ### Algebra: quadratic forms -/

lemma quad_P3norm (δ : Fin q → ℝ) (X : Matrix (Fin q) (Fin q) ℝ) (u : Fin q → ℝ) :
    u ⬝ᵥ (P3norm δ X *ᵥ u) = ∑ a, ∑ b, (δ a * u a) * (δ b * u b) * X a b := by
  simp only [dotProduct, mulVec, P3norm_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma p3TrV_expand {N : ℕ → ℕ} (Sig : ∀ n, P3Vec q → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (N n)) (Fin (N n)) ℝ) (n : ℕ) (v : Fin q → ℝ) :
    p3TrV Sig dSig n v = ∑ a, ∑ b, v a * v b * ((Sig n 0)⁻¹ * dSig n a * (Sig n 0)⁻¹ * dSig n b).trace := by
  simp only [p3TrV, Matrix.sum_mul, trace_sum, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma p3SymSq_expand {h : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ} {g : Fin q → (Fin d → ℝ) → ℝ} {n : ℕ}
    (hm : ∀ a, MemLp (p3Sym h f g n a) 2 (volume.restrict (gridCube (d := d) (h n) 0))) (v : Fin q → ℝ) :
    p3SymSq h f g n v = ∑ a, ∑ b, v a * v b *
      ∫ ω in gridCube (d := d) (h n) 0, p3Sym h f g n a ω * p3Sym h f g n b ω := by
  have hpt : ∀ ω, (∑ a, v a * p3Sym h f g n a ω) ^ 2 =
      ∑ a, ∑ b, v a * v b * (p3Sym h f g n a ω * p3Sym h f g n b ω) := by
    intro ω; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hi : ∀ a b, Integrable (fun ω => v a * v b * (p3Sym h f g n a ω * p3Sym h f g n b ω))
      (volume.restrict (gridCube (d := d) (h n) 0)) := fun a b => ((hm a).integrable_mul (hm b)).const_mul _
  simp only [p3SymSq, hpt]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hi a b]
  exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _

variable {r : ℕ} {M : P3Model q r} {G : P3Grid M} {h : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ}
  {g : Fin q → (Fin d → ℝ) → ℝ} {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ : Fin q → ℝ} {s A cD : ℝ}
  {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- Cauchy–Schwarz with the norming `Δ_h = diag(J_h)^{-1/2}`: `c_D W_n(Δu) ≤ 2q|u|²`. -/
lemma cD_p3SymSq_le (L : P3GridInfoLink G h f g g' γ s A cD) (hnorm : G.normJ) (n : ℕ) (u : Fin q → ℝ) :
    cD * p3SymSq h f g n (fun a => M.Δ n a * u a) ≤ 2 * q * ∑ a, u a ^ 2 := by
  have hcD := L.cD_pos
  set μ := volume.restrict (gridCube (d := d) (h n) 0)
  set v : Fin q → ℝ := fun a => M.Δ n a * u a
  have hm := L.memL2 n
  have hss : ∀ a, Integrable (fun ω => p3Sym h f g n a ω * p3Sym h f g n a ω) μ :=
    fun a => (hm a).integrable_mul (hm a)
  -- the norming
  have hΔJ : ∀ a, M.Δ n a ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, p3Sym h f g n a ω * p3Sym h f g n a ω =
      2 / cD := by
    intro a
    obtain ⟨hJ, hΔ⟩ := hnorm n a
    have e := L.Jw_eq n a a
    have h2 : M.Δ n a ^ 2 = (G.Jw n 0 M.η0 a a)⁻¹ := by
      rw [hΔ, ← rpow_natCast, ← rpow_mul hJ.le]; norm_num; exact rpow_neg_one _
    have h3 : M.Δ n a ^ 2 * G.Jw n 0 M.η0 a a = 1 := by rw [h2]; exact inv_mul_cancel₀ hJ.ne'
    rw [e] at h3
    rw [eq_div_iff hcD.ne']
    linear_combination 2 * h3
  have hsumL : MemLp (fun ω => ∑ a, v a * p3Sym h f g n a ω) 2 μ :=
    memLp_finsetSum _ fun a _ => (hm a).const_mul (v a)
  have hpt : ∀ ω, (∑ a, v a * p3Sym h f g n a ω) ^ 2 ≤
      (q : ℝ) * ∑ a, v a ^ 2 * (p3Sym h f g n a ω * p3Sym h f g n a ω) := by
    intro ω
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => v a * p3Sym h f g n a ω)
    rw [Finset.card_univ, Fintype.card_fin] at this
    refine this.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  have h1 : p3SymSq h f g n v ≤ ∫ ω in gridCube (d := d) (h n) 0,
      (q : ℝ) * ∑ a, v a ^ 2 * (p3Sym h f g n a ω * p3Sym h f g n a ω) :=
    integral_mono hsumL.integrable_sq
      ((integrable_finsetSum _ fun a _ => (hss a).const_mul _).const_mul _) hpt
  rw [integral_const_mul, integral_finsetSum _ fun a _ => (hss a).const_mul _] at h1
  simp only [integral_const_mul] at h1
  have h4 : ∑ a, v a ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, p3Sym h f g n a ω * p3Sym h f g n a ω =
      (∑ a, u a ^ 2) * (2 / cD) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hΔJ a]; simp only [v]; ring
  rw [h4] at h1
  calc cD * p3SymSq h f g n v ≤ cD * ((q : ℝ) * ((∑ a, u a ^ 2) * (2 / cD))) :=
        mul_le_mul_of_nonneg_left h1 hcD.le
    _ = 2 * q * ∑ a, u a ^ 2 := by field_simp

/-- **`lem:pc-info`** under the link: `HypPcInfo` is derived from the named input `P3PcInfoInput`
(`lem:pc-facts`(i)–(ii) and `lem:pc-lower`), which may use the hypotheses of `lem:pc-info`. -/
theorem hypPcInfo_of_link (hc : P3IsCovAt M Sig dSig) (L : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD) :
    G.HypPcInfo := by
  intro hnorm henv hsymb
  have hE := L.envSys_conc henv
  have hI := hin hE (L.symb_conc hsymb)
  have hcD := L.cD_pos
  apply tendsto_zero_of_quad_tendsto
  · intro n i j
    rw [P3norm_apply, P3norm_apply, Matrix.sub_apply, Matrix.sub_apply, hc.Info_eq, of_apply, of_apply, L.Jw_eq, L.Jw_eq]
    have e1 : ((Sig n 0)⁻¹ * dSig n i * (Sig n 0)⁻¹ * dSig n j).trace =
        ((Sig n 0)⁻¹ * dSig n j * (Sig n 0)⁻¹ * dSig n i).trace := by
      rw [Matrix.mul_assoc _ (Sig n 0)⁻¹ (dSig n j), Matrix.mul_assoc _ (Sig n 0)⁻¹ (dSig n i), trace_mul_comm]
    have e2 : ∫ ω in gridCube (d := d) (h n) 0, p3Sym h f g n i ω * p3Sym h f g n j ω =
        ∫ ω in gridCube (d := d) (h n) 0, p3Sym h f g n j ω * p3Sym h f g n i ω := by
      congr 1; ext ω; ring
    rw [e1, e2]; ring
  intro u
  set Q := ∑ a, u a ^ 2
  set S := ∑ a, |u a|
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun a _ => abs_nonneg _
  -- the quadratic form is `(T - c_D W)/2`
  have hq : ∀ n, u ⬝ᵥ (P3norm (M.Δ n) (M.Info n 0 M.η0 - G.Jw n 0 M.η0) *ᵥ u) =
      (p3TrV Sig dSig n (fun a => M.Δ n a * u a) - cD * p3SymSq h f g n (fun a => M.Δ n a * u a)) / 2 := by
    intro n
    rw [quad_P3norm, p3TrV_expand, p3SymSq_expand (L.memL2 n), hc.Info_eq, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.sub_apply, of_apply, L.Jw_eq]; ring
  simp only [hq]
  rw [show (0 : ℝ) = 0 / 2 by norm_num]
  refine Tendsto.div_const ?_ 2
  rw [Metric.tendsto_nhds]
  intro η hη
  set ε := η / (4 * (2 * q * Q + Q + 1))
  have hε : 0 < ε := by positivity
  unfold P3PcInfoInput at hI
  obtain ⟨C, hC⟩ := hI ε hε
  set C' := |C|
  have hC' : 0 ≤ C' := abs_nonneg C
  set δ := min 1 (η / (4 * (C' * S ^ 2 + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ η / (4 * (C' * S ^ 2 + 1)) := min_le_right _ _
  have hsmall : C' * (S * δ) ^ 2 ≤ η / 4 := by
    have hδsq : δ ^ 2 ≤ δ := by nlinarith
    have h1 : C' * (S * δ) ^ 2 ≤ C' * S ^ 2 * (η / (4 * (C' * S ^ 2 + 1))) := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hδsq.trans hδ2) (by positivity)
    have h2 : C' * S ^ 2 * (η / (4 * (C' * S ^ 2 + 1))) ≤ η / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg S, mul_nonneg hC' (sq_nonneg S)]
    linarith
  have hεsum : ε * (2 * q * Q + Q) ≤ η / 4 := by
    have hpos : 0 < 4 * (2 * (q : ℝ) * Q + Q + 1) := by positivity
    have : ε * (4 * (2 * (q : ℝ) * Q + Q + 1)) = η := by simp only [ε]; field_simp
    nlinarith
  have he3 : ∀ᶠ n in atTop, ∀ a, ∀ ω : Fin d → ℝ, M.Δ n a * mEnv (h n) (γ a) ω ≤ δ := by
    rw [Filter.eventually_all]; intro a; exact (hE a).e3b δ hδ
  filter_upwards [hC, he3] with n hCn he3n
  have hb : ∀ ω : Fin d → ℝ, ∑ a, |u a| * (M.Δ n a * mEnv (h n) (γ a) ω) ≤ S * δ := by
    intro ω; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (he3n a ω) (abs_nonneg _)
  obtain ⟨hup, hlo⟩ := hCn u (S * δ) hb
  set W := p3SymSq h f g n (fun a => M.Δ n a * u a)
  set T := p3TrV Sig dSig n (fun a => M.Δ n a * u a)
  have hW0 : 0 ≤ W := integral_nonneg fun ω => sq_nonneg _
  have hWb : cD * W ≤ 2 * q * Q := cD_p3SymSq_le L hnorm n u
  have hcW : 0 ≤ cD * W := mul_nonneg hcD.le hW0
  have hCb : C * (S * δ) ^ 2 ≤ C' * (S * δ) ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
  have hCb' : -(C' * (S * δ) ^ 2) ≤ C * (S * δ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le C) (sq_nonneg (S * δ)); linarith
  have hεW : ε * (cD * W) ≤ ε * (2 * q * Q) := mul_le_mul_of_nonneg_left hWb hε.le
  have e1 : (1 + ε) * cD * W = cD * W + ε * (cD * W) := by ring
  have e2 : (1 - ε) * cD * W = cD * W - ε * (cD * W) := by ring
  have e3 : ε * (2 * q * Q) + ε * Q = ε * (2 * q * Q + Q) := by ring
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> nlinarith [hεW, hcW]

/-! ### `lem:pc-K` -/

/-- `tr(E_u²)` in the form `tr((Σ₀⁻¹Σ_u - I)²)`. -/
noncomputable def p3TrE {N : ℕ → ℕ} (Sig : ∀ n, P3Vec q → Matrix (Fin (N n)) (Fin (N n)) ℝ) (n : ℕ)
    (u : P3Vec q) : ℝ :=
  (((Sig n 0)⁻¹ * Sig n u - 1) * ((Sig n 0)⁻¹ * Sig n u - 1)).trace

/-- `∫_{C_h} r_u²` with `1 + r_u = f_{u,h}/f_{0,h}` (`fu n u` the density at `ϑ₀ + Δₙu`). -/
noncomputable def p3RInt (h : ℕ → ℝ) (fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ) (n : ℕ) (u : P3Vec q) : ℝ :=
  ∫ ω in gridCube (d := d) (h n) 0, (foldSum (h n) (fu n u) ω / foldSum (h n) (fu n 0) ω - 1) ^ 2

/-- **Structural link for `lem:pc-K`**: the atom `idInt` (Assumption D) is `∫_{C_h} r_u²`. -/
structure P3GridKLink (G : P3Grid M) (h : ℕ → ℝ) (fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ) : Prop where
  idInt_eq : ∀ n u, G.idInt n u = p3RInt h fu n u

/-- **Named input for `lem:pc-K`, lower bound**: `lem:pc-lower` with `s = r_u` (`v = u`), `η = ½`, after the choice
of `δ`, `R`, `ρ` in the proof of `lem:pc-K` (`E_ρ ≤ C_{ρ+r_L}`, `h^{2M-d}‖r_u‖²_∞ ≤ C`, uniform on `Uₙ`):
`tr(E_u²) ≥ κ{∫_{C_h}r_u² - ε|u|² - C}` with `κ = ¼c_χ > 0` and every `ε > 0`. -/
def P3PcKLower (G : P3Grid M) (h : ℕ → ℝ) (fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ)
    (Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (U : ℕ → Set (P3Vec q)) : Prop :=
  G.AssABunif → ∃ κ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n in atTop, ∀ u ∈ U n,
    κ * (p3RInt h fu n u - ε * ‖u‖ ^ 2 - C) ≤ p3TrE Sig n u

/-- **Named input for `lem:pc-K`, spectrum**: `1 + r_u ∈ [c,C]` gives `cΣ₀ ≤ Σ_u ≤ CΣ₀` on `Uₙ`. -/
def P3PcKSpec (G : P3Grid M) (Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (U : ℕ → Set (P3Vec q)) : Prop :=
  G.AssABunif → ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ x : Fin (M.N n) → ℝ,
    c * (x ⬝ᵥ (Sig n 0 *ᵥ x)) ≤ x ⬝ᵥ (Sig n u *ᵥ x) ∧ x ⬝ᵥ (Sig n u *ᵥ x) ≤ C * (x ⬝ᵥ (Sig n 0 *ᵥ x))

/-- **`lem:pc-K`** under the link: `HypPcK U` is derived (`prop:kl-ID`(a) without noise and `lem:kl-main`(a)), from
the named inputs `P3PcKLower` (`lem:pc-lower`) and `P3PcKSpec`. -/
theorem hypPcK_of_link (hc : P3IsCovAt M Sig dSig) {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}
    (K : P3GridKLink G h fu) (U : ℕ → Set (P3Vec q))
    (hlow : P3PcKLower G h fu Sig U) (hspec : P3PcKSpec G Sig U) : G.HypPcK U := by
  intro hAu hD
  obtain ⟨κ, hκ, hlow'⟩ := hlow hAu
  obtain ⟨c₀, C₀, hc₀, hbr⟩ := hspec hAu
  obtain ⟨c, C, hc', hDev⟩ := hD
  obtain ⟨Cε, hε⟩ := hlow' (c / 2) (by positivity)
  obtain ⟨c', hc'', C', hA⟩ := GaussianLean.R1.kl_ID_a_noiseless (P := U) (T := fun n u => p3TrE Sig n u)
    (Q := fun _ u => ‖u‖ ^ 2) (B := fun n u => G.idInt n u) (κ := fun _ _ => κ) (C₁ := max C Cε) hκ hc' (by
      filter_upwards [hDev, hε] with n h1 h2 u hu
      refine ⟨trace_inv_mul_sub_one_sq_nonneg (hc.Sig_pd n 0) (hc.Sig_pd n u), le_rfl, ?_, ?_⟩
      · have := h1 u hu; have := le_max_left C Cε; linarith
      · have h3 := h2 u hu
        rw [← K.idInt_eq] at h3
        have : κ * (G.idInt n u - c * ‖u‖ ^ 2 / 2 - max C Cε) ≤ κ * (G.idInt n u - c / 2 * ‖u‖ ^ 2 - Cε) :=
          mul_le_mul_of_nonneg_left (by have := le_max_right C Cε; linarith) hκ.le
        exact this.trans h3)
  set m := (1 / 2) / max ((Real.sqrt C₀ + 1) ^ 2) (C₀ ^ 2 * (Real.sqrt c₀⁻¹ + 1) ^ 2)
  have hm : 0 < m := by
    have : 0 < (Real.sqrt C₀ + 1) ^ 2 := by positivity
    exact div_pos (by norm_num) (lt_of_lt_of_le this (le_max_left _ _))
  refine ⟨m * c', m * C', by positivity, ?_⟩
  filter_upwards [hA, hbr] with n hAn hbrn u hu
  obtain ⟨B, lam, hB, hB0, hB1, hlam, hsum⟩ :=
    exists_whiten_diag_bracket (hc.Sig_pd n 0) (hc.Sig_pd n u) (hbrn u hu)
  have hT : c' * ‖u‖ ^ 2 - C' ≤ ∑ i, (lam i - 1) ^ 2 := by rw [hsum]; exact hAn u hu
  obtain ⟨h1, h2⟩ := GaussianLean.R1.kl_ID_klDiv (Sig n 0) (Sig n u) B (hc.Sig_pd n 0) (hc.Sig_pd n u) hB lam hc₀
    hlam hB0 hB1 hT
  rw [hc.Pn_eq n u, hc.Pn_eq n 0, klDiv_map_ofLp, klDiv_map_ofLp]
  exact ⟨ENNReal.ofReal_le_of_le_toReal h1, ENNReal.ofReal_le_of_le_toReal h2⟩

/-! ### Restated Part 3 theorems: `HypPcInfo` (and `HypPcK`) replaced by the links and named inputs -/

open P3Model P3Grid

variable {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P3Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}

/-- **`thm:info`** with `HypFold`, `HypPcEnv`, `HypPcInfo` derived from the links (named input
`P3PcInfoInput`: `lem:pc-facts`(i)–(ii), `lem:pc-lower`). -/
theorem P3_thm_info_paper_info (hc : P3IsCovAt M Sig dSig) (L : P3GridEnvLink G h f g g' γ s A)
    (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1) :
    Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 M.η0 - G.Jw n 0 M.η0)) atTop (𝓝 0) :=
  P3_thm_info_env L (hypPcInfo_of_link hc LI hin) hnorm hA hC1

/-- **`thm:lan`** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo` derived from the links. -/
theorem P3_thm_lan_paper_info (hc : P3IsCovAt M Sig dSig) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1) (hC2 : G.AssC2 Γ) :
    Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) ∧ M.Local nobs ∧ M.HypF5 ∧ M.baseB M.η0 ∧
    (∀ u : P3Vec q, TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n u M.η0 ω - M.L n 0 M.η0 ω -
      (inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) :=
  P3_thm_lan_paper_env hc h0 L nobs Γ (hypPcInfo_of_link hc LI hin) hloc hnorm hA hC1 hC2

/-- **`thm:nuislan`** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo` derived. -/
theorem P3_thm_nuislan_paper_info (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) :
    ∀ η ∈ H,
      Tendsto (fun n => P3norm (M.Δ n) (G.Jw n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ) ∧ M.LAN η ∧
      TendstoInDistribution (fun n => M.Z n η) atTop id (fun _ => M.QM η)
        (ProbabilityTheory.multivariateGaussian 0 Γ) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 :=
  P3_thm_nuislan_paper_env hc h0 L nobs Γ hM hac (hypPcInfo_of_link hc.toP3IsCovAt LI hin) hloc hnorm hA hC1 hC2
    H hH hnv hwn

/-- **`thm:mle`** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo`, `HypPcK` derived from the
links (named inputs `P3PcInfoInput`, `P3PcKLower`, `P3PcKSpec`). -/
theorem P3_thm_mle_paper_info (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD) (LK : P3GridKLink G h fu)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (hlowK : ∀ U, P3PcKLower G h fu Sig U) (hspecK : ∀ U, P3PcKSpec G Sig U)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V) (hAM : P3AllMatches M hc.cov F)
    {k : ℕ → ℕ} {r₀ : ℕ} (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hAinj : ∀ n, Function.Injective (Ac n).mulVec) (hk : ∀ n, k n + r₀ = M.N n)
    (hLreml : P3RemlPath M hc.cov Ac hAinj)
    (hloc : G.HypPcLocal nobs Γ) (hglob : ∀ calU, G.HypGlobalVerif nobs calU {M.η0})
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (hAu : G.AssABunif) (calU U : ℕ → Set (P3Vec q))
    (hP : M.HypP calU U {M.η0} {M.η0}) (hD : G.AssD U) :
    (∀ uh eh, M.IsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
    (∀ uh eh, M.IsMax M.Lreml U {M.η0} uh eh → M.Expand uh M.η0) :=
  P3_thm_mle_paper_env hc h0 L nobs Γ hM hAM Ac hAinj hk hLreml (hypPcInfo_of_link hc.toP3IsCovAt LI hin) hloc
    hglob (fun U' => hypPcK_of_link hc.toP3IsCovAt LK U' (hlowK U') (hspecK U')) hnorm hA hC1 hC2 hAu calU U hP hD

/-- **`thm:grid`(b)** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo`, `HypPcK` derived. -/
theorem P3_thm_grid_b_paper_info (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD) (LK : P3GridKLink G h fu)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hAM : P3AllMatches M hc.cov F)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (hAu : G.AssABunif) (calU U : ℕ → Set (P3Vec q)) (H : Set (P3Vec r))
    (hP : M.HypP calU U H H) (hglob : G.HypGlobalVerif nobs calU H)
    (hlowK : P3PcKLower G h fu Sig U) (hspecK : P3PcKSpec G Sig U)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hD : G.AssD U) :
    (∀ ηs ∈ H, ∀ uh eh, M.IsMax M.L U {ηs} uh eh → ∀ η ∈ H, M.Expand uh η) ∧
    (∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) :=
  P3_thm_grid_b_paper_env hc h0 L nobs Γ hM hac hAM (hypPcInfo_of_link hc.toP3IsCovAt LI hin) hloc
    hnorm hA hC1 hC2 hAu calU U H hP hglob (hypPcK_of_link hc.toP3IsCovAt LK U hlowK hspecK) hH hD

/-- **`thm:grid`(d)** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo` derived. -/
theorem P3_thm_grid_d_paper_info (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hη₀H : M.η0 ∈ H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) (ηs : P3Vec r) (hηs : ηs ∈ H)
    (calU : ℕ → Set (P3Vec q)) (hconv : ∀ n, Convex ℝ (calU n))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n)
    (hunif : G.HypUniformWhittle nobs ηs) (ut : ℕ → M.Ω → P3Vec q) (hpilot : P3OP (M.QM M.η0) ut)
    (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
    (hIh : Ihat = (fun n ω => M.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => G.Jw n (ut n ω) ηs))
    (T : ℕ → M.Ω → P3Vec q) (hT : M.IsOneStep ηs calU ut Ihat T) :
    ∀ η ∈ H, M.Expand T η ∧ ((∀ n, AEMeasurable (T n) (M.QM η)) →
      TendstoInDistribution T atTop id (fun _ => M.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) :=
  P3_thm_grid_d_paper_env hc h0 L nobs Γ hM hac (hypPcInfo_of_link hc.toP3IsCovAt LI hin) hloc hnorm
    hA hC1 hC2 H hH hη₀H hnv hwn ηs hηs calU hconv hballs hunif ut hpilot Ihat hIh T hT

end MLEJets.Bridge
