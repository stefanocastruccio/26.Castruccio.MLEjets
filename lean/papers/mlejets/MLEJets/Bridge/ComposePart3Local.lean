import MLEJets.Bridge.ComposePart3Info
import MLEJets.Bridge.LkVerify
import GaussianLean.Fourier.ChristoffelGrid
import GaussianLean.Elementary.PiLpTransfer

/-!
# Part 3 (grids): link for `lem:pc-local` / `lem:pc-facts`; `HypPcLocal` derived

The named hypothesis `HypPcLocal nobs Γ : AssAB η₀ → AssC1 → AssC2 Γ → Γₙ → Γ → Local ∧ (F5) ∧ (B)` of
`MLEJets.Skeleton.Part3` is an implication between opaque atoms of `P3Model` (`sigD`, `bessel`, `envL2`, `envL4`,
`envSup`, `envE`, `lowFreq`, `baseB`). As in rounds 3a and 12a (`P3GridEnvLink`, `P3GridInfoLink`), the link
`P3GridLocalLink` identifies them with the finite (whitened, folded) representation `F` at the truth
(`sec:pc-verify`: base point the truth, `μ` at the nodes `ω_j` of `C_h` with cell weights `λ_j`):

* `F.μ = μ⁰ = specW Φ` (the Bessel identity, `lem:pc-facts`(i)), and `μ_j ≤ Π(ω_j,ω_j)λ_j` with
  `Π(ω,ω) = sup{F_h(ω)|p(ω)|² : ‖p‖²_{F,h} ≤ 1}` the Christoffel function of the design `T_h` (`dμ = Π(ω,ω)dω`);
* `λ` is the finite form of `dω`: `∑_{ρ_j≤A}λ_j ≤ C_vA^d` and `∑_j m_{γ_a}(ω_j)²λ_j ≤ C_λ∫_{C_h}m_{γ_a}²`;
* the envelopes are `M_a = C₁Δ_{aa}m_{γ_a}` (`C₁ = Cs ≥ 1`);
* the atoms read the finite forms pointwise (`sigD_eq`, `bessel`, `envL2_eq`, `envL4_eq`, `envSup_le`, `envE`) or
  aggregated (`lowFreq`: finite (F5) gives (F5); `baseB`: the local hypotheses of `F` with continuous second
  derivatives give (B) at `η₀`, `F` being its own base-point representation); no noise coordinate on grids.

Named inputs (class 2), each the exact hypothesis or consequence of an unformalized step of `supp/part3.tex`:

* `P3PcFactsHyp` (hypotheses of `lem:pc-facts` for `F_h = f_{0,h}`: `F_h > 0`, the ratio bound
  `F_h(ω) ≤ C_F(1+|ζ|)^M F_h(ω-ζ)` and `|∇ log F_h| ≤ C_g m₁`; `lem:fold`(1),(3) under Assumptions A–B);
* `P3ChristDesign` (the periodic local-mass inputs of `christoffel_grid` for the grid design `T_h ⊂ D`);
* `P3PcLocalSymb` ((V2) of `thm:lk-verify`, i.e. `lem:pc-symb`(a) at `θ = θ₀ + Δ_hu`, `θ' = θ₀`, read at the nodes:
  `1 + r_u ∈ [c,C]`, `r_u` is `C²` in `u` with `|∂_{u_a}r_u| ≤ C₁Δ_{aa}m_a`, `|∂_{u_a}∂_{u_b}r_u| ≤ C₁Δ_{aa}Δ_{bb}m_am_b`
  on `𝒰_h ⊇ {|u| ≤ T}` (eventually), second derivatives continuous).

Proved: `hypPcLocal_of_link` (proof of `lem:pc-local`: (V1) from `lem:pc-facts`(i)–(ii) with the Christoffel bound
`christoffel_grid_weight`, (V3) from (e2)–(e3) of `lem:pc-env` (`pc_env` via `hypPcEnv_of_link`), then
`thm:lk-verify`, bounded case (`lk_verify_bounded`), and the eigenvalue part of (F4) from `Γₙ → Γ ≻ 0`
(`P3_eig_of_tendsto`)). Restated without `HypPcLocal`: `P3_thm_lan_paper_local`, `P3_thm_nuislan_paper_local`,
`P3_thm_mle_paper_local`, `P3_thm_grid_b_paper_local`, `P3_thm_grid_d_paper_local`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix
open GaussianLean.Christoffel GaussianLean.TaperGrid

set_option linter.unusedSectionVars false

variable {d q : ℕ}



/-- Hypotheses of `lem:pc-facts` for the weight `F_h` (`F_h = f_{0,h}`): positivity, measurability, the ratio bound
`F_h(ω) ≤ C_F(1+|ζ|)^M F_h(ω-ζ)` (`0 < h ≤ 1`) and `|∇ log F_h| ≤ C_g m₁` (`GridGrad`). -/
structure P3PcFactsHyp (Fh : ℝ → (EuclideanSpace ℝ (Fin d)) → ℝ) (CF Mx Cg : ℝ) : Prop where
  CF_nonneg : 0 ≤ CF
  pos : ∀ h, 0 < h → ∀ ω, 0 < Fh h ω
  meas : ∀ h, Measurable (Fh h)
  ratio : ∀ h, 0 < h → h ≤ 1 → ∀ ω ζ, Fh h ω ≤ CF * (1 + ‖ζ‖) ^ Mx * Fh h (ω - ζ)
  grad : GridGrad Fh Cg

/-- The grid design `T_h ⊂ D` (`D` bounded, `|D̄| > 0`) with the periodic local-mass inputs of `christoffel_grid`
(radius `0`, exponent `rc`, constant `C_d`). -/
structure P3ChristDesign (Fh : ℝ → (EuclideanSpace ℝ (Fin d)) → ℝ) (h : ℕ → ℝ) (Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (D : Set (EuclideanSpace ℝ (Fin d))) (rc Cd : ℝ) : Prop where
  bdd : Bornology.IsBounded D
  vol : 0 < (volume (closure D)).toReal
  Cd_nonneg : 0 ≤ Cd
  sub : ∀ n, ∀ t ∈ Tg n, t ∈ D
  mass : ∀ n, LocalMass (Fh (h n)) (Tg n) (gridNorm Fh (h n)) 0 rc Cd

/-- **Structural link for `lem:pc-local`**: the finite representation `F` at the truth is the folded one at the nodes
`ω_j` with weights `λ_j`, and the `P3Model` atoms read its finite forms. -/
structure P3GridLocalLink {r : ℕ} {M : P3Model q r} (G : P3Grid M) (F : FinRep q (P3Vec r) M.N)
    (h : ℕ → ℝ) (γ : Fin q → ℝ) (Fh : ℝ → (EuclideanSpace ℝ (Fin d)) → ℝ) (Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (node : ∀ n, Fin (F.K n) → (EuclideanSpace ℝ (Fin d)))
    (lam : ∀ n, Fin (F.K n) → ℝ) (Cs : ℝ) : Prop where
  η₀_eq : F.η₀ = M.η0
  noise : M.noise = none
  one_le_Cs : 1 ≤ Cs
  /-- `μ = μ⁰` (the Bessel identity, `lem:pc-facts`(i)) -/
  mu_specW : ∀ n, F.μ n = specW (F.Φ n)
  /-- `μ_j ≤ Π(ω_j,ω_j)λ_j`, `Π` the Christoffel function of the design (`dμ = Π(ω,ω)dω`) -/
  mu_le : ∀ n j (κ : ℝ), (∀ a : (EuclideanSpace ℝ (Fin d)) → ℂ, gridNorm Fh (h n) (trigPoly (Tg n) a) ≤ 1 →
      Fh (h n) (node n j) * ‖trigPoly (Tg n) a (node n j)‖ ^ 2 ≤ κ) → F.μ n j ≤ κ * lam n j
  lam_nonneg : ∀ n j, 0 ≤ lam n j
  /-- `∫_{|ω|≤A}dω ≤ C_vA^d` in finite form -/
  lam_ball : ∃ Cv : ℝ, ∀ n, ∀ A : ℝ, 1 ≤ A →
    ∑ j ∈ Finset.univ.filter (fun j => F.ρ n j ≤ A), lam n j ≤ Cv * A ^ d
  /-- `∑_j m_{γ_a}(ω_j)²λ_j ≤ C_λ∫_{C_h}m_{γ_a}²` (Riemann sums of the envelopes) -/
  lam_int : ∃ Cl : ℝ, ∀ n a, ∑ j, mEnv (h n) (γ a) (WithLp.ofLp (node n j)) ^ 2 * lam n j ≤
    Cl * ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (γ a) ω ^ 2
  /-- normalised envelopes `M_a = C₁Δ_{aa}m_{γ_a}` -/
  M_eq : ∀ n a j, F.M n a j = Cs * (M.Δ n a * mEnv (h n) (γ a) (WithLp.ofLp (node n j)))
  sigD_eq : ∀ n (u : Fin q → ℝ) a, M.sigD n (WithLp.toLp 2 u) M.η0 a = sig (F.Φ n) (F.dr n a u F.η₀)
  bessel : ∀ n, (∀ g : Fin (F.K n) → ℝ,
    ((diagonal g * F.Φ n)ᵀ * (diagonal g * F.Φ n)).trace ≤ ∑ j, g j ^ 2 * F.μ n j ∧
    (symMat (F.Φ n) (fun j => |g j|)).trace ≤ ∑ j, |g j| * F.μ n j) → M.bessel n
  envL2_eq : ∀ n a, M.envL2 n a = ∑ j, F.M n a j ^ 2 * F.μ n j
  envL4_eq : ∀ n a, M.envL4 n a = ∑ j, F.M n a j ^ 4 * F.μ n j
  envSup_le : ∀ n a (A ε : ℝ), 0 ≤ ε → (∀ j, F.ρ n j ≤ A → F.M n a j ≤ ε) → |M.envSup n a A| ≤ ε
  envE : ∀ n (u : Fin q → ℝ), F.Ept n u F.η₀ → M.envE n (WithLp.toLp 2 u) M.η0
  lowFreq : ∀ C₀ : ℝ, F.HF5 lam C₀ d → M.HypF5
  baseB : F.LocalM → (∀ T : ℝ, ∀ᶠ n in atTop, ∀ a j,
    ContinuousOn (fun u => F.D2r n a u F.η₀ j) (Metric.closedBall 0 T)) → M.baseB M.η0

/-- **Named input (V2)** of `thm:lk-verify` on grids: `lem:pc-symb`(a) at `θ = θ₀ + Δ_hu`, `θ' = θ₀`, read at the
nodes, on sets `𝒰ₙ` eventually containing every ball (`𝒰_h = {|u| ≤ T_h}`, `T_h → ∞`): `1 + r_u ∈ [c,C]`, `r_u` is
`C²` in `u` with `|∂_{u_a}r_u| ≤ C₁Δ_{aa}m_a`, `|∂_{u_a}∂_{u_b}r_u| ≤ C₁Δ_{aa}Δ_{bb}m_am_b`, and the second
derivatives are continuous on balls. -/
def P3PcLocalSymb {N : ℕ → ℕ} {r : ℕ} (F : FinRep q (P3Vec r) N) (Δ : ℕ → Fin q → ℝ) (h : ℕ → ℝ) (γ : Fin q → ℝ)
    (node : ∀ n, Fin (F.K n) → (EuclideanSpace ℝ (Fin d))) (Cs : ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) : Prop :=
  (∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) ∧
  (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ j, c ≤ 1 + F.r n u F.η₀ j ∧ 1 + F.r n u F.η₀ j ≤ C) ∧
  (∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ j,
    HasFDerivAt (fun v => F.r n v F.η₀ j) (F.Dr n u F.η₀ j) u ∧
    (∀ a, HasFDerivAt (fun v => F.Dr n v F.η₀ j (Pi.single a 1)) (F.D2r n a u F.η₀ j) u) ∧
    (∀ a, |F.Dr n u F.η₀ j (Pi.single a 1)| ≤ Cs * (Δ n a * mEnv (h n) (γ a) (WithLp.ofLp (node n j)))) ∧
    (∀ a b, |F.D2r n a u F.η₀ j (Pi.single b 1)| ≤ Cs * ((Δ n a * mEnv (h n) (γ a) (WithLp.ofLp (node n j))) *
      (Δ n b * mEnv (h n) (γ b) (WithLp.ofLp (node n j)))))) ∧
  (∀ T : ℝ, ∀ᶠ n in atTop, ∀ a j, ContinuousOn (fun u => F.D2r n a u F.η₀ j) (Metric.closedBall 0 T))

-- `norm_ofLp_le_euclid`: in the library (`GaussianLean.Elementary.PiLpTransfer`, round 17b).

/-! ### (V1), (V3) of a grid representation (shared with `ComposePart3Global`) -/

section Rep

variable {r' : ℕ} {m : ℕ → ℕ}

/-- **Structural part of the grid link for a representation `R`** (as in `P3GridLocalLink`): `μ = specW Φ`,
`μ_j ≤ Π(ω_j,ω_j)λ_j`, `λ` the finite `dω`, envelopes `M_a = C₁Δ_{aa}m_{γ_a}`. -/
structure P3GridRep (R : FinRep q (P3Vec r') m) (h : ℕ → ℝ) (γ : Fin q → ℝ) (Fh : ℝ → (EuclideanSpace ℝ (Fin d)) → ℝ)
    (Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (node : ∀ n, Fin (R.K n) → (EuclideanSpace ℝ (Fin d)))
    (lam : ∀ n, Fin (R.K n) → ℝ) (Cs : ℝ) (Δ : ℕ → Fin q → ℝ) : Prop where
  one_le_Cs : 1 ≤ Cs
  mu_specW : ∀ n, R.μ n = specW (R.Φ n)
  mu_le : ∀ n j (κ : ℝ), (∀ a : (EuclideanSpace ℝ (Fin d)) → ℂ, gridNorm Fh (h n) (trigPoly (Tg n) a) ≤ 1 →
      Fh (h n) (node n j) * ‖trigPoly (Tg n) a (node n j)‖ ^ 2 ≤ κ) → R.μ n j ≤ κ * lam n j
  lam_nonneg : ∀ n j, 0 ≤ lam n j
  lam_ball : ∃ Cv : ℝ, ∀ n, ∀ A : ℝ, 1 ≤ A →
    ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ A), lam n j ≤ Cv * A ^ d
  lam_int : ∃ Cl : ℝ, ∀ n a, ∑ j, mEnv (h n) (γ a) (WithLp.ofLp (node n j)) ^ 2 * lam n j ≤
    Cl * ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (γ a) ω ^ 2
  M_eq : ∀ n a j, R.M n a j = Cs * (Δ n a * mEnv (h n) (γ a) (WithLp.ofLp (node n j)))

/-- The round 14a link gives the structural part. -/
lemma P3GridLocalLink.toRep {r : ℕ} {M : P3Model q r} {G : P3Grid M} {F : FinRep q (P3Vec r) M.N} {h : ℕ → ℝ}
    {γ : Fin q → ℝ} {Fh : ℝ → (EuclideanSpace ℝ (Fin d)) → ℝ} {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))}
    {node : ∀ n, Fin (F.K n) → (EuclideanSpace ℝ (Fin d))} {lam : ∀ n, Fin (F.K n) → ℝ} {Cs : ℝ}
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) : P3GridRep F h γ Fh Tg node lam Cs M.Δ :=
  ⟨LL.one_le_Cs, LL.mu_specW, LL.mu_le, LL.lam_nonneg, LL.lam_ball, LL.lam_int, LL.M_eq⟩

variable {R : FinRep q (P3Vec r') m} {h : ℕ → ℝ} {γ : Fin q → ℝ} {Fh : ℝ → (EuclideanSpace ℝ (Fin d)) → ℝ}
  {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {node : ∀ n, Fin (R.K n) → (EuclideanSpace ℝ (Fin d))}
  {lam : ∀ n, Fin (R.K n) → ℝ} {Cs : ℝ} {Δ : ℕ → Fin q → ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
  {rc Cd CF Mx Cg Aex : ℝ}

/-- **(V1) and (V3) of `thm:lk-verify` on grids** (`lem:pc-facts`(i)–(ii) with `christoffel_grid_weight`; (e2)–(e3)):
`0 ≤ μ ≤ C₀λ`, `∫_{|ω|≤A}λ ≤ C_vA^d`, `Δ_{aa}²∫m_{γ_a}²dμ ≤ C'`, `Δ_{aa} sup m_{γ_a} → 0`. -/
theorem gridV13 (RL : P3GridRep R h γ Fh Tg node lam Cs Δ) (hdes : P3ChristDesign Fh h Tg D rc Cd)
    (hPF : P3PcFactsHyp Fh CF Mx Cg) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hES : ∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => Δ n a) Aex) :
    ∃ C₀ Cv : ℝ, 0 ≤ C₀ ∧
      (∀ᶠ n in atTop, (∀ j, 0 ≤ lam n j) ∧ (∀ j, 0 ≤ R.μ n j) ∧ (∀ j, R.μ n j ≤ C₀ * lam n j) ∧
        ∀ A : ℝ, 1 ≤ A → ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ A), lam n j ≤ Cv * A ^ d) ∧
      (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a,
        ∑ j, (Δ n a * mEnv (h n) (γ a) (WithLp.ofLp (node n j))) ^ 2 * R.μ n j ≤ C') ∧
      (∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ j, Δ n a * mEnv (h n) (γ a) (WithLp.ofLp (node n j)) ≤ ε) := by
  obtain ⟨C₀, hC₀, hchr⟩ := christoffel_grid_weight hdes.bdd hdes.vol Fh hPF.CF_nonneg hdes.Cd_nonneg hPF.pos
    hPF.meas hPF.ratio hPF.grad (r := rc)
  have hμ : ∀ n j, R.μ n j ≤ C₀ * lam n j := fun n j =>
    hchr (h n) (hh n) (hh1 n) (Tg n) (hdes.sub n) (hdes.mass n) (node n j) _ _ (RL.mu_le n j)
  have hμ0 : ∀ n j, 0 ≤ R.μ n j := fun n j => by
    rw [RL.mu_specW]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨Cv, hCv⟩ := RL.lam_ball
  obtain ⟨Cl, hCl⟩ := RL.lam_int
  choose Ce hCe using fun a => (hES a).e2
  refine ⟨C₀, Cv, hC₀, Eventually.of_forall fun n => ⟨RL.lam_nonneg n, hμ0 n, hμ n, hCv n⟩,
    ⟨C₀ * (|Cl| * ∑ a, |Ce a|), Eventually.of_forall fun n a => ?_⟩,
    fun a ε hε => ((hES a).e3b ε hε).mono fun n hn j => hn _⟩
  have hI0 : 0 ≤ ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (γ a) ω ^ 2 :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)
  have he2 : Δ n a ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (γ a) ω ^ 2 ≤ Ce a := hCe a n
  have hCa : Ce a ≤ ∑ b, |Ce b| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun b => |Ce b|) (fun b _ => abs_nonneg _)
      (Finset.mem_univ a))
  calc ∑ j, (Δ n a * mEnv (h n) (γ a) (WithLp.ofLp (node n j))) ^ 2 * R.μ n j
      ≤ ∑ j, (Δ n a * mEnv (h n) (γ a) (WithLp.ofLp (node n j))) ^ 2 * (C₀ * lam n j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hμ n j) (sq_nonneg _)
    _ = C₀ * (Δ n a ^ 2 * ∑ j, mEnv (h n) (γ a) (WithLp.ofLp (node n j)) ^ 2 * lam n j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ C₀ * (Δ n a ^ 2 * (Cl * ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (γ a) ω ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCl n a) (sq_nonneg _)) hC₀
    _ ≤ C₀ * (|Cl| * (Δ n a ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) (γ a) ω ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hC₀
        have := mul_le_mul_of_nonneg_right (le_abs_self Cl) (mul_nonneg (sq_nonneg (Δ n a)) hI0)
        linarith
    _ ≤ C₀ * (|Cl| * ∑ b, |Ce b|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he2.trans hCa) (abs_nonneg _)) hC₀

end Rep

variable {r : ℕ} {M : P3Model q r} {G : P3Grid M} {h : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ}
  {g : Fin q → (Fin d → ℝ) → ℝ} {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ : Fin q → ℝ} {s A cD : ℝ}
  {F : FinRep q (P3Vec r) M.N} {Fh : ℝ → (EuclideanSpace ℝ (Fin d)) → ℝ} {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {node : ∀ n, Fin (F.K n) → (EuclideanSpace ℝ (Fin d))}
  {lam : ∀ n, Fin (F.K n) → ℝ} {Cs : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))} {rc Cd CF Mx Cg : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)}

/-- **`lem:pc-local`** (with `lem:pc-facts`(i)–(ii), known smoothness) under the links: `HypPcLocal` is derived.
Inputs: `P3PcFactsHyp` and `P3ChristDesign` (for the Christoffel bound), `P3PcLocalSymb` ((V2)). -/
theorem hypPcLocal_of_link (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hdes : P3ChristDesign Fh h Tg D rc Cd)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (hsymb : G.AssAB M.η0 → P3PcLocalSymb F M.Δ h γ node Cs 𝒰)
    (hnorm : G.normJ) (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) : G.HypPcLocal nobs Γ := by
  intro hA hC1 hC2 hΓn
  -- the envelope system (`lem:pc-env`), concretely
  have hES := LI.envSys_conc (hypPcEnv_of_link L hnorm hA hC1)
  -- (V1), (V3): `0 ≤ μ ≤ C₀λ` (`lem:pc-facts`(ii)), `Δ²∫m²dμ ≤ C`, `Δ sup m → 0` ((e2), (e3))
  obtain ⟨C₀, _Cv, hC₀, hV1, hL2, hsup⟩ := gridV13 LL.toRep hdes (hfacts hA) L.hh L.hh1 hES
  -- norming `Δ > 0`
  have hΔ0 : ∀ n a, 0 ≤ M.Δ n a := fun n a => by
    rw [(hnorm n a).2]; exact rpow_nonneg (hnorm n a).1.le _
  have hΔm : ∀ n a j, 0 ≤ M.Δ n a * mEnv (h n) (γ a) (WithLp.ofLp (node n j)) := fun n a j =>
    mul_nonneg (hΔ0 n a) (mEnv_nonneg _ _ _)
  -- (V2) and `thm:lk-verify`, bounded case
  obtain ⟨hball, ⟨c, C, -, hcC, hrange⟩, hV2, hcont⟩ := hsymb hA
  have hCs : max Cs 1 ≤ Cs := max_le le_rfl LL.one_le_Cs
  obtain ⟨-, hF2, hF3, hF4, hF5, hE⟩ := F.lk_verify_bounded (H := {F.η₀}) hball
    (F.hF3_specW LL.mu_specW) lam hC₀ d hV1 hcC
    (hrange.mono fun n hn u hu η hη j => by rw [Set.mem_singleton_iff.1 hη]; exact hn u hu j)
    (zero_le_one.trans LL.one_le_Cs) hCs LL.M_eq hΔm
    (hV2.mono fun n hn u hu η hη j => by rw [Set.mem_singleton_iff.1 hη]; exact hn u hu j) hL2 hsup
  have hEb : ∀ T : ℝ, F.HE (fun _ => Metric.closedBall 0 T) {F.η₀} := fun T => by
    filter_upwards [hE, hball T] with n hn hb u hu η hη using hn u (hb hu) η hη
  have hLM : F.LocalM := ⟨hF2, hF3, hF4, hEb⟩
  -- the skeleton's atoms
  obtain ⟨c', C', hc', hEig⟩ := P3_eig_of_tendsto hΓn hC2.2
  obtain ⟨-, ⟨C2, hC2b⟩, hL4, hS⟩ := hF4
  refine ⟨⟨?_, ?_, ?_, ?_⟩, LL.lowFreq _ hF5, LL.baseB hLM hcont⟩
  · intro T a ε hε
    filter_upwards [hF2 T ε hε] with n hn u hu η hη
    rw [Set.mem_singleton_iff.1 hη, ← WithLp.toLp_ofLp (p := 2) u, LL.sigD_eq]
    exact hn _ ((norm_ofLp_le_euclid u).trans hu) F.η₀ rfl a
  · exact hF3.mono fun n hn => LL.bessel n hn
  · refine ⟨c', max C' C2, hc', hEig.mono fun n hn u => ⟨(hn u).1, (hn u).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩, fun a _ => ⟨?_, ?_, fun A => ?_⟩,
      fun e he => by rw [LL.noise] at he; exact absurd he (by simp)⟩
    · exact hC2b.mono fun n hn => by rw [LL.envL2_eq]; exact (hn a).trans (le_max_right _ _)
    · simpa only [LL.envL4_eq] using hL4 a
    · refine Metric.tendsto_nhds.2 fun ε hε => (hS a A (ε / 2) (by positivity)).mono fun n hn => ?_
      rw [Real.dist_eq, sub_zero]
      exact (LL.envSup_le n a A (ε / 2) (by positivity) hn).trans_lt (half_lt_self hε)
  · intro T
    filter_upwards [hEb T] with n hn u hu η hη
    rw [Set.mem_singleton_iff.1 hη, ← WithLp.toLp_ofLp (p := 2) u]
    refine LL.envE n _ (hn _ ?_ F.η₀ rfl)
    simp only [P3Model.ball, Metric.mem_closedBall, dist_zero_right] at hu ⊢
    exact (norm_ofLp_le_euclid u).trans hu

/-! ### Restated Part 3 theorems: `HypPcLocal` replaced by the link and named inputs -/

open P3Model P3Grid

variable {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}

/-- **`thm:lan`** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo`, `HypPcLocal` derived from the
links (named inputs `P3PcInfoInput`, `P3PcFactsHyp`, `P3ChristDesign`, `P3PcLocalSymb`). -/
theorem P3_thm_lan_paper_local (hc : P3IsCovAt M Sig dSig) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hdes : P3ChristDesign Fh h Tg D rc Cd)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (hsymb : G.AssAB M.η0 → P3PcLocalSymb F M.Δ h γ node Cs 𝒰)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1) (hC2 : G.AssC2 Γ) :
    Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) ∧ M.Local nobs ∧ M.HypF5 ∧ M.baseB M.η0 ∧
    (∀ u : P3Vec q, TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n u M.η0 ω - M.L n 0 M.η0 ω -
      (inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) :=
  P3_thm_lan_paper_info hc h0 L LI hin nobs Γ (hypPcLocal_of_link L LI LL hdes hfacts hsymb hnorm nobs Γ) hnorm hA hC1 hC2

/-- **`thm:nuislan`** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo`, `HypPcLocal` derived. -/
theorem P3_thm_nuislan_paper_local (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hdes : P3ChristDesign Fh h Tg D rc Cd)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (hsymb : G.AssAB M.η0 → P3PcLocalSymb F M.Δ h γ node Cs 𝒰)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) :
    ∀ η ∈ H,
      Tendsto (fun n => P3norm (M.Δ n) (G.Jw n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ) ∧ M.LAN η ∧
      TendstoInDistribution (fun n => M.Z n η) atTop id (fun _ => M.QM η)
        (ProbabilityTheory.multivariateGaussian 0 Γ) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 :=
  P3_thm_nuislan_paper_info hc h0 L LI hin nobs Γ hM hac (hypPcLocal_of_link L LI LL hdes hfacts hsymb hnorm nobs Γ) hnorm hA hC1 hC2 H hH hnv hwn

/-- **`thm:mle`** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo`, `HypPcK`, `HypPcLocal`
derived from the links. -/
theorem P3_thm_mle_paper_local (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD) (LK : P3GridKLink G h fu)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (hlowK : ∀ U, P3PcKLower G h fu Sig U) (hspecK : ∀ U, P3PcKSpec G Sig U)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hdes : P3ChristDesign Fh h Tg D rc Cd)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (hsymb : G.AssAB M.η0 → P3PcLocalSymb F M.Δ h γ node Cs 𝒰)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V) (hAM : P3AllMatches M hc.cov F)
    {k : ℕ → ℕ} {r₀ : ℕ} (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hAinj : ∀ n, Function.Injective (Ac n).mulVec) (hk : ∀ n, k n + r₀ = M.N n)
    (hLreml : P3RemlPath M hc.cov Ac hAinj)
    (hglob : ∀ calU, G.HypGlobalVerif nobs calU {M.η0})
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (hAu : G.AssABunif) (calU U : ℕ → Set (P3Vec q))
    (hP : M.HypP calU U {M.η0} {M.η0}) (hD : G.AssD U) :
    (∀ uh eh, M.IsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
    (∀ uh eh, M.IsMax M.Lreml U {M.η0} uh eh → M.Expand uh M.η0) :=
  P3_thm_mle_paper_info hc h0 L LI LK hin hlowK hspecK nobs Γ hM hAM Ac hAinj hk hLreml
    (hypPcLocal_of_link L LI LL hdes hfacts hsymb hnorm nobs Γ) hglob hnorm hA hC1 hC2 hAu calU U hP hD

/-- **`thm:grid`(b)** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo`, `HypPcK`, `HypPcLocal`
derived. -/
theorem P3_thm_grid_b_paper_local (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD) (LK : P3GridKLink G h fu)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hdes : P3ChristDesign Fh h Tg D rc Cd)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (hsymb : G.AssAB M.η0 → P3PcLocalSymb F M.Δ h γ node Cs 𝒰)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hAM : P3AllMatches M hc.cov F)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (hAu : G.AssABunif) (calU U : ℕ → Set (P3Vec q)) (H : Set (P3Vec r))
    (hP : M.HypP calU U H H) (hglob : G.HypGlobalVerif nobs calU H)
    (hlowK : P3PcKLower G h fu Sig U) (hspecK : P3PcKSpec G Sig U)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hD : G.AssD U) :
    (∀ ηs ∈ H, ∀ uh eh, M.IsMax M.L U {ηs} uh eh → ∀ η ∈ H, M.Expand uh η) ∧
    (∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) :=
  P3_thm_grid_b_paper_info hc h0 L LI LK hin nobs Γ hM hac hAM (hypPcLocal_of_link L LI LL hdes hfacts hsymb hnorm nobs Γ) hnorm hA hC1 hC2 hAu calU U H
    hP hglob hlowK hspecK hH hD

/-- **`thm:grid`(d)** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo`, `HypPcLocal` derived. -/
theorem P3_thm_grid_d_paper_local (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hdes : P3ChristDesign Fh h Tg D rc Cd)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (hsymb : G.AssAB M.η0 → P3PcLocalSymb F M.Δ h γ node Cs 𝒰)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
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
  P3_thm_grid_d_paper_info hc h0 L LI hin nobs Γ hM hac (hypPcLocal_of_link L LI LL hdes hfacts hsymb hnorm nobs Γ) hnorm hA hC1 hC2 H hH hη₀H hnv hwn ηs hηs
    calU hconv hballs hunif ut hpilot Ihat hIh T hT

end MLEJets.Bridge
