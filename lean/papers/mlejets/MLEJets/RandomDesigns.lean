import AsymptoticStats.SymmetricIID
import GaussianLean.Traces.DesignMeasurePower
import GaussianLean.Matrices.RankOneTrace

/-!
# Part 1: `prop:random` (Random designs)

Paper: `supp/part1.tex`, Proposition `prop:random`. Nested uniform designs `T_n = {U_1,…,U_n}`, `Z(T) = (I_T)_{jj}`,
`Z^eff(T)` the efficient information about `θ_j` (`τ` the only other coordinate), `Φ(T) = ∫s_j²dμ_T`,
`α = 1 - 2γ_j/d`, `a_n = n^{-α}Z(T_n)`, `b_n = n^{-α}Z^eff(T_n)`.

Proved:
* `random_increment` (**adding a point**, finite-dimensional form of the update identity): with `Π_T = Π_{T'} + ee^T`,
  `½tr(Π_TSΠ_TS) - ½tr(Π_{T'}SΠ_{T'}S) ∈ [0, 3/2|Se|²]` (library `GaussianLean.trace_rankOne_increment`, `_bounds`);
  the paper's sharper `[0,|Se|²]` is not needed, only `0 ≤ ΔZ ≤ CΔΦ`;
* `random_phi_le` (**(a), the bound on `Φ`**): `∫s_j²dμ_T ≤ C n^{1-2γ_j/d}` for `|s_j| ≤ B(1+|ω|)^{-γ_j}`,
  `2γ_j < d`, from `lem:gdhs`(d) (library `GaussianLean.gdhs_d_abs_power` with exponent `2γ_j`);
* `prop_random` (**(a)–(d)**): (a) `0 ≤ b_n ≤ a_n ≤ M`; (b) a.s. `limsup a_n = limsup Ea_n`, `liminf a_n = liminf Ea_n`,
  and the same for `b_n` (library `AsymptoticStats.ae_limsup_liminf_eq_of_monotone_var`: block selection,
  Chebyshev, Borel–Cantelli, sandwich); (c) `a_n → L` a.s. iff `Ea_n → L`, same for `b_n`
  (`AsymptoticStats.tendsto_iff_of_ae_limsup_liminf_eq`; convergence in probability for any other design with the
  same law: `AsymptoticStats.tendsto_measure_of_sameLaw`); (d) for every functional `G` of the design (any nuisance set), `limsup_n` and `liminf_n`
  of `n^{-α}G(T_n)` are a.s. constant (`AsymptoticStats.ae_const_limsup_liminf`).

Named inputs (library, not in Mathlib): `AsymptoticStats.EfronSteinSymm` (Efron–Stein for symmetric functions of
i.i.d. points), `AsymptoticStats.HewittSavage` (Hewitt–Savage zero–one law). Hypotheses of the assembly that are
consequences of formalized lemmas, passed in set form: `Z ≤ Φ/2` (`gd-lem:bessel`(c)), `Φ(T_n) ≤ C_Φn^α`
(`random_phi_le`), the increments `0 ≤ ΔZ ≤ 3/2ΔΦ` (`random_increment`), `0 ≤ ΔΦ = |S_jr|² ≤ B²`, and for the
efficient information `0 ≤ ΔZ^eff ≤ L`, `ΔZ^eff ≤ 2ΔΦ + 2C'n^{α-1}` (`|c'| ≤ C'n^{-γ_j/d}` by `lem:gdhs`(a),(d)).
-/

namespace MLEJets.RandomDesigns

open MeasureTheory Filter Topology ProbabilityTheory Matrix AsymptoticStats
open scoped ENNReal

/-- **Adding a point** (finite-dimensional form): for `Q` a symmetric idempotent, `S` symmetric and `|e| = 1`,
`0 ≤ ½tr((Q+ee^T)S(Q+ee^T)S) - ½tr(QSQS) ≤ 3/2|Se|²`. -/
theorem random_increment {m : Type*} [Fintype m] [DecidableEq m] (Q S : Matrix m m ℝ) (e : m → ℝ)
    (hQ : Qᵀ = Q) (hQ2 : Q * Q = Q) (hS : Sᵀ = S) (he : e ⬝ᵥ e = 1) :
    0 ≤ 1 / 2 * trace ((Q + vecMulVec e e) * S * (Q + vecMulVec e e) * S) - 1 / 2 * trace (Q * S * Q * S) ∧
    1 / 2 * trace ((Q + vecMulVec e e) * S * (Q + vecMulVec e e) * S) - 1 / 2 * trace (Q * S * Q * S) ≤
      3 / 2 * ((S *ᵥ e) ⬝ᵥ (S *ᵥ e)) := by
  have i1 := GaussianLean.trace_rankOne_increment Q S e hQ hQ2 hS
  have b1 := GaussianLean.trace_rankOne_increment_bounds Q S e hQ hQ2 he
  constructor <;> nlinarith [b1.1, b1.2]

section Phi

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- **(a), the bound on `Φ(T) = ∫s_j²dμ_T`** (`lem:gdhs`(d) with `a = w_{2γ_j}`): for `μ_T = D dω` with `D ≤ C₀`,
`μ_T(V) ≤ n`, `|s| ≤ B(1+|ω|)^{-γ}` and `0 ≤ 2γ < d`, `∫s²dμ_T ≤ C B² n^{1-2γ/d}`. -/
theorem random_phi_le [Nontrivial V] (D : V → ℝ≥0∞) (hD : Measurable D) (C₀ : ℝ≥0∞) (hC₀ : C₀ ≠ ∞) {n : ℝ}
    (hn : 0 < n) (hDC : ∀ x, D x ≤ C₀) (hmass : ∫⁻ x, D x ≤ ENNReal.ofReal n) {γ B : ℝ} (hγ : 0 ≤ γ)
    (hγd : 2 * γ < Module.finrank ℝ V) (hB : 0 ≤ B) (s : V → ℝ) (hs : ∀ x, |s x| ≤ B * (1 + ‖x‖) ^ (-γ)) :
    ∫⁻ x, ENNReal.ofReal (s x ^ 2) ∂(volume.withDensity D) ≤
      max C₀ (volume (Metric.ball (0 : V) 1))⁻¹ *
        ENNReal.ofReal (B ^ 2 * (n ^ (1 - 2 * γ / Module.finrank ℝ V) *
          GaussianLean.Taper.ballRpowConst V (-(2 * γ)))) := by
  have h := GaussianLean.gdhs_d_abs_power D hD C₀ hC₀ hn hDC hmass (by linarith) hγd (sq_nonneg B)
    (fun x => s x ^ 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _), show (1 + ‖x‖) ^ (-(2 * γ)) = ((1 + ‖x‖) ^ (-γ)) ^ 2 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf]
      have := hs x
      have h0 : 0 ≤ |s x| := abs_nonneg _
      calc s x ^ 2 = |s x| ^ 2 := (sq_abs _).symm
        _ ≤ (B * (1 + ‖x‖) ^ (-γ)) ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = _ := by ring
  simpa only [abs_sq] using h

end Phi

section Assembly

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- The design `T_n(ω) = {U_i(ω) : i < n}`. -/
abbrev Tn (U : ℕ → Ω → E) (n : ℕ) (ω : Ω) : Set E := ptSet (fun i => U i ω) n

lemma Tn_pred (U : ℕ → Ω → E) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) : Tn U n ω = insert (U (n - 1) ω) (Tn U (n - 1) ω) := by
  have := ptSet_succ (fun i => U i ω) (n - 1)
  rwa [Nat.sub_add_cancel hn] at this

lemma measurable_Tn {U : ℕ → Ω → E} (hUm : ∀ i, Measurable (U i)) {G : Set E → ℝ}
    (hG : ∀ n, Measurable fun u : ℕ → E => G (ptSet u n)) (n : ℕ) : Measurable fun ω => G (Tn U n ω) :=
  (hG n).comp (measurable_pi_iff.2 hUm)

/-- **`prop:random`** (Random designs), (a)–(d), with the rate clause of the efficient increments only almost surely
(it needs distinct points). `F = (I_T)_{jj}`, `Fe` the efficient information (`τ` only),
`FΦ = ∫s_j²dμ_T`, as functions of the design set; `α = 1 - 2γ_j/d > 0`. Named inputs: `EfronSteinSymm`,
`HewittSavage`. See the module docstring for the remaining hypotheses and where each is proved. -/
theorem prop_random_ae (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → E) (hUm : ∀ i, Measurable (U i))
    (hind : iIndepFun U P) (hid : ∀ i, IdentDistrib (U i) (U 0) P P)
    (hES : EfronSteinSymm P U) (hHS : HewittSavage P U)
    (F Fe FΦ : Set E → ℝ) (hFm : ∀ n, Measurable fun u : ℕ → E => F (ptSet u n))
    (hFem : ∀ n, Measurable fun u : ℕ → E => Fe (ptSet u n))
    (hFΦm : ∀ n, Measurable fun u : ℕ → E => FΦ (ptSet u n))
    {α CΦ B Le C' : ℝ} (hα : 0 < α)
    (hFe : ∀ S, 0 ≤ Fe S ∧ Fe S ≤ F S) (hbessel : ∀ S, F S ≤ FΦ S / 2)
    (hΦle : ∀ n ω, FΦ (Tn U n ω) ≤ CΦ * (n : ℝ) ^ α)
    (hincF : ∀ S t, 0 ≤ F (insert t S) - F S ∧ F (insert t S) - F S ≤ 3 / 2 * (FΦ (insert t S) - FΦ S))
    (hincΦ : ∀ S t, 0 ≤ FΦ (insert t S) - FΦ S ∧ FΦ (insert t S) - FΦ S ≤ B ^ 2)
    (hLe : 0 ≤ Le) (hC' : 0 ≤ C')
    (hincEm : ∀ n, 1 ≤ n → ∀ ω, 0 ≤ Fe (Tn U n ω) - Fe (Tn U (n - 1) ω) ∧
      Fe (Tn U n ω) - Fe (Tn U (n - 1) ω) ≤ Le)
    (hincEr : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, Fe (Tn U n ω) - Fe (Tn U (n - 1) ω) ≤
        2 * (FΦ (Tn U n ω) - FΦ (Tn U (n - 1) ω)) + 2 * C' * (n : ℝ) ^ (α - 1)) :
    -- (a)
    (∀ n ω, 0 ≤ Fe (Tn U n ω) / (n : ℝ) ^ α ∧ Fe (Tn U n ω) / (n : ℝ) ^ α ≤ F (Tn U n ω) / (n : ℝ) ^ α ∧
      F (Tn U n ω) / (n : ℝ) ^ α ≤ CΦ / 2) ∧
    -- (b)
    (∀ᵐ ω ∂P, limsup (fun n => F (Tn U n ω) / (n : ℝ) ^ α) atTop =
        limsup (fun n => (∫ ω', F (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop ∧
      liminf (fun n => F (Tn U n ω) / (n : ℝ) ^ α) atTop =
        liminf (fun n => (∫ ω', F (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop) ∧
    (∀ᵐ ω ∂P, limsup (fun n => Fe (Tn U n ω) / (n : ℝ) ^ α) atTop =
        limsup (fun n => (∫ ω', Fe (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop ∧
      liminf (fun n => Fe (Tn U n ω) / (n : ℝ) ^ α) atTop =
        liminf (fun n => (∫ ω', Fe (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop) ∧
    -- (c)
    (∀ L, Tendsto (fun n => (∫ ω', F (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop (𝓝 L) ↔
      ∀ᵐ ω ∂P, Tendsto (fun n => F (Tn U n ω) / (n : ℝ) ^ α) atTop (𝓝 L)) ∧
    (∀ L, Tendsto (fun n => (∫ ω', Fe (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop (𝓝 L) ↔
      ∀ᵐ ω ∂P, Tendsto (fun n => Fe (Tn U n ω) / (n : ℝ) ^ α) atTop (𝓝 L)) ∧
    -- (d)
    (∀ G : Set E → ℝ, (∀ n, Measurable fun u : ℕ → E => G (ptSet u n)) →
      (∃ L, ∀ᵐ ω ∂P, limsup (fun n => G (Tn U n ω) / (n : ℝ) ^ α) atTop = L) ∧
      (∃ L, ∀ᵐ ω ∂P, liminf (fun n => G (Tn U n ω) / (n : ℝ) ^ α) atTop = L)) := by
  set M := CΦ / 2
  have hpow : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ α := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- bounds on `Z = F(T_n)`, `Ze = Fe(T_n)`, `Φ = FΦ(T_n)`
  have hFnn : ∀ S, 0 ≤ F S := fun S => (hFe S).1.trans (hFe S).2
  have hZ : ∀ n ω, 0 ≤ F (Tn U n ω) ∧ F (Tn U n ω) ≤ M * (n : ℝ) ^ α := fun n ω =>
    ⟨hFnn _, by have := hbessel (Tn U n ω); have := hΦle n ω; simp only [M]; linarith⟩
  have hZe : ∀ n ω, 0 ≤ Fe (Tn U n ω) ∧ Fe (Tn U n ω) ≤ M * (n : ℝ) ^ α := fun n ω =>
    ⟨(hFe _).1, (hFe _).2.trans (hZ n ω).2⟩
  have hΦ0 : ∀ n ω, 0 ≤ FΦ (Tn U n ω) := fun n ω => by have := hbessel (Tn U n ω); linarith [hFnn (Tn U n ω)]
  have hmeasF := measurable_Tn hUm hFm
  have hmeasFe := measurable_Tn hUm hFem
  have hmeasΦ := measurable_Tn hUm hFΦm
  have memLp_of : ∀ (G : Set E → ℝ), (∀ n, Measurable fun ω => G (Tn U n ω)) →
      (∀ n ω, 0 ≤ G (Tn U n ω) ∧ G (Tn U n ω) ≤ CΦ * (n : ℝ) ^ α) → ∀ n, MemLp (fun ω => G (Tn U n ω)) 2 P :=
    fun G hm hb n => MemLp.of_bound (hm n).aestronglyMeasurable (CΦ * (n : ℝ) ^ α)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb n ω).1]; exact (hb n ω).2)
  have := nonempty_of_isProbabilityMeasure P
  have hCΦ : 0 ≤ CΦ := by have := (hΦ0 1 (Classical.arbitrary _)).trans (hΦle 1 _); simpa using this
  have hMC : M ≤ CΦ := by simp only [M]; linarith
  have hb2 : ∀ (G : Set E → ℝ), (∀ n ω, 0 ≤ G (Tn U n ω) ∧ G (Tn U n ω) ≤ M * (n : ℝ) ^ α) →
      ∀ n ω, 0 ≤ G (Tn U n ω) ∧ G (Tn U n ω) ≤ CΦ * (n : ℝ) ^ α := fun G h n ω =>
    ⟨(h n ω).1, (h n ω).2.trans (mul_le_mul_of_nonneg_right hMC (hpow n))⟩
  have hLpF := memLp_of F hmeasF (hb2 F hZ)
  have hLpFe := memLp_of Fe hmeasFe (hb2 Fe hZe)
  have hLpΦ := memLp_of FΦ hmeasΦ fun n ω => ⟨hΦ0 n ω, hΦle n ω⟩
  have hiΦ : ∀ n, Integrable (fun ω => FΦ (Tn U n ω)) P := fun n => (hLpΦ n).integrable one_le_two
  -- `φ_n = EΦ(T_n)`
  set φ : ℕ → ℝ := fun n => ∫ ω, FΦ (Tn U n ω) ∂P
  have hφm : Monotone φ := monotone_nat_of_le_succ fun n => integral_mono (hiΦ n) (hiΦ (n + 1)) fun ω => by
    have := (hincΦ (Tn U n ω) (U n ω)).1
    rw [show Tn U (n + 1) ω = insert (U n ω) (Tn U n ω) from ptSet_succ _ n]; linarith
  have hφ : ∀ n, 0 ≤ φ n ∧ φ n ≤ CΦ * (n : ℝ) ^ α := fun n =>
    ⟨integral_nonneg fun ω => hΦ0 n ω, by
      have := integral_mono (hiΦ n) (integrable_const (CΦ * (n : ℝ) ^ α)) fun ω => hΦle n ω
      simpa using this⟩
  have hδ : ∀ n : ℕ, 0 ≤ (n : ℝ) * (φ n - φ (n - 1)) := fun n =>
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hφm (Nat.sub_le _ _)))
  -- (b) for `F`
  have hbF := ae_limsup_liminf_eq_of_monotone_var P (Z := fun n ω => F (Tn U n ω)) (φ := φ) (M := M)
    (K := 3 / 2 * B ^ 2 * (3 / 2)) hα (by positivity) hLpF
    (fun n ω => by
      have := (hincF (Tn U n ω) (U n ω)).1
      rw [show Tn U (n + 1) ω = insert (U n ω) (Tn U n ω) from ptSet_succ _ n]; linarith) hZ hφm hφ
    (fun n hn => by
      have h := variance_le_of_increment P (Z := fun n ω => F (Tn U n ω)) (Φ := fun n ω => FΦ (Tn U n ω))
        hn (L := 3 / 2 * B ^ 2) (a := 3 / 2) (b := 0) (α := α) (by positivity)
        (hES hUm hind hid F hFm hLpF n hn) (hiΦ n) (hiΦ (n - 1)) fun ω => by
          rw [Tn_pred U hn ω]
          obtain ⟨h1, h2⟩ := hincF (Tn U (n - 1) ω) (U (n - 1) ω)
          obtain ⟨h3, h4⟩ := hincΦ (Tn U (n - 1) ω) (U (n - 1) ω)
          exact ⟨h1, by nlinarith, by linarith⟩
      refine h.trans ?_
      have := hδ n; have := hpow n
      simp only [φ] at this ⊢
      nlinarith [sq_nonneg B])
  -- (b) for `Fe`
  have hbFe := ae_limsup_liminf_eq_of_monotone_var P (Z := fun n ω => Fe (Tn U n ω)) (φ := φ) (M := M)
    (K := Le * (2 + 2 * C')) hα (by positivity) hLpFe
    (fun n ω => by
      have := (hincEm (n + 1) (by omega) ω).1
      simpa using this) hZe hφm hφ
    (fun n hn => by
      have h := variance_le_of_increment_ae P (Z := fun n ω => Fe (Tn U n ω)) (Φ := fun n ω => FΦ (Tn U n ω))
        hn (L := Le) (a := 2) (b := 2 * C') (α := α) hLe
        (hES hUm hind hid Fe hFem hLpFe n hn) (hiΦ n) (hiΦ (n - 1))
        ((hincEr n hn).mono fun ω h => ⟨(hincEm n hn ω).1, (hincEm n hn ω).2, h⟩)
      refine h.trans ?_
      have := hδ n; have := hpow n
      simp only [φ] at this ⊢
      nlinarith [mul_nonneg hLe hC', mul_nonneg hLe (hδ n), mul_nonneg (mul_nonneg hLe hC') (hpow n)])
  -- (c)
  have hEbd : ∀ (G : Set E → ℝ), (∀ n ω, 0 ≤ G (Tn U n ω) ∧ G (Tn U n ω) ≤ M * (n : ℝ) ^ α) →
      (∀ n, Integrable (fun ω => G (Tn U n ω)) P) →
      ∀ n, 0 ≤ (∫ ω, G (Tn U n ω) ∂P) / (n : ℝ) ^ α ∧ (∫ ω, G (Tn U n ω) ∂P) / (n : ℝ) ^ α ≤ M := by
    intro G hG hi n
    refine ⟨div_nonneg (integral_nonneg fun ω => (hG n ω).1) (hpow n), ?_⟩
    rcases (hpow n).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]; simp only [M]; linarith
    · rw [div_le_iff₀ h0]
      have := integral_mono (hi n) (integrable_const (M * (n : ℝ) ^ α)) fun ω => (hG n ω).2
      simpa using this
  have hXbd : ∀ (G : Set E → ℝ), (∀ n ω, 0 ≤ G (Tn U n ω) ∧ G (Tn U n ω) ≤ M * (n : ℝ) ^ α) →
      ∀ n ω, 0 ≤ G (Tn U n ω) / (n : ℝ) ^ α ∧ G (Tn U n ω) / (n : ℝ) ^ α ≤ M := by
    intro G hG n ω
    refine ⟨div_nonneg (hG n ω).1 (hpow n), ?_⟩
    rcases (hpow n).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]; simp only [M]; linarith
    · rw [div_le_iff₀ h0]; exact (hG n ω).2
  refine ⟨fun n ω => ⟨div_nonneg (hZe n ω).1 (hpow n),
      div_le_div_of_nonneg_right (hFe _).2 (hpow n), (hXbd F hZ n ω).2⟩, hbF, hbFe,
    fun L => tendsto_iff_of_ae_limsup_liminf_eq P (hXbd F hZ)
      (hEbd F hZ fun n => (hLpF n).integrable one_le_two) hbF L,
    fun L => tendsto_iff_of_ae_limsup_liminf_eq P (hXbd Fe hZe)
      (hEbd Fe hZe fun n => (hLpFe n).integrable one_le_two) hbFe L,
    fun G hG => ae_const_limsup_liminf hHS hUm hind hid G _ hG⟩

/-- **`prop:random`** (Random designs), (a)–(d). `F = (I_T)_{jj}`, `Fe` the efficient information (`τ` only),
`FΦ = ∫s_j²dμ_T`, as functions of the design set; `α = 1 - 2γ_j/d > 0`. Named inputs: `EfronSteinSymm`,
`HewittSavage`. See the module docstring for the remaining hypotheses and where each is proved. -/
theorem prop_random (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → E) (hUm : ∀ i, Measurable (U i))
    (hind : iIndepFun U P) (hid : ∀ i, IdentDistrib (U i) (U 0) P P)
    (hES : EfronSteinSymm P U) (hHS : HewittSavage P U)
    (F Fe FΦ : Set E → ℝ) (hFm : ∀ n, Measurable fun u : ℕ → E => F (ptSet u n))
    (hFem : ∀ n, Measurable fun u : ℕ → E => Fe (ptSet u n))
    (hFΦm : ∀ n, Measurable fun u : ℕ → E => FΦ (ptSet u n))
    {α CΦ B Le C' : ℝ} (hα : 0 < α)
    (hFe : ∀ S, 0 ≤ Fe S ∧ Fe S ≤ F S) (hbessel : ∀ S, F S ≤ FΦ S / 2)
    (hΦle : ∀ n ω, FΦ (Tn U n ω) ≤ CΦ * (n : ℝ) ^ α)
    (hincF : ∀ S t, 0 ≤ F (insert t S) - F S ∧ F (insert t S) - F S ≤ 3 / 2 * (FΦ (insert t S) - FΦ S))
    (hincΦ : ∀ S t, 0 ≤ FΦ (insert t S) - FΦ S ∧ FΦ (insert t S) - FΦ S ≤ B ^ 2)
    (hLe : 0 ≤ Le) (hC' : 0 ≤ C')
    (hincE : ∀ n, 1 ≤ n → ∀ ω, 0 ≤ Fe (Tn U n ω) - Fe (Tn U (n - 1) ω) ∧
      Fe (Tn U n ω) - Fe (Tn U (n - 1) ω) ≤ Le ∧ Fe (Tn U n ω) - Fe (Tn U (n - 1) ω) ≤
        2 * (FΦ (Tn U n ω) - FΦ (Tn U (n - 1) ω)) + 2 * C' * (n : ℝ) ^ (α - 1)) :
    -- (a)
    (∀ n ω, 0 ≤ Fe (Tn U n ω) / (n : ℝ) ^ α ∧ Fe (Tn U n ω) / (n : ℝ) ^ α ≤ F (Tn U n ω) / (n : ℝ) ^ α ∧
      F (Tn U n ω) / (n : ℝ) ^ α ≤ CΦ / 2) ∧
    -- (b)
    (∀ᵐ ω ∂P, limsup (fun n => F (Tn U n ω) / (n : ℝ) ^ α) atTop =
        limsup (fun n => (∫ ω', F (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop ∧
      liminf (fun n => F (Tn U n ω) / (n : ℝ) ^ α) atTop =
        liminf (fun n => (∫ ω', F (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop) ∧
    (∀ᵐ ω ∂P, limsup (fun n => Fe (Tn U n ω) / (n : ℝ) ^ α) atTop =
        limsup (fun n => (∫ ω', Fe (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop ∧
      liminf (fun n => Fe (Tn U n ω) / (n : ℝ) ^ α) atTop =
        liminf (fun n => (∫ ω', Fe (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop) ∧
    -- (c)
    (∀ L, Tendsto (fun n => (∫ ω', F (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop (𝓝 L) ↔
      ∀ᵐ ω ∂P, Tendsto (fun n => F (Tn U n ω) / (n : ℝ) ^ α) atTop (𝓝 L)) ∧
    (∀ L, Tendsto (fun n => (∫ ω', Fe (Tn U n ω') ∂P) / (n : ℝ) ^ α) atTop (𝓝 L) ↔
      ∀ᵐ ω ∂P, Tendsto (fun n => Fe (Tn U n ω) / (n : ℝ) ^ α) atTop (𝓝 L)) ∧
    -- (d)
    (∀ G : Set E → ℝ, (∀ n, Measurable fun u : ℕ → E => G (ptSet u n)) →
      (∃ L, ∀ᵐ ω ∂P, limsup (fun n => G (Tn U n ω) / (n : ℝ) ^ α) atTop = L) ∧
      (∃ L, ∀ᵐ ω ∂P, liminf (fun n => G (Tn U n ω) / (n : ℝ) ^ α) atTop = L)) :=
  prop_random_ae P U hUm hind hid hES hHS F Fe FΦ hFm hFem hFΦm hα hFe hbessel hΦle hincF hincΦ hLe hC'
    (fun n hn ω => ⟨(hincE n hn ω).1, (hincE n hn ω).2.1⟩) (fun n hn => Eventually.of_forall (hincE n hn · |>.2.2))

end Assembly

end MLEJets.RandomDesigns
