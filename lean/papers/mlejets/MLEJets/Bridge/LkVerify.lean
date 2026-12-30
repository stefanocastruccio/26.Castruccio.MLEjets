import MLEJets.Bridge.ConditionsInputsKL
import AsymptoticStats.ContiguityEigen

/-!
# `thm:lk-verify` (Verification), bounded case, finite form

`supp/tool_lik.tex`, Theorem `thm:lk-verify`: from pointwise symbol bounds (V1)–(V3) derive the hypotheses
(F1)–(F5), (E), (N) of `sec:lk-hyp` with `M_a = C_*Δ_aa m_a e_n`. Here, in the finite whitened representation
`FinRep` (`MLEJets.Bridge.ConditionsA`: `I + E_{u,η} = I + Φᵀdiag(r_{u,η})Φ`, `ΦᵀΦ = I`, weights `μ`, radii `ρ`,
envelopes `M`), the **bounded case** (`e_n = 1`, `1 + r ∈ [c,C]`), all class 1. (V2) is read in local coordinates,
`∂_{u_a} = Δ_aa∂_a`: `|∂_{u_a}r| ≤ C_bΔ_aa m_a`, `|∂_{u_a}∂_{u_b}r| ≤ C_bΔ_aaΔ_bb m_a m_b`.

* (F1): `specOn_of_range` (the spectrum of `I+E` lies in the range of `1+r`), `sig_le_of_range` (`σ(R) ≤ C`);
* (F2): `hF2_of_bounds` (`σ(∂_{u_a}R) ≤ sup|∂_{u_a}r| ≤ C_bΔ_aa sup m_a → 0`);
* (F3): `FinRep.hF3_specW` (existing: the Bessel identity, `μ = μ⁰`);
* (F4), envelope part: `hF4_of_bounds` (`∫M_a²dμ ≤ C_*²C`, `∫M_a⁴dμ ≤ C_*⁴(Δ sup m)²·Δ²∫m²dμ → 0`,
  `sup M_a → 0`);
* (F5): `hF5_of_density` (`dμ/dω ≤ C₀` and `∫_{|ω|≤A}dω ≤ C_vA^d`);
* (E): `hE_of_bounds` (`M_a = C_*Δ_aa m_a` with `C_* = max{C_b,1}`);
* (N): in the bounded case (`e_n = 1`) the bounds of (V2) in `η` are those of (N) verbatim (`HN1on`, `HNmixOn`,
  `HN2on` with `w = w'`), nothing to prove;
* (B): the theorem applied to the representation at the base point (same lemmas for `F'`).
* `lk_verify_bounded`: the conjunction.

The **truncated case** (`e_n = (1+|ω|)^{κ_n}`) is in `MLEJets.Bridge.LkVerifyTrunc`. Not formalized: the eigenvalue
part of (F4) (an assumption of (V3), passed through).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Filter Topology Set Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

section Symbols

variable {K k : ℕ}

/-- `xᵀ(I + Φᵀdiag(g)Φ)x = ∑ⱼ (1 + gⱼ)(Φx)ⱼ²` and `|Φx|² = |x|²` for an isometry `Φ`. -/
lemma quad_one_add_symMat (Φ : Matrix (Fin K) (Fin k) ℝ) (hΦ : Φᵀ * Φ = 1) (g : Fin K → ℝ) (x : Fin k → ℝ) :
    x ⬝ᵥ ((1 + symMat Φ g) *ᵥ x) = ∑ j, (1 + g j) * (Φ *ᵥ x) j ^ 2 ∧ x ⬝ᵥ x = ∑ j, (Φ *ᵥ x) j ^ 2 := by
  have hiso : x ⬝ᵥ x = (Φ *ᵥ x) ⬝ᵥ (Φ *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hΦ, one_mulVec]
  have hq : x ⬝ᵥ (symMat Φ g *ᵥ x) = (Φ *ᵥ x) ⬝ᵥ (diagonal g *ᵥ (Φ *ᵥ x)) := by
    rw [symMat, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hs : ∀ v : Fin K → ℝ, v ⬝ᵥ v = ∑ j, v j ^ 2 := fun v => by simp [dotProduct, sq]
  refine ⟨?_, by rw [hiso, hs]⟩
  rw [add_mulVec, one_mulVec, dotProduct_add, hq, hiso, hs]
  simp only [mulVec_diagonal, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **(F1), bounded case**: if `c ≤ 1 + gⱼ ≤ C` for every frequency, the spectrum of `I + Φᵀdiag(g)Φ` lies in
`[c,C]` (the spectrum of `I+E` on `V` lies in the range of `1+R`). -/
theorem eigen_mem_of_range (Φ : Matrix (Fin K) (Fin k) ℝ) (hΦ : Φᵀ * Φ = 1) (g : Fin K → ℝ) {c C : ℝ}
    (hg : ∀ j, c ≤ 1 + g j ∧ 1 + g j ≤ C) (i : Fin k) :
    c ≤ 1 + (symMat_isHermitian Φ g).eigenvalues i ∧ 1 + (symMat_isHermitian Φ g).eigenvalues i ≤ C := by
  refine AsymptoticStats.eigenvalues_one_add_mem_of_quad (symMat_isHermitian Φ g) (fun x => ?_) i
  obtain ⟨h1, h2⟩ := quad_one_add_symMat Φ hΦ g x
  rw [h1, h2, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hg j).1 (sq_nonneg _),
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hg j).2 (sq_nonneg _)⟩

/-- `σ(G) ≤ B` when `|gⱼ| ≤ B` for every frequency (`σ(g⊕c) ≤ sup|g|`). -/
lemma sig_le_of_abs_le (Φ : Matrix (Fin K) (Fin k) ℝ) (hΦ : Φᵀ * Φ = 1) (g : Fin K → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j, |g j| ≤ B) : sig Φ g ≤ B :=
  (sig_le_sup Φ hΦ g).trans ((pi_norm_le_iff_of_nonneg hB).2 fun j => by rw [Real.norm_eq_abs]; exact h j)

end Symbols

namespace FinRep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} (R : FinRep q N m)

/-- **(F1) of `thm:lk-verify`, bounded case** (class 1): `1 + r ∈ [c,C]` on `𝒰ₙ × H` gives the spectral part of (F1)
(`SpecOn`) and `σ(R_{u,η}) ≤ max{C - 1, 1 - c}`. -/
theorem specOn_of_range {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {c C : ℝ} (hcC : c ≤ C)
    (h : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j, c ≤ 1 + R.r n u η j ∧ 1 + R.r n u η j ≤ C) :
    R.SpecOn 𝒰 H c C ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, sig (R.Φ n) (R.r n u η) ≤ max (C - 1) (1 - c) := by
  refine ⟨h.mono fun n hn u hu η hη i => eigen_mem_of_range _ (R.Φ_iso n) _ (hn u hu η hη) i, ?_⟩
  filter_upwards [h] with n hn u hu η hη
  have hB : 0 ≤ max (C - 1) (1 - c) := by
    rcases le_total 0 (C - 1) with h0 | h0
    · exact le_max_of_le_left h0
    · exact le_max_of_le_right (by linarith)
  refine sig_le_of_abs_le _ (R.Φ_iso n) _ hB fun j => ?_
  have := hn u hu η hη j
  rw [abs_le]; constructor
  · linarith [le_max_right (C - 1) (1 - c)]
  · linarith [le_max_left (C - 1) (1 - c)]


/-- **(F2) of `thm:lk-verify`, bounded case** (class 1). If balls lie in `𝒰ₙ` eventually ((P)), `|∂_{u_a}r| ≤ C_bΔ_aa m_a`
on `𝒰ₙ × H` ((V2) in local coordinates), and `Δ_aa sup m_a → 0` ((V3)), then (F2) holds on `H`. -/
theorem hF2_of_bounds {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} (hball : ∀ T : ℝ, ∀ᶠ n in atTop,
      Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    {Δ : ℕ → Fin q → ℝ} {mₑ : ∀ n, Fin q → Fin (R.K n) → ℝ} {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hd : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ a j, |R.dr n a u η j| ≤ Cb * (Δ n a * mₑ n a j))
    (hsup : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ j, Δ n a * mₑ n a j ≤ ε) : R.HF2 H := by
  intro T ε hε
  have hsup' : ∀ᶠ n in atTop, ∀ a j, Δ n a * mₑ n a j ≤ ε / (Cb + 1) := by
    rw [eventually_all]; intro a; exact hsup a _ (by positivity)
  filter_upwards [hball T, hd, hsup'] with n hb hn hs u hu η hη a
  refine sig_le_of_abs_le _ (R.Φ_iso n) _ hε.le fun j => (hn u (hb (by simpa using hu)) η hη a j).trans ?_
  calc Cb * (Δ n a * mₑ n a j) ≤ Cb * (ε / (Cb + 1)) := mul_le_mul_of_nonneg_left (hs a j) hCb
    _ ≤ (Cb + 1) * (ε / (Cb + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε := by field_simp

/-- **(F4), envelope part, of `thm:lk-verify`, bounded case** (class 1). With `M_a = C_*Δ_aa m_a`, `Δ, m, μ ≥ 0`,
`Δ_aa²∫m_a²dμ ≤ C` ((V3)) and `Δ_aa sup m_a → 0` ((V3)): `∫M_a²dμ ≤ C_*²C`,
`∫M_a⁴dμ ≤ C_*⁴(Δ_aa sup m_a)²Δ_aa²∫m_a²dμ → 0`, `sup M_a → 0`. -/
theorem hF4_of_bounds {Δ : ℕ → Fin q → ℝ} {mₑ : ∀ n, Fin q → Fin (R.K n) → ℝ} {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hM : ∀ n a j, R.M n a j = Cs * (Δ n a * mₑ n a j)) (hΔm : ∀ n a j, 0 ≤ Δ n a * mₑ n a j)
    (hμ : ∀ᶠ n in atTop, ∀ j, 0 ≤ R.μ n j)
    (hL2 : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ a, ∑ j, (Δ n a * mₑ n a j) ^ 2 * R.μ n j ≤ C)
    (hsup : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ j, Δ n a * mₑ n a j ≤ ε) : R.HF4 := by
  obtain ⟨C, hC⟩ := hL2
  refine ⟨fun n a j => by rw [hM]; exact mul_nonneg hCs (hΔm n a j), ⟨Cs ^ 2 * C, ?_⟩, fun a => ?_,
    fun a A ε hε => ?_⟩
  · filter_upwards [hC] with n hn a
    calc ∑ j, R.M n a j ^ 2 * R.μ n j = Cs ^ 2 * ∑ j, (Δ n a * mₑ n a j) ^ 2 * R.μ n j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [hM]; ring
      _ ≤ Cs ^ 2 * C := mul_le_mul_of_nonneg_left (hn a) (sq_nonneg _)
  · -- `∑ M⁴ μ ≤ Cs⁴ ε² ∑ (Δm)² μ ≤ Cs⁴ ε² C`
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hC0 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ C := by
      filter_upwards [hC, hμ] with n hn hμn
      exact (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hμn j)).trans (hn a)
    obtain ⟨n₀, hn₀⟩ := (hC0.and hC).exists
    have hCpos : 0 ≤ C := hn₀.1
    set δ := Real.sqrt (ε / (2 * (Cs ^ 4 * C + 1)))
    have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
    have hδ2 : δ ^ 2 = ε / (2 * (Cs ^ 4 * C + 1)) := Real.sq_sqrt (by positivity)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hsup a δ hδ).and (hC.and hμ))
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨hs, hCn, hμn⟩ := hN₀ n hn
    have h0 : 0 ≤ ∑ j, R.M n a j ^ 4 * R.μ n j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hμn j)
    have hle : ∑ j, R.M n a j ^ 4 * R.μ n j ≤ Cs ^ 4 * δ ^ 2 * C := by
      calc ∑ j, R.M n a j ^ 4 * R.μ n j ≤ ∑ j, Cs ^ 4 * δ ^ 2 * ((Δ n a * mₑ n a j) ^ 2 * R.μ n j) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [hM]
            have h1 : (Δ n a * mₑ n a j) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (hΔm n a j) (hs j) 2
            have h2 : 0 ≤ (Δ n a * mₑ n a j) ^ 2 * R.μ n j := mul_nonneg (sq_nonneg _) (hμn j)
            calc (Cs * (Δ n a * mₑ n a j)) ^ 4 * R.μ n j
                = Cs ^ 4 * (Δ n a * mₑ n a j) ^ 2 * ((Δ n a * mₑ n a j) ^ 2 * R.μ n j) := by ring
              _ ≤ Cs ^ 4 * δ ^ 2 * ((Δ n a * mₑ n a j) ^ 2 * R.μ n j) := by
                  apply mul_le_mul_of_nonneg_right _ h2
                  exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Cs ^ 4 * δ ^ 2 * ∑ j, (Δ n a * mₑ n a j) ^ 2 * R.μ n j := by rw [Finset.mul_sum]
        _ ≤ Cs ^ 4 * δ ^ 2 * C := mul_le_mul_of_nonneg_left (hCn a) (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    calc ∑ j, R.M n a j ^ 4 * R.μ n j ≤ Cs ^ 4 * δ ^ 2 * C := hle
      _ = ε * (Cs ^ 4 * C) / (2 * (Cs ^ 4 * C + 1)) := by rw [hδ2]; ring
      _ < ε := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [mul_nonneg hε.le (show 0 ≤ Cs ^ 4 * C by positivity)]
  · filter_upwards [hsup a (ε / (Cs + 1)) (by positivity)] with n hn j _
    rw [hM]
    calc Cs * (Δ n a * mₑ n a j) ≤ Cs * (ε / (Cs + 1)) := mul_le_mul_of_nonneg_left (hn j) hCs
      _ ≤ (Cs + 1) * (ε / (Cs + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := by field_simp

/-- **(E) of `thm:lk-verify`, bounded case** (class 1). If on `𝒰ₙ × H` the symbol is twice differentiable in `u` (the
`C²` part of (V2)) with `|∂_{u_a}r| ≤ C_bΔ_aa m_a` and `|∂_{u_a}∂_{u_b}r| ≤ C_bΔ_aaΔ_bb m_a m_b`, then (E) holds with
`M_a = C_*Δ_aa m_a` for any `C_* ≥ max{C_b, 1}`. -/
theorem hE_of_bounds {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {Δ : ℕ → Fin q → ℝ}
    {mₑ : ∀ n, Fin q → Fin (R.K n) → ℝ} {Cb Cs : ℝ} (hCs : max Cb 1 ≤ Cs)
    (hM : ∀ n a j, R.M n a j = Cs * (Δ n a * mₑ n a j)) (hΔm : ∀ n a j, 0 ≤ Δ n a * mₑ n a j)
    (h : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j,
      HasFDerivAt (fun v => R.r n v η j) (R.Dr n u η j) u ∧
      (∀ a, HasFDerivAt (fun v => R.Dr n v η j (Pi.single a 1)) (R.D2r n a u η j) u) ∧
      (∀ a, |R.Dr n u η j (Pi.single a 1)| ≤ Cb * (Δ n a * mₑ n a j)) ∧
      (∀ a b, |R.D2r n a u η j (Pi.single b 1)| ≤ Cb * ((Δ n a * mₑ n a j) * (Δ n b * mₑ n b j)))) :
    R.HE 𝒰 H := by
  have hCb : Cb ≤ Cs := (le_max_left _ _).trans hCs
  have h1 : 1 ≤ Cs := (le_max_right _ _).trans hCs
  filter_upwards [h] with n hn u hu η hη j
  obtain ⟨hd1, hd2, hb1, hb2⟩ := hn u hu η hη j
  refine ⟨hd1, hd2, fun a => ?_, fun a b => ?_⟩
  · rw [hM]; exact (hb1 a).trans (mul_le_mul_of_nonneg_right hCb (hΔm n a j))
  · rw [hM, hM]
    have hp := mul_nonneg (hΔm n a j) (hΔm n b j)
    calc |R.D2r n a u η j (Pi.single b 1)| ≤ Cb * ((Δ n a * mₑ n a j) * (Δ n b * mₑ n b j)) := hb2 a b
      _ ≤ (Cs * Cs) * ((Δ n a * mₑ n a j) * (Δ n b * mₑ n b j)) :=
          mul_le_mul_of_nonneg_right (by nlinarith) hp
      _ = Cs * (Δ n a * mₑ n a j) * (Cs * (Δ n b * mₑ n b j)) := by ring

/-- **(F5) of `thm:lk-verify`** ((V1): `dμ/dω ≤ C₀`, class 1). If `0 ≤ μ ≤ C₀λ` (`λ` the finite form of `dω`) and
`∫_{|ω|≤A}dω ≤ C_vA^d` for `A ≥ 1`, then (F5) holds with constant `C₀ max{C_v,1}`. -/
theorem hF5_of_density (lam : ∀ n, Fin (R.K n) → ℝ) {C₀ Cv : ℝ} (hC₀ : 0 ≤ C₀) (d : ℕ)
    (h : ∀ᶠ n in atTop, (∀ j, 0 ≤ lam n j) ∧ (∀ j, 0 ≤ R.μ n j) ∧ (∀ j, R.μ n j ≤ C₀ * lam n j) ∧
      ∀ A : ℝ, 1 ≤ A → ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ A), lam n j ≤ Cv * A ^ d) :
    R.HF5 lam (C₀ * max Cv 1) d := by
  refine ⟨mul_nonneg hC₀ (le_max_of_le_right zero_le_one),
    h.mono fun n ⟨hl, hμ0, hμ, hvol⟩ => ⟨hl, fun A hA => ⟨?_, ?_⟩⟩⟩
  · intro g B hB0 hgB
    set S := Finset.univ.filter (fun j => R.ρ n j ≤ A)
    have hB : ∀ j ∈ S, |g j| * R.μ n j ≤ B * (C₀ * lam n j) := fun j hj =>
      mul_le_mul (hgB j (Finset.mem_filter.1 hj).2) (hμ j) (hμ0 j)
        ((abs_nonneg _).trans (hgB j (Finset.mem_filter.1 hj).2))
    calc ∑ j ∈ S, |g j| * R.μ n j ≤ ∑ j ∈ S, B * (C₀ * lam n j) := Finset.sum_le_sum hB
      _ = B * C₀ * ∑ j ∈ S, lam n j := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
      _ ≤ B * C₀ * (Cv * A ^ d) := mul_le_mul_of_nonneg_left (hvol A hA) (by positivity)
      _ ≤ B * C₀ * (max Cv 1 * A ^ d) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = C₀ * max Cv 1 * A ^ d * B := by ring
  · intro g
    set S := Finset.univ.filter (fun j => A < R.ρ n j)
    calc ∑ j ∈ S, g j ^ 2 * R.μ n j ≤ ∑ j ∈ S, g j ^ 2 * (C₀ * lam n j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hμ j) (sq_nonneg _)
      _ = C₀ * ∑ j ∈ S, g j ^ 2 * lam n j := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
      _ ≤ C₀ * max Cv 1 * ∑ j ∈ S, g j ^ 2 * lam n j := by
          have h0 : 0 ≤ ∑ j ∈ S, g j ^ 2 * lam n j := Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hl j)
          nlinarith [le_max_right Cv 1, mul_le_mul_of_nonneg_left (le_max_right Cv 1) (mul_nonneg hC₀ h0)]

/-- **`thm:lk-verify`, bounded case, finite form** (class 1). Hypotheses: (P) balls in `𝒰ₙ`; (V1) `μ` satisfies (F3)
(e.g. `μ = μ⁰`, `hF3_specW`), `0 ≤ μ ≤ C₀λ`, `∫_{|ω|≤A}λ ≤ C_vA^d`; (V2) bounded case:
`1 + r ∈ [c,C]`, `C²` in `u` with `|∂_{u_a}r| ≤ C_bΔ_aa m_a`, `|∂_{u_a}∂_{u_b}r| ≤ C_bΔ_aaΔ_bb m_a m_b` on `𝒰ₙ × H`;
(V3) `Δ_aa²∫m_a²dμ ≤ C`, `Δ_aa sup m_a → 0`. With `M_a = C_*Δ_aa m_a`, `C_* ≥ max{C_b,1}`: (F1) (spectrum in `[c,C]`,
`σ(R) ≤ max{C-1,1-c}`), (F2) on `H`, (F3), (F4) (envelope part), (F5) and (E) on `𝒰ₙ × H` hold. ((N) is (V2) in `η`
verbatim in the bounded case.) -/
theorem lk_verify_bounded {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hF3 : R.HF3) (lam : ∀ n, Fin (R.K n) → ℝ) {C₀ Cv : ℝ} (hC₀ : 0 ≤ C₀) (d : ℕ)
    (hV1 : ∀ᶠ n in atTop, (∀ j, 0 ≤ lam n j) ∧ (∀ j, 0 ≤ R.μ n j) ∧ (∀ j, R.μ n j ≤ C₀ * lam n j) ∧
      ∀ A : ℝ, 1 ≤ A → ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ A), lam n j ≤ Cv * A ^ d)
    {c C : ℝ} (hcC : c ≤ C)
    (hrange : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j, c ≤ 1 + R.r n u η j ∧ 1 + R.r n u η j ≤ C)
    {Δ : ℕ → Fin q → ℝ} {mₑ : ∀ n, Fin q → Fin (R.K n) → ℝ} {Cb Cs : ℝ} (hCb : 0 ≤ Cb) (hCs : max Cb 1 ≤ Cs)
    (hM : ∀ n a j, R.M n a j = Cs * (Δ n a * mₑ n a j)) (hΔm : ∀ n a j, 0 ≤ Δ n a * mₑ n a j)
    (hV2 : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ j,
      HasFDerivAt (fun v => R.r n v η j) (R.Dr n u η j) u ∧
      (∀ a, HasFDerivAt (fun v => R.Dr n v η j (Pi.single a 1)) (R.D2r n a u η j) u) ∧
      (∀ a, |R.Dr n u η j (Pi.single a 1)| ≤ Cb * (Δ n a * mₑ n a j)) ∧
      (∀ a b, |R.D2r n a u η j (Pi.single b 1)| ≤ Cb * ((Δ n a * mₑ n a j) * (Δ n b * mₑ n b j))))
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∑ j, (Δ n a * mₑ n a j) ^ 2 * R.μ n j ≤ C')
    (hsup : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ j, Δ n a * mₑ n a j ≤ ε) :
    (R.SpecOn 𝒰 H c C ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, sig (R.Φ n) (R.r n u η) ≤ max (C - 1) (1 - c)) ∧
    R.HF2 H ∧ R.HF3 ∧ R.HF4 ∧ R.HF5 lam (C₀ * max Cv 1) d ∧ R.HE 𝒰 H := by
  have hd : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ a j, |R.dr n a u η j| ≤ Cb * (Δ n a * mₑ n a j) :=
    hV2.mono fun n hn u hu η hη a j => (hn u hu η hη j).2.2.1 a
  exact ⟨R.specOn_of_range hcC hrange, R.hF2_of_bounds hball hCb hd hsup, hF3,
    R.hF4_of_bounds ((le_max_right _ _).trans hCs |> fun h => zero_le_one.trans h) hM hΔm
      (hV1.mono fun n hn => hn.2.1) hL2 hsup,
    R.hF5_of_density lam hC₀ d hV1, R.hE_of_bounds hCs hM hΔm hV2⟩

end FinRep

end MLEJets.Bridge
