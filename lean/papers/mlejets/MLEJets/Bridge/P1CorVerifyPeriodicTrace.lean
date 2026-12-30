import MLEJets.Bridge.P1CorVerifyPeriodicQuad
import MLEJets.Bridge.P1CorVerifyPeriodicGeom

/-!
# Trace bounds for the matrix spectral density of a periodic pattern

Paper: `supp/part1.tex`, proof of the information part of `thm:gdperiodic` (l.452-488) and `prop:gdpattern`
(l.509-517). The matrix layer of the excluded-frequency bound and of the domination: from the form bound
`|y^*My| ≤ S·y^*Gy` (`quad_G_abs_le`), `tr{(G⁻¹M)²} ≤ p·S²`.

General (any finite index type, complex matrices):
* `herm_eig_abs_le`: a Hermitian `N` with `|x^*Nx| ≤ S|x|²` has eigenvalues in `[-S, S]`;
* `herm_trace_sq_eq`, **`herm_trace_sq_le`**: `tr(N²) = Σλ_i²≤ p·S²`;
* `posDef_whiten`: for `G ≻ 0` there is `K` with `K^*GK = 1` and `G⁻¹ = KK^*` (`K = UΛ^{-1/2}`, no CFC needed);
* **`trace_GinvM_sq_le`**: `G ≻ 0`, `M` Hermitian, `|x^*Mx| ≤ S·x^*Gx` give `Re tr(G⁻¹MG⁻¹M) ≤ p·S²`;
* `trace_GinvM_sq_nonneg`: `0 ≤ Re tr(G⁻¹MG⁻¹M)`;
* **`trace_GinvAB_le`**: `|Re tr(G⁻¹AG⁻¹B)| ≤ p·S²` when `A`, `B` are both `S`-dominated (polarization).

Periodic patterns (namespace `PerPattern`):
* `G_isHermitian`;
* **`trace_G_sq_le`**: for `G_h(ω) ≻ 0` and `|g(ω_q)| ≤ S f(ω_q)` on every alias,
  `Re tr(G_h[f]⁻¹G_h[g]G_h[f]⁻¹G_h[g]) ≤ p·S²` (the bound `‖𝓑_h‖ ≤ sup|s|` of l.480 in trace form);
* **`trace_G_ab_le`**: the same for two score densities `g_a`, `g_b`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Matrix Complex
open scoped ComplexOrder

section Herm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `x^*(K^*AK)x = (Kx)^*A(Kx)`. -/
lemma quad_conjTranspose (A K : Matrix n n ℂ) (x : n → ℂ) :
    star x ⬝ᵥ ((Kᴴ * A * K) *ᵥ x) = star (K *ᵥ x) ⬝ᵥ (A *ᵥ (K *ᵥ x)) := by
  rw [star_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

/-- The unit eigenvectors: `v^*v = 1`. -/
lemma star_eigvec_dot {N : Matrix n n ℂ} (hN : N.IsHermitian) (i : n) :
    star ⇑(hN.eigenvectorBasis i) ⬝ᵥ ⇑(hN.eigenvectorBasis i) = 1 := by
  have h1 := hN.eigenvectorBasis.orthonormal.1 i
  have h2 : inner ℂ (hN.eigenvectorBasis i) (hN.eigenvectorBasis i) = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, h1]; simp
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h2
  exact h2

/-- A Hermitian `N` with `|x^*Nx| ≤ S|x|²` has eigenvalues in `[-S, S]`. -/
lemma herm_eig_abs_le {N : Matrix n n ℂ} (hN : N.IsHermitian) {S : ℝ}
    (hS : ∀ x : n → ℂ, ‖star x ⬝ᵥ (N *ᵥ x)‖ ≤ S * (star x ⬝ᵥ x).re) (i : n) :
    |hN.eigenvalues i| ≤ S := by
  rw [hN.eigenvalues_eq i]
  have := hS (hN.eigenvectorBasis i)
  rw [star_eigvec_dot, Complex.one_re, mul_one] at this
  exact (Complex.abs_re_le_norm _).trans this

/-- `tr(N²) = Σλ_i²` for Hermitian `N`. -/
lemma herm_trace_sq_eq {N : Matrix n n ℂ} (hN : N.IsHermitian) :
    (N * N).trace = ∑ i, ((hN.eigenvalues i ^ 2 : ℝ) : ℂ) := by
  set U : Matrix n n ℂ := (hN.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ hN.eigenvalues)
  have hspec : N = U * D * star U := by
    have := hN.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have e : N * N = U * (D * D * star U) := by
    rw [hspec]
    calc U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e, trace_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one, diagonal_mul_diagonal, trace_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq]

/-- **`tr(N²) ≤ p·S²`** for a Hermitian `N` with `|x^*Nx| ≤ S|x|²`. -/
theorem herm_trace_sq_le {N : Matrix n n ℂ} (hN : N.IsHermitian) {S : ℝ}
    (hS : ∀ x : n → ℂ, ‖star x ⬝ᵥ (N *ᵥ x)‖ ≤ S * (star x ⬝ᵥ x).re) :
    (N * N).trace.re ≤ Fintype.card n * S ^ 2 := by
  rw [herm_trace_sq_eq hN, Complex.re_sum]
  simp only [Complex.ofReal_re]
  calc ∑ i, hN.eigenvalues i ^ 2 ≤ ∑ _i : n, S ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          have := herm_eig_abs_le hN hS i
          exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
    _ = _ := by simp

lemma herm_trace_sq_nonneg {N : Matrix n n ℂ} (hN : N.IsHermitian) : 0 ≤ (N * N).trace.re := by
  rw [herm_trace_sq_eq hN, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by simp only [Complex.ofReal_re]; positivity

/-- **Whitening** of `G ≻ 0` without the CFC: `K = UΛ^{-1/2}` has `K^*GK = 1` and `G⁻¹ = KK^*`. -/
lemma posDef_whiten {G : Matrix n n ℂ} (hG : G.PosDef) :
    ∃ K : Matrix n n ℂ, Kᴴ * G * K = 1 ∧ G⁻¹ = K * Kᴴ := by
  have hH := hG.isHermitian
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hspec : G = U * D * star U := by
    have := hH.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set μ : n → ℂ := fun i => ((Real.sqrt (hH.eigenvalues i))⁻¹ : ℝ)
  have hDμ : D * diagonal μ * diagonal μ = 1 := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    have hp := hG.eigenvalues_pos i
    have hs : Real.sqrt (hH.eigenvalues i) ^ 2 = hH.eigenvalues i := Real.sq_sqrt hp.le
    have hs0 : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    simp only [Function.comp_apply, μ]
    have e : hH.eigenvalues i * (Real.sqrt (hH.eigenvalues i))⁻¹ * (Real.sqrt (hH.eigenvalues i))⁻¹ = 1 := by
      rw [mul_assoc, ← mul_inv, ← sq, hs, mul_inv_cancel₀ hp.ne']
    have e' := congrArg (fun r : ℝ => (r : ℂ)) e
    simp only [Complex.ofReal_mul, Complex.ofReal_one] at e'
    exact e'
  have hμs : (diagonal μ)ᴴ = diagonal μ := by
    rw [diagonal_conjTranspose]; congr 1
  refine ⟨U * diagonal μ, ?_, ?_⟩
  · rw [conjTranspose_mul, hμs, hspec, ← star_eq_conjTranspose]
    calc diagonal μ * star U * (U * D * star U) * (U * diagonal μ)
        = diagonal μ * (star U * U) * D * (star U * U) * diagonal μ := by simp only [Matrix.mul_assoc]
      _ = D * diagonal μ * diagonal μ := by
          rw [hUU, Matrix.mul_one, Matrix.mul_one]
          simp only [D, diagonal_mul_diagonal]; congr 1; funext i; ring
      _ = 1 := hDμ
  · refine Matrix.inv_eq_right_inv ?_
    rw [conjTranspose_mul, hμs, hspec, ← star_eq_conjTranspose]
    calc U * D * star U * (U * diagonal μ * (diagonal μ * star U))
        = U * (D * (star U * U) * diagonal μ * diagonal μ) * star U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hDμ, Matrix.mul_one, hUU']

/-- `tr(G⁻¹AG⁻¹B) = tr(N_AN_B)` with `N = K^*·K`, `K` the whitening of `G`. -/
lemma trace_Ginv_whiten {G : Matrix n n ℂ} {K : Matrix n n ℂ} (hinv : G⁻¹ = K * Kᴴ) (A B : Matrix n n ℂ) :
    (G⁻¹ * A * G⁻¹ * B).trace = ((Kᴴ * A * K) * (Kᴴ * B * K)).trace := by
  rw [hinv]
  calc (K * Kᴴ * A * (K * Kᴴ) * B).trace = (K * (Kᴴ * A * K * Kᴴ * B)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Kᴴ * A * K * Kᴴ * B * K).trace := by rw [trace_mul_comm]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **`Re tr{(G⁻¹M)²} ≤ p·S²`** for `G ≻ 0`, `M` Hermitian and `|x^*Mx| ≤ S·x^*Gx`. -/
theorem trace_GinvM_sq_le {G M : Matrix n n ℂ} (hG : G.PosDef) (hM : M.IsHermitian) {S : ℝ}
    (hS : ∀ x : n → ℂ, ‖star x ⬝ᵥ (M *ᵥ x)‖ ≤ S * (star x ⬝ᵥ (G *ᵥ x)).re) :
    (G⁻¹ * M * G⁻¹ * M).trace.re ≤ Fintype.card n * S ^ 2 := by
  obtain ⟨K, hK, hinv⟩ := posDef_whiten hG
  rw [trace_Ginv_whiten hinv]
  refine herm_trace_sq_le (isHermitian_conjTranspose_mul_mul K hM) fun x => ?_
  have := hS (K *ᵥ x)
  rw [← quad_conjTranspose G K x, hK, one_mulVec, ← quad_conjTranspose M K x] at this
  exact this

lemma trace_GinvM_sq_nonneg {G M : Matrix n n ℂ} (hG : G.PosDef) (hM : M.IsHermitian) :
    0 ≤ (G⁻¹ * M * G⁻¹ * M).trace.re := by
  obtain ⟨K, -, hinv⟩ := posDef_whiten hG
  rw [trace_Ginv_whiten hinv]
  exact herm_trace_sq_nonneg (isHermitian_conjTranspose_mul_mul K hM)

lemma trace_Ginv_add (Gi X Y : Matrix n n ℂ) :
    (Gi * (X + Y) * Gi * (X + Y)).trace =
      (Gi * X * Gi * X).trace + 2 * (Gi * X * Gi * Y).trace + (Gi * Y * Gi * Y).trace := by
  have hc : (Gi * Y * Gi * X).trace = (Gi * X * Gi * Y).trace := by
    rw [Matrix.mul_assoc (Gi * Y), trace_mul_comm]; simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_add, Matrix.add_mul, trace_add, hc]
  ring

/-- **The off-diagonal bound** `|Re tr(G⁻¹AG⁻¹B)| ≤ ½{Re tr(G⁻¹AG⁻¹A) + Re tr(G⁻¹BG⁻¹B)}` (polarization). -/
lemma trace_GinvAB_abs_le_half {G A B : Matrix n n ℂ} (hG : G.PosDef) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |(G⁻¹ * A * G⁻¹ * B).trace.re| ≤
      ((G⁻¹ * A * G⁻¹ * A).trace.re + (G⁻¹ * B * G⁻¹ * B).trace.re) / 2 := by
  have h1 := trace_GinvM_sq_nonneg hG (hA.add hB)
  have h2 := trace_GinvM_sq_nonneg hG (hA.add hB.neg)
  rw [trace_Ginv_add] at h1 h2
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, trace_neg, Complex.add_re, Complex.neg_re] at h1 h2
  have e : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
  rw [e] at h1 h2
  simp only [Complex.neg_re] at h2
  rw [abs_le]; constructor <;> linarith

/-- **`|Re tr(G⁻¹AG⁻¹B)| ≤ p(S_A² + S_B²)/2`** for `S_A`-, `S_B`-dominated Hermitian `A`, `B`. -/
theorem trace_GinvAB_le {G A B : Matrix n n ℂ} (hG : G.PosDef) (hA : A.IsHermitian) (hB : B.IsHermitian)
    {SA SB : ℝ} (hSA : ∀ x : n → ℂ, ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ SA * (star x ⬝ᵥ (G *ᵥ x)).re)
    (hSB : ∀ x : n → ℂ, ‖star x ⬝ᵥ (B *ᵥ x)‖ ≤ SB * (star x ⬝ᵥ (G *ᵥ x)).re) :
    |(G⁻¹ * A * G⁻¹ * B).trace.re| ≤ Fintype.card n * (SA ^ 2 + SB ^ 2) / 2 := by
  have := trace_GinvAB_abs_le_half hG hA hB
  have h1 := trace_GinvM_sq_le hG hA hSA
  have h2 := trace_GinvM_sq_le hG hB hSB
  linarith

end Herm

namespace PerPattern

variable {d p : ℕ} (P : PerPattern d p)

/-- `G_h` is Hermitian. -/
lemma G_isHermitian (h : ℝ) (f : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) : (P.G h f ω).IsHermitian := by
  ext r s
  rw [conjTranspose_apply, P.G_conj h f ω s r]
  simp

/-- **The trace form of the excluded-frequency bound** (l.480): for `G_h[f](ω) ≻ 0` and `|g(ω_q)| ≤ S f(ω_q)`
on every alias, `Re tr(G_h[f]⁻¹G_h[g]G_h[f]⁻¹G_h[g]) ≤ p·S²`. -/
theorem trace_G_sq_le {h S : ℝ} {f g : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ}
    (hf : Summable fun k => f (P.als h ω k)) (hg : Summable fun k => g (P.als h ω k))
    (hgf : ∀ k, |g (P.als h ω k)| ≤ S * f (P.als h ω k)) (hpd : (P.G h f ω).PosDef) :
    ((P.G h f ω)⁻¹ * P.G h g ω * (P.G h f ω)⁻¹ * P.G h g ω).trace.re ≤ p * S ^ 2 := by
  have := trace_GinvM_sq_le hpd (P.G_isHermitian h g ω) (S := S) fun y => P.quad_G_abs_le hf hg hgf y
  simpa using this

lemma trace_G_sq_nonneg {h : ℝ} {f g : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} (hpd : (P.G h f ω).PosDef) :
    0 ≤ ((P.G h f ω)⁻¹ * P.G h g ω * (P.G h f ω)⁻¹ * P.G h g ω).trace.re :=
  trace_GinvM_sq_nonneg hpd (P.G_isHermitian h g ω)

/-- **The two-score version**: `|Re tr(G_h⁻¹∂_aG_hG_h⁻¹∂_bG_h)| ≤ p(S_a² + S_b²)/2` when `|∂_af(ω_q)| ≤ S_af(ω_q)`
and `|∂_bf(ω_q)| ≤ S_bf(ω_q)` on every alias (the integrand of `Ĩ^per_{h,ab}`). -/
theorem trace_G_ab_le {h Sa Sb : ℝ} {f ga gb : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ}
    (hf : Summable fun k => f (P.als h ω k)) (hga : Summable fun k => ga (P.als h ω k))
    (hgb : Summable fun k => gb (P.als h ω k))
    (hgaf : ∀ k, |ga (P.als h ω k)| ≤ Sa * f (P.als h ω k))
    (hgbf : ∀ k, |gb (P.als h ω k)| ≤ Sb * f (P.als h ω k)) (hpd : (P.G h f ω).PosDef) :
    |((P.G h f ω)⁻¹ * P.G h ga ω * (P.G h f ω)⁻¹ * P.G h gb ω).trace.re| ≤ p * (Sa ^ 2 + Sb ^ 2) / 2 := by
  have := trace_GinvAB_le hpd (P.G_isHermitian h ga ω) (P.G_isHermitian h gb ω) (SA := Sa) (SB := Sb)
    (fun y => P.quad_G_abs_le hf hga hgaf y) (fun y => P.quad_G_abs_le hf hgb hgbf y)
  simpa using this

/-- **The domination of `Ĩ^per`** (`prop:gdpattern`, l.513): if on the Voronoi cell `G_h(ω) ≻ 0` and
`|∂_af(ω_q)| ≤ S_a(ω)f(ω_q)`, `|∂_bf(ω_q)| ≤ S_b(ω)f(ω_q)` on every alias, with `S_a²`, `S_b²` integrable on the cell,
then `|Ĩ^per_{h,ab}| ≤ |D|/(2(2π)^d)·p/2·∫_{C_{h,Λ}}(S_a² + S_b²)`. -/
theorem Iper_abs_le {q : ℕ} {vD h : ℝ} (hvD : 0 ≤ vD) {f : (Fin d → ℝ) → ℝ} {g : Fin q → (Fin d → ℝ) → ℝ}
    {a b : Fin q} {Sa Sb : (Fin d → ℝ) → ℝ}
    (hf : ∀ ω ∈ P.cell h, Summable fun k => f (P.als h ω k))
    (hg : ∀ c, ∀ ω ∈ P.cell h, Summable fun k => g c (P.als h ω k))
    (hga : ∀ ω ∈ P.cell h, ∀ k, |g a (P.als h ω k)| ≤ Sa ω * f (P.als h ω k))
    (hgb : ∀ ω ∈ P.cell h, ∀ k, |g b (P.als h ω k)| ≤ Sb ω * f (P.als h ω k))
    (hpd : ∀ ω ∈ P.cell h, (P.G h f ω).PosDef)
    (hint : MeasureTheory.IntegrableOn (fun ω => Sa ω ^ 2 + Sb ω ^ 2) (P.cell h)) :
    |P.Iper vD h f g a b| ≤ vD / (2 * (2 * Real.pi) ^ d) *
      ∫ ω in P.cell h, p * (Sa ω ^ 2 + Sb ω ^ 2) / 2 := by
  rw [PerPattern.Iper, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  refine MeasureTheory.norm_integral_le_of_norm_le ((hint.const_mul p).div_const 2) ?_
  refine MeasureTheory.ae_restrict_of_forall_mem (P.cell_measurable h) fun ω hω => ?_
  rw [Real.norm_eq_abs, mul_div_assoc]
  have := P.trace_G_ab_le (hf ω hω) (hg a ω hω) (hg b ω hω) (hga ω hω) (hgb ω hω) (hpd ω hω)
  linarith

/-- **The upper Assumption-C comparison** for `Ĩ^per`: with `S_a = S_b = S` on the cell, `Ĩ^per_{h,aa} ≤
|D|p/(2(2π)^d)∫_{C_{h,Λ}}S²`. -/
theorem Iper_diag_le {q : ℕ} {vD h : ℝ} (hvD : 0 ≤ vD) {f : (Fin d → ℝ) → ℝ} {g : Fin q → (Fin d → ℝ) → ℝ}
    {a : Fin q} {S : (Fin d → ℝ) → ℝ}
    (hf : ∀ ω ∈ P.cell h, Summable fun k => f (P.als h ω k))
    (hg : ∀ c, ∀ ω ∈ P.cell h, Summable fun k => g c (P.als h ω k))
    (hga : ∀ ω ∈ P.cell h, ∀ k, |g a (P.als h ω k)| ≤ S ω * f (P.als h ω k))
    (hpd : ∀ ω ∈ P.cell h, (P.G h f ω).PosDef)
    (hint : MeasureTheory.IntegrableOn (fun ω => S ω ^ 2) (P.cell h)) :
    P.Iper vD h f g a a ≤ vD * p / (2 * (2 * Real.pi) ^ d) * ∫ ω in P.cell h, S ω ^ 2 := by
  have := P.Iper_abs_le hvD hf hg hga hga hpd (by simpa [← two_mul, MeasureTheory.IntegrableOn] using hint.const_mul 2)
  have e : (∫ ω in P.cell h, (p : ℝ) * (S ω ^ 2 + S ω ^ 2) / 2) = p * ∫ ω in P.cell h, S ω ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]; congr 1; funext ω; ring
  rw [e] at this
  calc P.Iper vD h f g a a ≤ |P.Iper vD h f g a a| := le_abs_self _
    _ ≤ _ := this
    _ = _ := by ring

lemma Iper_diag_nonneg {q : ℕ} {vD h : ℝ} (hvD : 0 ≤ vD) {f : (Fin d → ℝ) → ℝ} {g : Fin q → (Fin d → ℝ) → ℝ}
    (a : Fin q) (hpd : ∀ ω ∈ P.cell h, (P.G h f ω).PosDef) : 0 ≤ P.Iper vD h f g a a := by
  rw [PerPattern.Iper]
  refine mul_nonneg (by positivity) (MeasureTheory.setIntegral_nonneg (P.cell_measurable h) fun ω hω => ?_)
  exact P.trace_G_sq_nonneg (hpd ω hω)

end PerPattern

end MLEJets.Periodic
