import MLEJets.Bridge.P1CorVerifyPeriodicTrace

/-!
# `G_h ≻ 0` for a periodic pattern with offsets distinct modulo the lattice

Paper: `supp/part1.tex`, proof of `prop:gdpattern` (l.511): "`G_∞(w)` positive definite because the `x_r` are distinct
modulo `Λ`, so the characters `q ↦ e^{iw_q·x_r}` of `Λ^*` are linearly independent"; the same argument for `G_h(ω)`.

General (namespace `MLEJets.Periodic`):
* `chr t`: the character `k ↦ e^{-2πik·t}` of `ℤ^d` (as a monoid hom from `Multiplicative ℤ^d`);
* `chr_inj`: `chr t = chr t'` forces `t - t' ∈ ℤ^d`;
* `PerPattern.Distinct`: the offsets are distinct modulo `Λ = Bℤ^d`;
* `dual_dot`: `(B^{-⊤}k)·x = k·(B⁻¹x)`;
* `zq_eq`: `z_q = Σ_s y_se^{-ihω·x_s}χ_s(k)`, `χ_s = chr(B⁻¹x_s)` (`h ≠ 0`);
* `zq_all_zero`: `z_q = 0` for every `q ∈ Λ^*` forces `y = 0` (Dedekind's independence of characters,
  `linearIndependent_monoidHom`);
* **`G_posDef`**: `G_h(ω) ≻ 0` when `f(ω_q) > 0` on all aliases (summable) and the offsets are distinct modulo `Λ`.
* **`trace_G_sq_le'`**, **`Iper_abs_le'`**, **`Iper_diag_le'`**, `Iper_diag_nonneg'`: the trace and domination bounds of
  `P1CorVerifyPeriodicTrace` with the hypothesis `G_h ≻ 0` discharged.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Matrix Complex Real GaussianLean
open scoped ComplexOrder

variable {d p : ℕ}

/-- The character `k ↦ e^{-2πik·t}` of `ℤ^d`. -/
def chr (t : Fin d → ℝ) : Multiplicative (Fin d → ℤ) →* ℂ where
  toFun k := Complex.exp (-(2 * π * Complex.I) * ((intVec (Multiplicative.toAdd k) ⬝ᵥ t : ℝ) : ℂ))
  map_one' := by simp [intVec]
  map_mul' k l := by
    rw [← Complex.exp_add]; congr 1
    have : intVec (Multiplicative.toAdd (k * l)) = intVec (Multiplicative.toAdd k) + intVec (Multiplicative.toAdd l) := by
      funext i; simp [intVec]
    rw [this, add_dotProduct]; push_cast; ring

lemma chr_apply (t : Fin d → ℝ) (k : Fin d → ℤ) :
    chr t (Multiplicative.ofAdd k) = Complex.exp (-(2 * π * Complex.I) * ((intVec k ⬝ᵥ t : ℝ) : ℂ)) := rfl

/-- Equal characters differ by an integer vector. -/
lemma chr_inj {t t' : Fin d → ℝ} (h : chr t = chr t') : ∃ m : Fin d → ℤ, t - t' = intVec m := by
  have key : ∀ j, ∃ n : ℤ, t j - t' j = n := by
    intro j
    have e := DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single j 1))
    rw [chr_apply, chr_apply] at e
    have hd : ∀ u : Fin d → ℝ, intVec (Pi.single j (1 : ℤ)) ⬝ᵥ u = u j := by
      intro u
      have : intVec (Pi.single j (1 : ℤ)) = Pi.single j (1 : ℝ) := by
        funext i; by_cases hij : i = j
        · subst hij; simp [intVec]
        · simp [intVec, hij]
      rw [this, single_dotProduct, one_mul]
    rw [hd, hd] at e
    have e2 : Complex.exp (-(2 * π * Complex.I) * ((t j - t' j : ℝ) : ℂ)) = 1 := by
      have : -(2 * π * Complex.I) * ((t j - t' j : ℝ) : ℂ) =
          -(2 * π * Complex.I) * (t j : ℂ) - -(2 * π * Complex.I) * (t' j : ℂ) := by push_cast; ring
      rw [this, Complex.exp_sub, e, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e2
    refine ⟨-n, ?_⟩
    have hpi : (2 * π * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
    have : ((t j - t' j : ℝ) : ℂ) = ((-n : ℤ) : ℂ) := by
      apply mul_left_cancel₀ hpi
      push_cast at hn ⊢
      linear_combination -hn
    exact_mod_cast this
  choose m hm using key
  exact ⟨m, funext fun j => by simp [intVec, hm j]⟩

namespace PerPattern

variable (P : PerPattern d p)

/-- The offsets are **distinct modulo the lattice** `Λ = Bℤ^d`. -/
def Distinct : Prop := ∀ r s, r ≠ s → ∀ k : Fin d → ℤ, P.x r - P.x s ≠ P.B *ᵥ intVec k

/-- `(B^{-⊤}k)·x = k·(B⁻¹x)`. -/
lemma dual_dot (k : Fin d → ℤ) (x : Fin d → ℝ) : P.dual k ⬝ᵥ x = intVec k ⬝ᵥ (P.B⁻¹ *ᵥ x) := by
  rw [dual, ← transpose_nonsing_inv, mulVec_transpose, dotProduct_mulVec]

/-- The offsets' characters are distinct. -/
lemma chr_offsets_inj (hD : P.Distinct) : Function.Injective fun s => chr (P.B⁻¹ *ᵥ P.x s) := by
  intro r s hrs
  by_contra hne
  obtain ⟨m, hm⟩ := chr_inj hrs
  refine hD r s hne m ?_
  have hB : P.B * P.B⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 P.B_det)
  rw [← hm, mulVec_sub, mulVec_mulVec, mulVec_mulVec, hB, one_mulVec, one_mulVec]

/-- `z_q = Σ_s y_se^{-ihω·x_s}χ_s(k)`. -/
lemma zq_eq {h : ℝ} (hh : h ≠ 0) (ω : Fin d → ℝ) (k : Fin d → ℤ) (y : Fin p → ℂ) :
    P.zq h ω k y = ∑ s, (y s * Complex.exp (-(Complex.I * ((h * (ω ⬝ᵥ P.x s) : ℝ) : ℂ)))) *
      chr (P.B⁻¹ *ᵥ P.x s) (Multiplicative.ofAdd k) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [wv, conj_exp_I, chr_apply, mul_assoc, ← Complex.exp_add]
  congr 2
  rw [als, add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dual_dot]
  simp only [smul_eq_mul]
  push_cast
  field_simp
  ring

/-- If `z_q = 0` for every alias, then `y = 0` (independence of characters). -/
lemma zq_all_zero (hD : P.Distinct) {h : ℝ} (hh : h ≠ 0) (ω : Fin d → ℝ) (y : Fin p → ℂ)
    (hz : ∀ k, P.zq h ω k y = 0) : y = 0 := by
  have hli : LinearIndependent ℂ (fun s => ((chr (P.B⁻¹ *ᵥ P.x s) : Multiplicative (Fin d → ℤ) →* ℂ) :
      Multiplicative (Fin d → ℤ) → ℂ)) :=
    (linearIndependent_monoidHom (Multiplicative (Fin d → ℤ)) ℂ).comp _ (P.chr_offsets_inj hD)
  have hc := Fintype.linearIndependent_iff.1 hli
    (fun s => y s * Complex.exp (-(Complex.I * ((h * (ω ⬝ᵥ P.x s) : ℝ) : ℂ)))) (by
      funext k
      have := hz (Multiplicative.toAdd k)
      rw [P.zq_eq hh] at this
      simpa [Finset.sum_apply] using this)
  funext s
  have := hc s
  simpa [Complex.exp_ne_zero] using this

/-- **`G_h(ω) ≻ 0`** for `f(ω_q) > 0` (summable) on every alias and offsets distinct modulo `Λ`. -/
theorem G_posDef (hD : P.Distinct) {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ}
    (hs : Summable fun k => f (P.als h ω k)) (hpos : ∀ k, 0 < f (P.als h ω k)) : (P.G h f ω).PosDef := by
  rw [posDef_iff_dotProduct_mulVec_of_complex]
  intro y hy
  rw [P.quad_G hs y]
  have hk : ∃ k, P.zq h ω k y ≠ 0 := by
    by_contra hne; push Not at hne
    exact hy (P.zq_all_zero hD hh ω y hne)
  obtain ⟨k, hk⟩ := hk
  have : 0 < ∑' k, f (P.als h ω k) * Complex.normSq (P.zq h ω k y) :=
    (P.summable_quad hs y).tsum_pos (fun k => mul_nonneg (hpos k).le (Complex.normSq_nonneg _)) k
      (mul_pos (hpos k) (Complex.normSq_pos.2 hk))
  exact_mod_cast this

/-- `trace_G_sq_le` for a positive spectral density and offsets distinct modulo `Λ`. -/
theorem trace_G_sq_le' (hD : P.Distinct) {h S : ℝ} (hh : h ≠ 0) {f g : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ}
    (hfpos : ∀ ω, 0 < f ω) (hf : Summable fun k => f (P.als h ω k)) (hg : Summable fun k => g (P.als h ω k))
    (hgf : ∀ k, |g (P.als h ω k)| ≤ S * f (P.als h ω k)) :
    ((P.G h f ω)⁻¹ * P.G h g ω * (P.G h f ω)⁻¹ * P.G h g ω).trace.re ≤ p * S ^ 2 :=
  P.trace_G_sq_le hf hg hgf (P.G_posDef hD hh hf fun _ => hfpos _)

/-- `Iper_abs_le` for a positive spectral density and offsets distinct modulo `Λ`. -/
theorem Iper_abs_le' (hD : P.Distinct) {q : ℕ} {vD h : ℝ} (hh : h ≠ 0) (hvD : 0 ≤ vD)
    {f : (Fin d → ℝ) → ℝ} {g : Fin q → (Fin d → ℝ) → ℝ} {a b : Fin q} {Sa Sb : (Fin d → ℝ) → ℝ}
    (hfpos : ∀ ω, 0 < f ω) (hf : ∀ ω ∈ P.cell h, Summable fun k => f (P.als h ω k))
    (hg : ∀ c, ∀ ω ∈ P.cell h, Summable fun k => g c (P.als h ω k))
    (hga : ∀ ω ∈ P.cell h, ∀ k, |g a (P.als h ω k)| ≤ Sa ω * f (P.als h ω k))
    (hgb : ∀ ω ∈ P.cell h, ∀ k, |g b (P.als h ω k)| ≤ Sb ω * f (P.als h ω k))
    (hint : MeasureTheory.IntegrableOn (fun ω => Sa ω ^ 2 + Sb ω ^ 2) (P.cell h)) :
    |P.Iper vD h f g a b| ≤ vD / (2 * (2 * Real.pi) ^ d) *
      ∫ ω in P.cell h, p * (Sa ω ^ 2 + Sb ω ^ 2) / 2 :=
  P.Iper_abs_le hvD hf hg hga hgb (fun ω hω => P.G_posDef hD hh (hf ω hω) fun _ => hfpos _) hint

/-- `Iper_diag_le` for a positive spectral density and offsets distinct modulo `Λ`. -/
theorem Iper_diag_le' (hD : P.Distinct) {q : ℕ} {vD h : ℝ} (hh : h ≠ 0) (hvD : 0 ≤ vD)
    {f : (Fin d → ℝ) → ℝ} {g : Fin q → (Fin d → ℝ) → ℝ} {a : Fin q} {S : (Fin d → ℝ) → ℝ}
    (hfpos : ∀ ω, 0 < f ω) (hf : ∀ ω ∈ P.cell h, Summable fun k => f (P.als h ω k))
    (hg : ∀ c, ∀ ω ∈ P.cell h, Summable fun k => g c (P.als h ω k))
    (hga : ∀ ω ∈ P.cell h, ∀ k, |g a (P.als h ω k)| ≤ S ω * f (P.als h ω k))
    (hint : MeasureTheory.IntegrableOn (fun ω => S ω ^ 2) (P.cell h)) :
    P.Iper vD h f g a a ≤ vD * p / (2 * (2 * Real.pi) ^ d) * ∫ ω in P.cell h, S ω ^ 2 :=
  P.Iper_diag_le hvD hf hg hga (fun ω hω => P.G_posDef hD hh (hf ω hω) fun _ => hfpos _) hint

lemma Iper_diag_nonneg' (hD : P.Distinct) {q : ℕ} {vD h : ℝ} (hh : h ≠ 0) (hvD : 0 ≤ vD)
    {f : (Fin d → ℝ) → ℝ} {g : Fin q → (Fin d → ℝ) → ℝ} (a : Fin q) (hfpos : ∀ ω, 0 < f ω)
    (hf : ∀ ω ∈ P.cell h, Summable fun k => f (P.als h ω k)) : 0 ≤ P.Iper vD h f g a a :=
  P.Iper_diag_nonneg hvD a fun ω hω => P.G_posDef hD hh (hf ω hω) fun _ => hfpos _

end PerPattern

end MLEJets.Periodic
