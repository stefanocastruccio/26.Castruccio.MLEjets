import MLEJets.GridTaper.FarBlockGrid
import GaussianLean.Lattice.BandLatticeSet

/-!
# The per-cube far blocks on the concrete frequency set `𝒦 = (aℤ^d) ∩ B_h ∩ H`

`farGrid_split_band`: for the concrete set `𝒦 = bandPts d a (π/(2h)) H` (`a = 2πR/L_χ`, `H` half-space-like), the band,
lattice and half-space hypotheses of `far_sparse_fold_range` hold (`bandPts_band`, `bandPts_diff`, `bandPts_sum`), so
`farBlockGrid_split` applies with `ε = C_d h + 2(1+C_d h)(C_s a^{-M} + C_s #𝒦 h^M)`, `ε' = 0`, uniformly over the
class `𝒢_h`: the two blocks `𝒦₊`, `𝒦₋`, the order conditions, labels, `hcard` and `log(d_g/d₀) = x_k`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.FarGrid
open MeasureTheory Matrix GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Taper
open scoped Real Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ)

theorem farGrid_split_band {c C sm sp A : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hsm : (d : ℝ) < sm) (hA : 0 ≤ A)
    {χ : E → ℝ} (hχt : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {M : ℝ} (hM : (d : ℝ) < M) :
    ∃ Cs, 0 ≤ Cs ∧ ∃ Cd, 0 ≤ Cd ∧ ∃ h0 > 0, ∀ h : ℝ, 0 < h → h ≤ h0 → h ≤ 1 → ∀ a : ℝ, 0 < a →
      ∀ (H : Set E) (u : E), HalfSpaceLike H u → ∀ ε : ℝ,
      ε = Cd * h + 2 * ((1 + Cd * h) * (Cs * a ^ (-M) + Cs * (bandPts d a (π / (2 * h)) H).card * h ^ M)) →
      ε < 1 →
      ∀ {n : ℕ} (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j) {m : Fin n → Fin d → ℤ} (_hm : Function.Injective m)
      (_hχ : ∀ q, q ∉ Set.range m → χ (h • zE q) = 0)
      (f₀ g : (Fin d → ℝ) → ℝ) (f₀' g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) (s₀ s : ℝ),
      sm ≤ s₀ → s₀ ≤ sp → sm ≤ s → s ≤ sp →
      (∀ η, c * (1 + ‖η‖) ^ (-s₀) ≤ f₀ η) → (∀ η, f₀ η ≤ C * (1 + ‖η‖) ^ (-s₀)) → Measurable f₀ →
      (∀ η, f₀ (-η) = f₀ η) → (∀ y, y ≠ 0 → HasFDerivAt f₀ (f₀' y) y) →
      (∀ y, y ≠ 0 → ‖f₀' y‖ ≤ A * wEnv 1 y * f₀ y) →
      (∀ η, c * (1 + ‖η‖) ^ (-s) ≤ g η) → (∀ η, g η ≤ C * (1 + ‖η‖) ^ (-s)) → Measurable g →
      (∀ η, g (-η) = g η) → (∀ y, y ≠ 0 → HasFDerivAt g (g' y) y) →
      (∀ y, y ≠ 0 → ‖g' y‖ ≤ A * wEnv 1 y * g y) →
      ∃ bp bm : GaussianLean.FarBlock (gridSig B h m f₀) (gridSig B h m g) 0 ε 0,
        (∀ i, bp.d₀ i ≤ Real.exp 1 * bp.dg i) ∧ (∀ j, bm.dg j ≤ Real.exp (-1) * bm.d₀ j) ∧
        ∃ (kp : Fin bp.m → E) (km : Fin bm.m → E), (∀ i, kp i ∈ bandPts d a (π / (2 * h)) H) ∧
          (∀ j, km j ∈ bandPts d a (π / (2 * h)) H) ∧
          (∀ k ∈ bandPts d a (π / (2 * h)) H,
            (Finset.univ.filter fun i => kp i = k).card + (Finset.univ.filter fun j => km j = k).card = 2) ∧
          ∀ i, Real.log (bp.dg i / bp.d₀ i) = Real.log (foldE h g (kp i) / foldE h f₀ (kp i)) := by
  obtain ⟨Cs, hCs, Cd, hCd, h0, hh0, HF⟩ := far_sparse_fold_range hc hcC hsm hA hχt hne hM
  refine ⟨Cs, hCs, Cd, hCd, h0, hh0, fun h hh hh0' hh1 a ha H u hH ε hεdef hε1 n hBdot m hm hχ f₀ g f₀' g' s₀ s
    hs₀1 hs₀2 hs1 hs2 hlo₀ hhi₀ hmeas₀ hev₀ hd₀ hd₀' hlo hhi hmeas hev hd hd' => ?_⟩
  set K := bandPts d a (π / (2 * h)) H
  have he : π / (2 * h) / 2 = π / (4 * h) := by field_simp; ring
  have hN : ∀ S ⊆ K, ‖realCov (farC (foldE h f₀) h χ S) (farP (foldE h f₀) h χ S) - 1‖ ≤ ε + 0 ∧
      ‖realCov (farC (foldE h g) h χ S) (farP (foldE h g) h χ S) - 1‖ ≤ ε := by
    intro S hSK
    have hband : ∀ k ∈ S, π / (4 * h) ≤ ‖k‖ ∧ ‖k‖ ≤ π / (2 * h) := fun k hk => by
      have := bandPts_band ha H k (hSK hk); rw [he] at this; exact this
    have hdiff : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → ∃ q : Fin d → ℤ, q ≠ 0 ∧ l = k + a • zE q :=
      fun k hk l hl => bandPts_diff ha H k (hSK hk) l (hSK hl)
    have hsum : ∀ k ∈ S, ∀ l ∈ S, ∃ q : Fin d → ℤ, q ≠ 0 ∧ -l = k + a • zE q :=
      fun k hk l hl => bandPts_sum ha hH k (hSK hk) l (hSK hl)
    have hmono : Cd * h + 2 * ((1 + Cd * h) * (Cs * a ^ (-M) + Cs * S.card * h ^ M)) ≤ ε := by
      rw [hεdef]
      have h1 : (0 : ℝ) ≤ 1 + Cd * h := by positivity
      have h2 : Cs * S.card * h ^ M ≤ Cs * K.card * h ^ M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by exact_mod_cast Finset.card_le_card hSK) hCs) (by positivity)
      have := mul_le_mul_of_nonneg_left (add_le_add_left h2 (Cs * a ^ (-M))) h1
      linarith
    have hN₀ := (HF s₀ hs₀1 hs₀2 f₀ f₀' hlo₀ hhi₀ hmeas₀ hev₀ hd₀ hd₀' h hh hh0' a ha S hband hdiff hsum).2
    have hNg := (HF s hs1 hs2 g g' hlo hhi hmeas hev hd hd' h hh hh0' a ha S hband hdiff hsum).2
    exact ⟨by rw [add_zero]; exact hN₀.trans hmono, hNg.trans hmono⟩
  have hκ := twoKappa_pos hχt hne
  obtain ⟨bp, bm, h1, h2, kp, km, h3, h4, h5, h6⟩ := farBlockGrid_split B hh hBdot hm hχ
    (foldDens_of_bounds hc hlo₀ hhi₀ (hsm.trans_le hs₀1) hmeas₀ hev₀ hh hh1)
    (foldDens_of_bounds hc hlo hhi (hsm.trans_le hs1) hmeas hev hh hh1) K hκ
    (fun k => foldSum_pos hc hlo₀ hhi₀ (hsm.trans_le hs₀1) hh _)
    (fun k => foldSum_pos hc hlo hhi (hsm.trans_le hs1) hh _) le_rfl (by rwa [add_zero]) hN
  exact ⟨bp, bm, h1, h2, kp, km, h3, h4, h5, h6⟩

end MLEJets.FarGrid
