import MLEJets.Bridge.FarBC_56c
import MLEJets.FarContrastAffinity

/-!
# `cor:far` for the data and for all contrasts

The proofs of `FarCore_56c`, `FarBC_56c` with `lem:far-contrast` in place of `prop:far`; used in `thm:far-U`(c).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Real MeasureTheory Matrix GaussianLean GaussianLean.Taper Metric Filter Topology MLEJets.FarBlocks
open scoped Matrix.Norms.L2Operator ENNReal

namespace MLEJets.Far56c

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The far bound for the data and for all contrasts.** `pC Sig p₀ A t` is the supremum, over the matrices `C` of full row rank
`n' ≤ n`, of the probability under `𝒩(0, CΣ_{p₀}Cᵀ)` that `sup_{p ∈ A}` of the log-likelihood ratio of `CY` is at least
`-(t - 10(n-n'))`. `C = 1` is the likelihood of the data; `C = Aᵀ`, `n' = n - r₀`, the restricted likelihood (`lem:far-contrast`). -/
def pC {n q : ℕ} (Sig : (Fin q → ℝ) → Matrix (Fin n) (Fin n) ℝ) (p₀ : Fin q → ℝ) (A : Set (Fin q → ℝ)) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (n' : ℕ) (C : Matrix (Fin n') (Fin n) ℝ) (_ : Function.Injective C.vecMul),
    volume.withDensity (fun z => ENNReal.ofReal (gaussDens (C * Sig p₀ * Cᵀ) z))
      {z | ENNReal.ofReal (exp (-(t - 10 * ((n - n' : ℕ) : ℝ)))) * ENNReal.ofReal (gaussDens (C * Sig p₀ * Cᵀ) z) ≤
        ⨆ p ∈ A, ENNReal.ofReal (gaussDens (C * Sig p * Cᵀ) z)}

/-- **`prop:far` at one `n`** for a finite family of brackets `(Σ⁻_Q, Σ[f⁺_Q] + s_Q I)` indexed by `Q ∈ s`, the statistic `W` on
`𝒦` with nominal values `D₀`, `D_Q`, and (FR2) for the whole statistic only. -/
theorem far_main_one_57c {n q : ℕ} {κ' : Type*} [DecidableEq κ'] {Sig : (Fin q → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {p₀ : Fin q → ℝ} {P A : Set (Fin q → ℝ)} (hA : A ⊆ P) (hp₀ : p₀ ∈ P) (hpd : ∀ p ∈ P, (Sig p).PosDef)
    (s : Finset (Fin q → ℝ)) (cub : (Fin q → ℝ) → Set (Fin q → ℝ)) (hcov : A ⊆ ⋃ Q ∈ s, cub Q)
    {Sm Ssig : (Fin q → ℝ) → Matrix (Fin n) (Fin n) ℝ} {sQ : (Fin q → ℝ) → ℝ} {S₀sig : Matrix (Fin n) (Fin n) ℝ} {s₀ : ℝ}
    (hS₀ : Sig p₀ = S₀sig + s₀ • 1) (hs₀ : 0 ≤ s₀) (hsQ : ∀ Q ∈ s, 0 ≤ sQ Q) (hsym : ∀ Q ∈ s, (Ssig Q).IsHermitian)
    (hSm : ∀ Q ∈ s, (Sm Q).PosDef) {δ δ' ε ε' c₀ L : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hεε : ε + ε' ≤ 1 / 20)
    (hb1 : ∀ Q ∈ s, ∀ p ∈ cub Q, p ∈ P → (Sig p - Sm Q).PosSemidef)
    (hb2 : ∀ Q ∈ s, ∀ p ∈ cub Q, p ∈ P → (Ssig Q + sQ Q • 1 - Sig p).PosSemidef)
    (hbδ : ∀ Q ∈ s, (exp δ • Sm Q - (Ssig Q + sQ Q • 1)).PosSemidef)
    (hsub : ∀ Q ∈ s, (Ssig Q + sQ Q • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef)
    (K : Finset κ') (W : Matrix (K ⊕ K) (Fin n) ℝ) {D₀ : κ' → ℝ} {DQ : (Fin q → ℝ) → κ' → ℝ} (hD₀ : ∀ k, 0 < D₀ k)
    (hDQ : ∀ Q ∈ s, ∀ k, 0 < DQ Q k)
    (hN₀ : ‖nrmW (nomOn D₀ K) W S₀sig - 1‖ ≤ ε) (hNQ : ∀ Q ∈ s, ‖nrmW (nomOn (DQ Q) K) W (Ssig Q) - 1‖ ≤ ε)
    (hNn₀ : s₀ * ‖nrmW (nomOn D₀ K) W 1‖ ≤ ε') (hNn : ∀ Q ∈ s, sQ Q * ‖nrmW (nomOn D₀ K) W 1‖ ≤ ε')
    (xc : (Fin q → ℝ) → κ' → ℝ) (hδ' : ∀ Q ∈ s, ∀ k ∈ K, |Real.log (DQ Q k / D₀ k) - xc Q k| ≤ δ')
    (hsep : ∀ Q ∈ s, c₀ * (2 * K.card) / L ^ 2 ≤ ∑ k ∈ K, min (xc Q k ^ 2) 1) (t : ℝ) :
    pC Sig p₀ A t ≤ ENNReal.ofReal (s.card * exp (t / 2 + n * δ / 4 + cA * (2 * K.card) * δ' +
      CA * (2 * K.card) * (ε + ε') ^ 2 - cA * c₀ * (2 * K.card) / L ^ 2)) := by
  classical
  rcases s.eq_empty_or_nonempty with hse | hsne
  · have hA0 : A = ∅ := by rw [hse] at hcov; simpa using hcov
    refine le_trans (le_of_eq ?_) bot_le
    unfold pC
    refine le_antisymm (iSup_le fun n' => iSup₂_le fun C hC => le_trans (measure_mono (t := ∅) fun z hz => ?_) (by simp)) bot_le
    have h1 := gaussDens_pos (GaussianLean.Density.posDef_mul_mul_transpose (hpd p₀ hp₀) hC) z
    have h2 : 0 < ENNReal.ofReal (exp (-(t - 10 * ((n - n' : ℕ) : ℝ)))) *
        ENNReal.ofReal (gaussDens (C * Sig p₀ * Cᵀ) z) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.2 (exp_pos _)).ne' (ENNReal.ofReal_pos.2 h1).ne'
    have h3 : ENNReal.ofReal (exp (-(t - 10 * ((n - n' : ℕ) : ℝ)))) * ENNReal.ofReal (gaussDens (C * Sig p₀ * Cᵀ) z) ≤
      ⨆ p ∈ A, ENNReal.ofReal (gaussDens (C * Sig p * Cᵀ) z) := hz
    rw [hA0] at h3
    simp only [Set.mem_empty_iff_false, iSup_false, iSup_bot] at h3
    exact absurd h3 (not_le.2 h2)
  refine iSup_le fun n' => iSup₂_le fun C hC => ?_
  -- complex form of the rows
  set w : κ' → Fin n → ℂ := fun k j =>
    if h : k ∈ K then ⟨W (Sum.inl ⟨k, h⟩) j, W (Sum.inr ⟨k, h⟩) j⟩ else 0
  have hwS : ∀ S (hS : S ⊆ K), rowsOn w S = W.submatrix (inclK hS) id := by
    intro S hS
    ext i j
    rcases i with k | k
    · show (w k j).re = W (Sum.inl ⟨k, hS k.2⟩) j
      simp only [w, dite_eq_left (hS k.2)]
    · show (w k j).im = W (Sum.inr ⟨k, hS k.2⟩) j
      simp only [w, dite_eq_left (hS k.2)]
  have hred : ∀ S (hS : S ⊆ K) (D : κ' → ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
      nrmDiag (nomOn D S) * (rowsOn w S * M * (rowsOn w S)ᵀ) * nrmDiag (nomOn D S) =
        (nrmW (nomOn D K) W M).submatrix (inclK hS) (inclK hS) := by
    intro S hS D M
    rw [hwS S hS, ← nrmW_submatrix, nomOn_incl]; rfl
  have hred1 : ∀ S (hS : S ⊆ K) (D : κ' → ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
      ‖nrmDiag (nomOn D S) * (rowsOn w S * M * (rowsOn w S)ᵀ) * nrmDiag (nomOn D S) - 1‖ ≤ ‖nrmW (nomOn D K) W M - 1‖ := by
    intro S hS D M
    rw [hred S hS]
    exact norm_submatrix_sub_one_le _ (inclK_injective hS)
  -- the truth with noise
  have hN₀' : ‖nrmW (nomOn D₀ K) W (Sig p₀) - 1‖ ≤ ε + ε' := by
    rw [hS₀, nrmW_add_smul, add_sub_right_comm]
    refine (norm_add_le _ _).trans (add_le_add hN₀ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs₀]; exact hNn₀
  have hsp : ∀ Q : s, ((sQ Q : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := fun Q => PosSemidef.one.smul (hsQ Q Q.2)
  have hS := fun Q : s => farBlockRows_split w (hpd p₀ hp₀).isHermitian (hsym Q Q.2) (hsp Q) K hD₀ (hDQ Q Q.2)
    (ε := ε) (ε' := ε') (by linarith) fun S hSK =>
      ⟨(hred1 S hSK D₀ _).trans hN₀', (hred1 S hSK _ _).trans (hNQ Q Q.2), by
        rw [hred S hSK]
        refine (norm_submatrix_le _ (inclK_injective hSK)).trans ?_
        have : nrmW (nomOn D₀ K) W (sQ Q • 1) = sQ Q • nrmW (nomOn D₀ K) W 1 := by
          unfold nrmW; simp only [Matrix.mul_smul, Matrix.smul_mul]
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hsQ Q Q.2)]; exact hNn Q Q.2⟩
  choose bp bm hplus hminus kp km hkp hkm hcard hx using hS
  haveI : Nonempty s := hsne.to_subtype
  have h := lem_far_contrast (Θ := P) (ι := s) (κ := κ') Finset.univ Finset.univ_nonempty {θ : P | (θ : Fin q → ℝ) ∈ A}
    (fun Q => {θ : P | (θ : Fin q → ℝ) ∈ cub Q}) (fun θ hθ => by
      obtain ⟨Q, hQ⟩ := Set.mem_iUnion.1 (hcov hθ)
      obtain ⟨hQs, hQ⟩ := Set.mem_iUnion.1 hQ
      exact ⟨⟨Q, hQs⟩, Finset.mem_univ _, hQ⟩)
    (Sig p₀) (fun θ => Sig θ) (fun Q => Sm Q) (fun Q => Ssig Q) (fun Q => sQ Q • 1) (hpd p₀ hp₀) (fun θ => hpd θ θ.2)
    (fun Q => hSm Q Q.2) (fun Q => hsub Q Q.2) δ δ' ε ε' c₀ L (t - 10 * ((n - n' : ℕ) : ℝ)) hε hε' hεε
    (fun Q _ θ hθ => hb1 Q Q.2 θ hθ θ.2) (fun Q _ θ hθ => hb2 Q Q.2 θ hθ θ.2) (fun Q _ => hbδ Q Q.2) K
    (fun Q k => Real.log (DQ Q k / D₀ k)) (fun Q k => xc Q k) (fun Q _ k hk => hδ' Q Q.2 k hk) (fun Q _ => hsep Q Q.2)
    bp bm (fun Q _ => hplus Q) (fun Q _ => hminus Q) kp km (fun Q _ => hkp Q) (fun Q _ => hkm Q) (fun Q _ => hcard Q)
    (fun Q _ => hx Q) C hC
  have hset : {z | ENNReal.ofReal (exp (-(t - 10 * ((n - n' : ℕ) : ℝ)))) * ENNReal.ofReal (gaussDens (C * Sig p₀ * Cᵀ) z) ≤
      ⨆ p ∈ A, ENNReal.ofReal (gaussDens (C * Sig p * Cᵀ) z)} ⊆
      {z | ENNReal.ofReal (exp (-(t - 10 * ((n - n' : ℕ) : ℝ)))) * ENNReal.ofReal (gaussDens (C * Sig p₀ * Cᵀ) z) ≤
        ⨆ θ ∈ {θ : P | (θ : Fin q → ℝ) ∈ A}, ENNReal.ofReal (gaussDens (C * Sig θ * Cᵀ) z)} := by
    intro z hz
    rw [Set.mem_ofPred_eq] at hz ⊢
    exact hz.trans (iSup₂_le fun p hp => le_iSup₂_of_le (f := fun (θ : P) (_ : θ ∈ {θ : P | (θ : Fin q → ℝ) ∈ A}) =>
      ENNReal.ofReal (gaussDens (C * Sig θ * Cᵀ) z)) (⟨p, hA hp⟩ : P) hp le_rfl)
  refine (measure_mono hset).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  have hn : (n' : ℝ) ≤ n := by
    have := LinearMap.finrank_le_finrank_of_injective (f := C.vecMulLinear) hC
    simp only [Module.finrank_fin_fun] at this
    exact_mod_cast this
  have hnδ : (n' : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right hn hδ
  simp only [Finset.card_univ, Fintype.card_coe, cA, CA]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (Nat.cast_nonneg _)
  linarith

set_option maxHeartbeats 1600000 in
/-- **The common argument of `cor:far`(b),(c) at one `n`**, all "large `n`" conditions explicit. -/
theorem far_bc_one_57c (hd : 1 ≤ d) {q : ℕ} {iβ : Fin q} {noise : Option (Fin q)} {P P' : Set (Fin q → ℝ)}
    {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ} (S : FarSetting iβ noise P' f βlo βhi c C)
    (hc : 0 < c) (hC : 0 < C) (hPP : P ⊆ P') {p₀ : Fin q → ℝ} (hp₀ : p₀ ∈ P)
    {ℓ : ℝ} (hℓ : d ≤ ℓ) {κ₁ : ℝ} (hκ₁ : 0 < κ₁) {C₀ : ℝ} (hC₀ : 2 ≤ C₀)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ y, χ y ≠ 0)
    {Lχ : ℝ} (hLχ : 0 < Lχ) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hnv : ∀ a, noise = some a → ∀ p ∈ P, 0 ≤ p a) {Smax : ℝ} (hSm0 : 0 ≤ Smax)
    (hSm : ∀ a, noise = some a → ∀ p ∈ P, p a + 1 ≤ Smax) {CB CE' : ℝ} (hCB : 0 ≤ CB) (hCE' : 0 ≤ CE')
    {cb K₀ : ℝ} (hcb : 0 < cb)
    (hband : ∀ K, K₀ ≤ K → ∀ p ∈ P, 1 / Real.log K ≤ |p iβ - p₀ iβ| → ∀ a : ℝ, cb * min ((p iβ - p₀ iβ) ^ 2) 1 ≤
      (∫ ω in closedAnnulus (K / 2) K, min ((Real.log (f p ω / f p₀ ω) - a) ^ 2) 1) / K ^ d)
    {Cs cm c' C' : ℝ} (hCs : 0 < Cs) (hcm : 0 < cm) (hc' : 0 < c') (hC' : 0 ≤ C')
    (Hsep : ∀ (v : EuclideanSpace ℝ (Fin d)), ‖v‖ = 1 → ∀ K s : ℝ, 1 ≤ K → 0 < s → s ≤ K / Cs →
      cm * K ^ d / s ^ d ≤ 2 * ((bandIdx d s K (openHalf v)).card : ℝ) ∧
      ∀ (b₁ b₀ c : ℝ) (g f₀ : EuclideanSpace ℝ (Fin d) → ℝ), 0 < c → ClassGb b₁ c (C * exp 1 + (C + 1)) g →
        ClassGb b₀ c (C * exp 1 + (C + 1)) f₀ →
        c' * (2 * ((bandIdx d s K (openHalf v)).card : ℝ)) *
            ((∫ ω in closedAnnulus (K / 2) K, min (Real.log (g ω / f₀ ω) ^ 2) 1) / K ^ d - C' * (s / K)) ≤
          ∑ m ∈ bandIdx d s K (openHalf v), min (Real.log (g (lcPt d s m) / f₀ (lcPt d s m)) ^ 2) 1)
    {ρc Rb : ℝ} (hRb : 0 ≤ Rb)
    (Hcov : ∀ Pfar ⊆ P, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρc → ∃ s : Finset (Fin q → ℝ), (∀ pQ ∈ s, pQ ∈ Pfar ∧ cube pQ ρ ⊆ P') ∧
      (Pfar ⊆ ⋃ pQ ∈ s, cube pQ ρ) ∧ (s.card : ℝ) ≤ (4 * Rb / ρ + 2) ^ q)
    {ρi : ℝ}
    (Hi : ∀ (pQ : Fin q → ℝ) (ρ : ℝ), 0 < ρ → ρ ≤ ρi → cube pQ ρ ⊆ P' →
      ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)), ∀ p ∈ cube pQ ρ,
        (SigP noise f t p - SigBr noise f t pQ (-(C4 q C * ρ)) (-ρ)).PosSemidef ∧
        (SigBr noise f t pQ (C4 q C * ρ) ρ - SigP noise f t p).PosSemidef)
    {n : ℕ} (hn3 : 3 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d)) (hpdn : ∀ p ∈ P, (SigP noise f x p).PosDef)
    {L : ℝ} (hlogn : Real.log n = ℓ * L)
    (e1 : max 1 (2 * (CB * ℓ / 4 / (cm / (4 * π / Lχ) ^ d) + cA * (3 * C4 q C * ℓ) + CA * (2 * CE') ^ 2) /
      (cA * (c' * cb / 2))) ≤ L)
    (e2 : L ^ κ₁ * exp (-L) ≤ 1 / (max 1 K₀)) (e3 : L ^ (κ₁ + 2) * exp (-L) ≤ 1 / (4 * π / Lχ * Cs))
    (e4 : L ^ (κ₁ + 4) * exp (-L) ≤ cb / (2 * (C' * (4 * π / Lχ) + 1))) (e5 : L ^ (2 * κ₁) * exp (-L) ≤ 1)
    (e6 : L ^ (-((κ₁ + 2) * d + 4)) ≤ min (min ρc ρi) (min (rho0 d q βlo C) 1))
    (e7 : L ^ (-(3 / 2) : ℝ) ≤ 1 / (40 * (CE' + 1)))
    (h1 : ∀ pQ ∈ P, cube pQ (exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4))) ⊆ P' →
        (exp (CB * (exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4))) * Real.log n) •
            SigBr noise f x pQ (-(C4 q C * (exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4)))))
              (-(exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4)))) -
          SigBr noise f x pQ (C4 q C * (exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4))))
            (exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4)))).PosSemidef ∧
        (SigBr noise f x pQ (-(C4 q C * (exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4)))))
          (-(exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4))))).PosDef)
    (W : Matrix (KR Lχ ⌈L ^ 2⌉₊ ((L ^ κ₁)⁻¹ * exp L) v ⊕ KR Lχ ⌈L ^ 2⌉₊ ((L ^ κ₁)⁻¹ * exp L) v) (Fin n) ℝ)
    (hW1 : ∀ g, ClassG d βlo βhi (c * exp (-1)) (C * exp 1 + (C + 1)) g →
      ‖nrmW (nomOn (fun k => kap χ * g (lcPt d (2 * π * (⌈L ^ 2⌉₊ : ℕ) / Lχ) k)) (KR Lχ ⌈L ^ 2⌉₊ ((L ^ κ₁)⁻¹ * exp L) v)) W
        (specCov volume x g) - 1‖ ≤ CE' * L ^ (-(3 / 2) : ℝ))
    (hW2 : ∀ s2, 0 ≤ s2 → s2 ≤ Smax → (noise = none → s2 = 0) →
      s2 * ‖nrmW (nomOn (fun k => kap χ * f p₀ (lcPt d (2 * π * (⌈L ^ 2⌉₊ : ℕ) / Lχ) k))
        (KR Lχ ⌈L ^ 2⌉₊ ((L ^ κ₁)⁻¹ * exp L) v)) W 1‖ ≤ CE' * L ^ (-(3 / 2) : ℝ)) (t : ℝ) :
    pC (SigP noise f x) p₀ {p | p ∈ P ∧ C₀ / L ≤ |p iβ - p₀ iβ|} t ≤
      ENNReal.ofReal (((4 * Rb + 2) / (exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4)))) ^ q *
        exp (t / 2 - cA * (c' * cb / 2) * (cm / (4 * π / Lχ) ^ d) / 2 * (exp (d * L) * L ^ (-((κ₁ + 2) * d + 2))))) := by
  haveI : NeZero d := ⟨by omega⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hℓ0 : 0 < ℓ := by linarith
  have hβ := S.βlo_gt
  have hc1 : 0 < c * exp (-1) := by positivity
  have h4 := C4_pos iβ hC
  have hL1 : 1 ≤ L := (le_max_left _ _).trans e1
  have hL0 : 0 < L := by linarith
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hτ : 0 ≤ (κ₁ + 2) * (d : ℝ) := by positivity
  obtain ⟨Kb, hKbd⟩ : ∃ Kb, Kb = (L ^ κ₁)⁻¹ * exp L := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, R = ⌈L ^ 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨sR, hsRd⟩ : ∃ sR, sR = 2 * π * (⌈L ^ 2⌉₊ : ℕ) / Lχ := ⟨_, rfl⟩
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4)) := ⟨_, rfl⟩
  obtain ⟨εn, hεd⟩ : ∃ εn, εn = CE' * L ^ (-(3 / 2) : ℝ) := ⟨_, rfl⟩
  obtain ⟨⟨hKb1, hKbK, hKn, hlogK⟩, ⟨hsR0, hsRu, hsK1, hsK2⟩, hρ0, hρle, r1, r2, r3, r4⟩ :=
    bc_numbers hd hℓ hκ₁ hcb hCs hC' hLχ hn3 hlogn hL1 e2 e3 e4 e5 e6 hKbd hsRd hρd
  have hεn : 0 ≤ εn := by rw [hεd]; positivity
  have hεs : εn + εn ≤ 1 / 20 := by
    have h1 : CE' * L ^ (-(3 / 2) : ℝ) ≤ CE' * (1 / (40 * (CE' + 1))) := mul_le_mul_of_nonneg_left e7 hCE'
    have h2 : CE' * (1 / (40 * (CE' + 1))) ≤ 1 / 40 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [hεd]; linarith
  rw [← hρd] at h1 ⊢
  clear e2 e3 e4 e5 e6 e7
  obtain ⟨a0, a1, a2⟩ := rho0_spec iβ hC hβ hρ0 r3
  obtain ⟨s, hs1, hs2, hs3⟩ := Hcov {p | p ∈ P ∧ C₀ / L ≤ |p iβ - p₀ iβ|} (fun p hp => hp.1) ρ hρ0 r1
  have hQP : ∀ Q ∈ s, Q ∈ P := fun Q hQ => (hs1 Q hQ).1.1
  have hQP' : ∀ Q ∈ s, Q ∈ P' := fun Q hQ => hPP (hQP Q hQ)
  have hI := fun Q (hQ : Q ∈ s) => Hi Q ρ hρ0 r2 (hs1 Q hQ).2
  have hF1 := fun Q (hQ : Q ∈ s) => h1 Q (hQP Q hQ) (hs1 Q hQ).2
  have hkap : 0 < kap χ := by rw [← tN2_eq_kap hχ]; have := tN2_pos hχ hne; positivity
  have habsa : |C4 q C * ρ| ≤ 1 := by rw [abs_of_pos a0]; exact a1
  have hag : C4 q C * ρ ≤ βlo - d / 2 := by linarith
  have hδ0 : 0 ≤ CB * ρ * Real.log n := by rw [hlogn]; positivity
  obtain ⟨hm1, hsep⟩ := Hsep v hv Kb sR hKb1 hsR0 hsK1
  revert W
  rw [← hKbd, ← hεd, ← hsRd]
  obtain ⟨KS, hKS⟩ : ∃ KS, KS = KR Lχ ⌈L ^ 2⌉₊ Kb v := ⟨_, rfl⟩
  have hKS' : bandIdx d sR Kb (openHalf v) = KS := by rw [hKS, hsRd]; rfl
  rw [← hKS]
  intro W hW1 hW2
  rw [hKS'] at hm1 hsep
  have hsum : ∀ Q ∈ s, c' * cb / 2 * (2 * (KS.card : ℝ)) / L ^ 2 ≤
      ∑ k ∈ KS, min (Real.log (f Q (lcPt d sR k) / f p₀ (lcPt d sR k)) ^ 2) 1 := fun Q hQ =>
    bc_sep (hQP Q hQ) hcb hc' (by positivity) hL1 hC₀ hKbK hlogK hsK2 (hs1 Q hQ).1.2 hband
      (hsep (Q iβ) (p₀ iβ) (c * exp (-1)) (f Q) (f p₀) hc1 (S.classGb hc hC (hQP' Q hQ)) (S.classGb hc hC (hPP hp₀)))
  have hsBr : ∀ Q ∈ s, 0 ≤ sBr noise Q ρ ∧ sBr noise Q ρ ≤ Smax ∧ (noise = none → sBr noise Q ρ = 0) := fun Q hQ =>
    sBr_range hnv hSm0 hSm (hQP Q hQ) hρ0.le r4
  have hnv0 : 0 ≤ nvar noise p₀ ∧ nvar noise p₀ ≤ Smax ∧ (noise = none → nvar noise p₀ = 0) := by
    rw [nvar_eq_sBr]; exact sBr_range hnv hSm0 hSm hp₀ le_rfl zero_le_one
  have hbrG : ∀ Q ∈ s, ClassG d βlo βhi (c * exp (-1)) (C * exp 1 + (C + 1)) (br f Q (C4 q C * ρ)) := fun Q hQ =>
    S.classG hc hC (hQP' Q hQ) habsa hag
  have hf0G : ClassG d βlo βhi (c * exp (-1)) (C * exp 1 + (C + 1)) (f p₀) := by
    have := S.classG hc hC (hPP hp₀) (a := 0) (by simp) (by linarith)
    rwa [br_zero] at this
  have hmain := far_main_one_57c (Sig := SigP noise f x) (p₀ := p₀) (P := P)
    (A := {p | p ∈ P ∧ C₀ / L ≤ |p iβ - p₀ iβ|}) (fun p hp => hp.1) hp₀ hpdn s (fun Q => cube Q ρ) hs2
    (Sm := fun Q => SigBr noise f x Q (-(C4 q C * ρ)) (-ρ)) (Ssig := fun Q => specCov volume x (br f Q (C4 q C * ρ)))
    (sQ := fun Q => sBr noise Q ρ) (S₀sig := specCov volume x (f p₀)) (s₀ := nvar noise p₀) rfl hnv0.1
    (fun Q hQ => (hsBr Q hQ).1) (fun Q hQ => by
      show (_)ᴴ = _
      rw [conjTranspose_eq_transpose_of_trivial, specCov_symm]) (fun Q hQ => (hF1 Q hQ).2)
    (δ := CB * ρ * Real.log n) (δ' := 3 * C4 q C * ρ * Real.log n) (ε := εn) (ε' := εn) (c₀ := c' * cb / 2) (L := L)
    hδ0 hεn hεn hεs (fun Q hQ p hp _ => (hI Q hQ n x p hp).1)
    (fun Q hQ p hp _ => (hI Q hQ n x p hp).2) (fun Q hQ => (hF1 Q hQ).1)
    (fun Q hQ => by
      have h5 := (hF1 Q hQ).2.add_posSemidef ((hI Q hQ n x Q (mem_closedBall_self (by positivity))).1.add
        (hI Q hQ n x Q (mem_closedBall_self (by positivity))).2)
      have e : SigBr noise f x Q (-(C4 q C * ρ)) (-ρ) + ((SigP noise f x Q -
          SigBr noise f x Q (-(C4 q C * ρ)) (-ρ)) + (SigBr noise f x Q (C4 q C * ρ) ρ - SigP noise f x Q)) =
          SigBr noise f x Q (C4 q C * ρ) ρ := by abel
      rw [e] at h5; exact h5)
    KS W (D₀ := fun k => kap χ * f p₀ (lcPt d sR k)) (DQ := fun Q k => kap χ * br f Q (C4 q C * ρ) (lcPt d sR k))
    (fun k => mul_pos hkap (S.pos hc (hPP hp₀) _)) (fun Q hQ k => mul_pos hkap (S.br_pos hc (hQP' Q hQ) _ _))
    (hW1 _ hf0G) (fun Q hQ => hW1 _ (hbrG Q hQ)) (hW2 _ hnv0.1 hnv0.2.1 hnv0.2.2)
    (fun Q hQ => hW2 _ (hsBr Q hQ).1 (hsBr Q hQ).2.1 (hsBr Q hQ).2.2)
    (fun Q k => Real.log (f Q (lcPt d sR k) / f p₀ (lcPt d sR k))) (fun Q hQ k hk => by
      have p1 := S.pos hc (hQP' Q hQ) (lcPt d sR k)
      have p2 := S.pos hc (hPP hp₀) (lcPt d sR k)
      have p3 := S.br_pos hc (hQP' Q hQ) (C4 q C * ρ) (lcPt d sR k)
      have h5 : ‖lcPt d sR k‖ ≤ Kb := by
        rw [← hKS'] at hk; exact ((mem_bandIdx hsR0 k).1 hk).1.2
      rw [mul_div_mul_left _ _ hkap.ne', Real.log_div p3.ne' p2.ne', Real.log_div p1.ne' p2.ne', sub_sub_sub_cancel_right]
      have e : Real.log (br f Q (C4 q C * ρ) (lcPt d sR k)) - Real.log (f Q (lcPt d sR k)) =
          C4 q C * ρ * (1 + Real.log (1 + ‖lcPt d sR k‖)) := by
        unfold br; rw [Real.log_mul p1.ne' (exp_pos _).ne', Real.log_exp]; ring
      rw [e, abs_of_nonneg (mul_nonneg a0.le (brW_nonneg' _))]
      exact far_brackets_iii_deltaPrime hn3' a0.le (norm_nonneg _) (h5.trans hKn)) hsum t
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨hbud, hκlow⟩ := bc_final hd (nn := (n : ℝ)) (m := 2 * (KS.card : ℝ)) (c₀ := c' * cb / 2) (C4' := C4 q C) hℓ0 hτ rfl
    hcm hLχ hCB h4.le hCE' (by positivity) hL1 rfl (by linarith) hKbd hsR0 hsRu hρd hρle hm1 ((le_max_right _ _).trans e1)
  rw [← hlogn, ← hεd] at hbud
  have hcard : (s.card : ℝ) ≤ ((4 * Rb + 2) / ρ) ^ q := by
    refine hs3.trans (pow_le_pow_left₀ (by positivity) ?_ q)
    rw [add_div]
    have : (2 : ℝ) ≤ 2 / ρ := by rw [le_div_iff₀ hρ0]; linarith
    linarith
  refine (exp_budget (Nat.cast_nonneg _) hbud hκlow).trans ?_
  exact mul_le_mul_of_nonneg_right hcard (exp_pos _).le

set_option maxHeartbeats 1600000 in
/-- **The common argument of `cor:far`(b),(c).** -/
theorem far_bc_57c (hd : 1 ≤ d) {q : ℕ} {iβ : Fin q} {noise : Option (Fin q)} {P P' : Set (Fin q → ℝ)}
    {f : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {βlo βhi c C : ℝ} (S : FarSetting iβ noise P' f βlo βhi c C)
    (hc : 0 < c) (hC : 0 < C) (hP : IsCompact P) (hPP : P ⊆ P') {p₀ : Fin q → ℝ} (hp₀ : p₀ ∈ P)
    (hband : BandK iβ P f p₀) {ℓ : ℝ} (hℓ : d ≤ ℓ) {κ₁ : ℝ} (hκ₁ : 0 < κ₁) {C₀ : ℝ} (hC₀ : 2 ≤ C₀)
    (x : ∀ n, Fin n → EuclideanSpace ℝ (Fin d)) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ y, χ y ≠ 0)
    {Lχ : ℝ} (hLχ : 0 < Lχ) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (hpd : ∀ᶠ n : ℕ in atTop, ∀ p ∈ P, (SigP noise f (x n) p).PosDef)
    (hnv : ∀ a, noise = some a → ∀ p ∈ P, 0 ≤ p a)
    {CB : ℝ} (hCB : 0 ≤ CB)
    (H1 : let ρ : ℕ → ℝ := fun n => exp (d * (Real.log n / ℓ)) / n * (Real.log n / ℓ) ^ (-((κ₁ + 2) * d + 4))
      ∀ᶠ n : ℕ in atTop, ∀ pQ ∈ P, cube pQ (ρ n) ⊆ P' →
        (exp (CB * ρ n * Real.log n) • SigBr noise f (x n) pQ (-(C4 q C * ρ n)) (-ρ n) -
          SigBr noise f (x n) pQ (C4 q C * ρ n) (ρ n)).PosSemidef ∧
        (SigBr noise f (x n) pQ (-(C4 q C * ρ n)) (-ρ n)).PosDef)
    (H2 : ∀ Smax : ℝ, 0 ≤ Smax → ∃ CE' ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let L := Real.log n / ℓ
      let R := ⌈L ^ 2⌉₊
      let KS := KR Lχ R ((L ^ κ₁)⁻¹ * exp L) v
      ∃ W : Matrix (KS ⊕ KS) (Fin n) ℝ,
        (∀ g, ClassG d βlo βhi (c * exp (-1)) (C * exp 1 + (C + 1)) g →
          ‖nrmW (nomOn (fun k => kap χ * g (lcPt d (2 * π * R / Lχ) k)) KS) W (specCov volume (x n) g) - 1‖ ≤
            CE' * L ^ (-(3 / 2) : ℝ)) ∧
        ∀ s2, 0 ≤ s2 → s2 ≤ Smax → (noise = none → s2 = 0) →
          s2 * ‖nrmW (nomOn (fun k => kap χ * f p₀ (lcPt d (2 * π * R / Lχ) k)) KS) W 1‖ ≤ CE' * L ^ (-(3 / 2) : ℝ)) :
    ∃ cκ > (0 : ℝ), ∃ CN > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let L := Real.log n / ℓ
      ∀ t : ℝ, 0 ≤ t →
        pC (SigP noise f (x n)) p₀ {p | p ∈ P ∧ C₀ / L ≤ |p iβ - p₀ iβ|} t ≤
          ENNReal.ofReal ((CN / (exp (d * L) / n * L ^ (-((κ₁ + 2) * d + 4)))) ^ q *
            exp (t / 2 - cκ * (exp (d * L) * L ^ (-((κ₁ + 2) * d + 2))))) := by
  haveI : NeZero d := ⟨by omega⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hβ := S.βlo_gt
  set c1 := c * exp (-1)
  set C1 := C * exp 1 + (C + 1)
  have hc1 : 0 < c1 := by positivity
  have hC1 : 0 < C1 := by positivity
  have hcA : 0 < cA := cA_pos
  have hCA : 0 < CA := by unfold CA; norm_num
  set τ := (κ₁ + 2) * d
  have hτ : 2 ≤ τ := by simp only [τ]; nlinarith
  -- the noise range
  obtain ⟨Smax, hSm0, hSm⟩ : ∃ Smax ≥ (0 : ℝ), ∀ a, noise = some a → ∀ p ∈ P, p a + 1 ≤ Smax := by
    obtain ⟨B, hB⟩ := hP.isBounded.exists_norm_le
    refine ⟨|B| + 1, by positivity, fun a _ p hp => ?_⟩
    have := (le_abs_self (p a)).trans ((norm_le_pi_norm p a).trans (hB p hp))
    linarith [le_abs_self B]
  obtain ⟨CE', hCE', H2⟩ := H2 Smax hSm0
  obtain ⟨cb, hcb, K₀, hband⟩ := hband
  obtain ⟨Cs, cm, c', C', hCs, hcm, hc', hC', Hsep⟩ := sep_band hd C1 hC1
  obtain ⟨ρc, hρc, Rb, hRb, Hcov⟩ := far_cover_56c hP S.isOpen hPP
  obtain ⟨ρi, hρi, _, _, _, _, Hi⟩ := far_brackets_i_paper_56c (d := d) (βhi := βhi) iβ hc hC hβ
  have h4 := C4_pos iβ hC
  set ρr := rho0 d q βlo C
  have hρr : 0 < ρr := rho0_pos iβ hC hβ
  set as := 4 * π / Lχ
  have has : 0 < as := by positivity
  set c₀ := c' * cb / 2
  have hc₀ : 0 < c₀ := by positivity
  set m₀ := cm / as ^ d
  have hm₀ : 0 < m₀ := by positivity
  set a₁ := CB * ℓ / 4
  set a₂ := 3 * C4 q C * ℓ
  set a₃ := (2 * CE') ^ 2
  refine ⟨cA * c₀ * m₀ / 2, by positivity, 4 * Rb + 2, by positivity, ?_⟩
  -- eventualities in `x = L`
  have hLt : Tendsto (fun n : ℕ => Real.log n / ℓ) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hℓ0
  have E1 := hLt.eventually_ge_atTop (max 1 (2 * (a₁ / m₀ + cA * a₂ + CA * a₃) / (cA * c₀)))
  -- `K ≥ max(1, K₀)`, `s ≤ K/C_s`, `C' s/K ≤ cb L^{-2}/2`, `log K ≥ L/2`
  have E2 := hLt.eventually (ev_rpow_exp κ₁ (ε := 1 / (max 1 K₀)) (by positivity))
  have E3 := hLt.eventually (ev_rpow_exp (κ₁ + 2) (ε := 1 / (as * Cs)) (by positivity))
  have E4 := hLt.eventually (ev_rpow_exp (κ₁ + 4) (ε := cb / (2 * (C' * as + 1))) (by positivity))
  have E5 := hLt.eventually (ev_rpow_exp (2 * κ₁) (ε := 1) one_pos)
  have hrp : ∀ {e : ℝ}, 0 < e → ∀ {η : ℝ}, 0 < η → ∀ᶠ y : ℝ in atTop, y ^ (-e) ≤ η := fun he η hη =>
    (tendsto_rpow_neg_atTop he).eventually (ge_mem_nhds hη)
  have E6 := hLt.eventually (hrp (by linarith : 0 < τ + 4) (lt_min (lt_min hρc hρi) (lt_min hρr one_pos)))
  have E7 := hLt.eventually (hrp (by norm_num : (0 : ℝ) < 3 / 2) (by positivity : 0 < 1 / (40 * (CE' + 1))))
  filter_upwards [E1, E2, E3, E4, E5, E6, E7, hpd, H1, H2, eventually_ge_atTop 3] with n e1 e2 e3 e4 e5 e6 e7 hpdn h1 h2 hn3
  intro L t _
  obtain ⟨W, hW1, hW2⟩ := h2
  exact far_bc_one_57c hd S hc hC hPP hp₀ hℓ hκ₁ hC₀ hχ hne hLχ hv hnv hSm0 hSm hCB hCE' hcb hband hCs hcm hc' hC' Hsep hRb Hcov
    (fun pQ ρ h h' h'' => (Hi noise P' f S pQ ρ h h' h'').2.1) hn3 (x n) hpdn (mul_div_cancel₀ _ hℓ0.ne').symm e1 e2 e3 e4 e5
    e6 e7 h1 W hW1 hW2 t

end MLEJets.Far56c
