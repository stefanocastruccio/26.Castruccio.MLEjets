import MLEJets.Bridge.P2FarBlocks

/-!
# `cor:far`(c) on the concrete Part 2 model with block data required only for large `n`

`P2FarBlocksC` asks for a `FarBlockData` at **every** `n` (the rates only eventually). A concrete construction (cover,
brackets of `lem:nlbrackets`, blocks of `lem:nlsparse`, separation of `lem:far-lattice`) only exists for large `n`
(e.g. `n ≥ 3`, `ρ ≤ σ_lo/2`, `ε + ε' ≤ 1/20`). Here the block data are required only eventually: the far bound is a
limit statement, and the sequence is shifted by `n₀` (shifted covariance data `CovData.shift`).

* `CovData.shift`: the covariance data `k ↦ Σ_{k+n₀}`; `farDensProb (C.shift n₀) k = farDensProb C (k+n₀)`.
* `P2FarBlocksCev`: as `P2FarBlocksC`, with `∀ᶠ n, ∃ B : FarBlockData …` (block data and rates eventually).
* **`P2FarBlocksCev.farBound`**: `P2FarBound` from `P2FarBlocksCev`, `Lₙ → ∞`, `d ≥ 1`, `d < 2β₀`, `Nₙ = e^{2β₀Lₙ}`
  eventually.
* `P2FarBlocksC.toEv`: `P2FarBlocksC → P2FarBlocksCev`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.Density
open scoped ENNReal

variable {q r : ℕ}

/-- The covariance data shifted by `n₀`: `k ↦ Σ_{k+n₀}`. -/
def CovData.shift {m : ℕ → ℕ} {N : Type*} (C : CovData m q N) (n₀ : ℕ) : CovData (fun k => m (k + n₀)) q N where
  Sig k := C.Sig (k + n₀)
  dSig k := C.dSig (k + n₀)
  η₀ := C.η₀
  Sig_pd k := C.Sig_pd (k + n₀)
  dSig_symm k := C.dSig_symm (k + n₀)

/-- **The block inputs of `cor:far`(c), eventually** (see `P2FarBlocksC`): the `FarBlockData` and its rates are only
required for large `n`. -/
def P2FarBlocksCev (D : P2GaussCovData q r) (far : ℕ → Set (P2Vec q × P2Vec r)) (ι κ' : Type) [DecidableEq κ']
    (L : ℕ → ℝ) (d : ℕ) : Prop :=
  ∃ (c₀ : ℝ) (Af : ℕ → Set ((Fin q → ℝ) × P2Vec r)) (κ₁ κ₃ η cm C' Cδ Cε CN : ℝ),
    0 < c₀ ∧ 0 < cm ∧ 0 ≤ C' ∧ 0 ≤ Cδ ∧ 0 ≤ Cε ∧ 0 ≤ CN ∧ 0 < η ∧ 0 ≤ κ₁ ∧
    (κ₁ + 2) * d + 3 < κ₃ ∧ (∀ n p, p ∈ far n → (WithLp.ofLp p.1, p.2) ∈ Af n) ∧
    ∀ᶠ n in atTop, ∃ B : FarBlocks.FarBlockData ((Fin q → ℝ) × P2Vec r) ι κ' c₀ (D.farCov.Sig n 0 D.farCov.η₀)
        (fun θ => D.farCov.Sig n θ.1 θ.2) (Af n),
      B.L = L n ∧
      cm * Real.exp (d * L n) * L n ^ (-((κ₁ + 2) * d)) ≤ 2 * B.K.card ∧
      B.δ ≤ C' * (Real.exp (d * L n) / D.N n * L n ^ (-κ₃)) * Real.log (D.N n) ∧
      B.δ' ≤ Cδ * (Real.exp (d * L n) / D.N n * L n ^ (-κ₃)) * Real.log (D.N n) ∧
      (B.ε + B.ε') ^ 2 ≤ Cε * L n ^ (-2 - η) ∧
      Real.log (B.s.card) ≤ CN * Real.log (D.N n)

/-- `P2FarBlocksC` gives `P2FarBlocksCev`. -/
theorem P2FarBlocksC.toEv {D : P2GaussCovData q r} {far : ℕ → Set (P2Vec q × P2Vec r)} {ι κ' : Type}
    [DecidableEq κ'] {L : ℕ → ℝ} {d : ℕ} (h : P2FarBlocksC D far ι κ' L d) : P2FarBlocksCev D far ι κ' L d := by
  obtain ⟨c₀, Af, B, κ₁, κ₃, η, cm, C', Cδ, Cε, CN, hc₀, hcm, hC', hCδ, hCε, hCN, hη, hκ₁, hκ₃, hA, hev⟩ := h
  exact ⟨c₀, Af, κ₁, κ₃, η, cm, C', Cδ, Cε, CN, hc₀, hcm, hC', hCδ, hCε, hCN, hη, hκ₁, hκ₃, hA,
    hev.mono fun n hn => ⟨B n, hn⟩⟩

open FarBlocks Real in
/-- **`cor:far`(c) on the concrete Part 2 model from block data for large `n`.** -/
theorem P2FarBlocksCev.farBound {D : P2GaussCovData q r} {far : ℕ → Set (P2Vec q × P2Vec r)} {ι κ' : Type}
    [DecidableEq κ'] {L : ℕ → ℝ} {d : ℕ} (h : P2FarBlocksCev D far ι κ' L d) (A : P2Atoms q r D.N)
    (hL : Tendsto L atTop atTop) (hd : 1 ≤ d) {β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀)
    (hN : ∀ᶠ n in atTop, (D.N n : ℝ) = Real.exp (2 * β₀ * L n)) :
    P2FarBound (D.toModel A) far := by
  obtain ⟨c₀, Af, κ₁, κ₃, η, cm, C', Cδ, Cε, CN, hc₀, hcm, hC', hCδ, hCε, hCN, hη, hκ₁, hκ₃, hA, hev⟩ := h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev.and hN)
  have H0 : ∀ k, _ := fun k => (hn₀ (k + n₀) (Nat.le_add_left _ _)).1
  have HN : ∀ k, (D.N (k + n₀) : ℝ) = Real.exp (2 * β₀ * L (k + n₀)) := fun k =>
    (hn₀ (k + n₀) (Nat.le_add_left _ _)).2
  choose B H using H0
  set Cs := D.farCov.shift n₀ with hCsdef
  set ρ : ℕ → ℝ := fun k => exp (d * L (k + n₀)) / D.N (k + n₀) * L (k + n₀) ^ (-κ₃)
  obtain ⟨hb, hκ, hlog⟩ := GaussianLean.cor_far_budget_c (L := fun k => L (k + n₀))
    (n := fun k => (D.N (k + n₀) : ℝ))
    (m := fun k => 2 * ((B k).K.card : ℝ)) (δ := fun k => C' * ρ k * Real.log (D.N (k + n₀)))
    (δ' := fun k => Cδ * ρ k * Real.log (D.N (k + n₀))) (εb := fun k => (B k).ε + (B k).ε')
    (N := fun k => ((B k).s.card : ℝ)) (ρ := ρ) ((tendsto_add_atTop_iff_nat n₀).2 hL) hd hβ hcm hC' hCδ
    hCε hCN (cA := cA) (CA := CA) cA_pos (by norm_num [CA]) hc₀ hη hκ₁ hκ₃ HN (fun _ => rfl)
    (fun k => (H k).2.1) (fun _ => rfl) (fun _ => rfl) (fun k => (H k).2.2.2.2.1)
    (fun k => Real.log_nonneg (by exact_mod_cast (B k).hs.card_pos)) (fun k => (H k).2.2.2.2.2)
  have hkap : ∀ k, (B k).kap = cA * c₀ * (2 * ((B k).K.card : ℝ)) / L (k + n₀) ^ 2 := fun k => by
    simp only [FarBlockData.kap, (H k).1]
  have hκ' : Tendsto (fun k => (B k).kap) atTop atTop := by simpa only [hkap] using hκ
  have hlog' : Tendsto (fun k => Real.log ((B k).s.card) / (B k).kap) atTop (𝓝 0) := by
    simpa only [hkap] using hlog
  have hbud : ∀ᶠ k in atTop, (B k).budget := by
    filter_upwards [hb] with k hk'
    unfold FarBlockData.budget
    rw [hkap]
    have hK : 0 ≤ 2 * ((B k).K.card : ℝ) := by positivity
    have h1 : (D.N (k + n₀) : ℝ) * (B k).δ ≤ D.N (k + n₀) * (C' * ρ k * Real.log (D.N (k + n₀))) :=
      mul_le_mul_of_nonneg_left (H k).2.2.1 (by positivity)
    have h2 : cA * (2 * ((B k).K.card : ℝ)) * (B k).δ' ≤ cA * (2 * ((B k).K.card : ℝ)) *
        (Cδ * ρ k * Real.log (D.N (k + n₀))) :=
      mul_le_mul_of_nonneg_left (H k).2.2.2.1 (mul_nonneg cA_pos.le hK)
    linarith
  have htend : Tendsto (fun k => farDensProb Cs k (Af (k + n₀)) ((B k).kap / 2)) atTop (𝓝 0) :=
    farDensProb_tendsto_of_blocks Cs (A := fun k => Af (k + n₀)) B hbud hκ' hlog'
  -- back to the unshifted sequence
  set κ : ℕ → ℝ := fun n => (B (n - n₀)).kap
  have hκs : ∀ k, κ (k + n₀) = (B k).kap := fun k => by
    show (B (k + n₀ - n₀)).kap = (B k).kap
    rw [Nat.add_sub_cancel]
  have hκT : Tendsto κ atTop atTop :=
    (tendsto_add_atTop_iff_nat (f := κ) n₀).1 (by simpa only [hκs] using hκ')
  refine p2FarBound_of_farDensProb D A hA hκT ?_
  refine (tendsto_add_atTop_iff_nat (f := fun n => farDensProb D.farCov n (Af n) (κ n / 2)) n₀).1 ?_
  have hf : (fun k => farDensProb D.farCov (k + n₀) (Af (k + n₀)) (κ (k + n₀) / 2)) =
      fun k => farDensProb Cs k (Af (k + n₀)) ((B k).kap / 2) := funext fun k => by rw [hκs]; rfl
  rw [hf]
  exact htend

end MLEJets.Bridge
