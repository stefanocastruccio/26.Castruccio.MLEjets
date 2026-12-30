import MLEJets.Skeleton.Part2
import GaussianLean.Matrices.BlockEigen
/-!
# `prop:nlorders` and `prop:nlregular`: exact orders with measurement error

Paper: `supp/part2.tex`, Proposition `prop:nlorders` ("Exact orders on designs with fill distance
`O(n^{-1/d})`") and its proof (paragraph *Proposition `prop:nlorders`* of the joint proof with
`prop:nlboundary`); the proof of `prop:nlregular` repeats it with Construction 4.

* `nlorders_lower` (the first sentence of `prop:nlorders`): from `eq:pb-lower` (the output of
  `lem:tv-sum`(d) for the test vectors of the construction, `M = 1`), `τ_R → 0`, the band cost
  `∫_{1≤|ω|≤ρ}s_v² ≤ C_ρ|v|²`, the Gram condition `∫_{1≤|ω|≤K'}s_v² ≥ 2c₁B(v)` (`ass:nlnondeg`),
  `b_a(K')² → ∞` (so `|v|² = o(B(v))`) and `K' ≥ cN_n` (so `b_a(K')² ≥ c∫_{|ω|≤N_n}m_a²`), it follows that
  `vᵀIₙv ≥ c∑_a v_a²∫_{|ω|≤N_n}m_a²` for all large `n` and all `v` in the jet span.  The choices of the
  paper (`η = 1/2`, `R` with `Cqτ_R² ≤ c₁/8`, then `n` large) are made explicitly.
* `P2_nlorders_infoEps` (the second sentence): with the upper bounds `I_{n,aa} ≤ C∫_{|ω|≤N_n}m_a²`
  (`gd-lem:bessel`(c), `eq:tr-noisyk`) and `prop:nlnoise` (`I_{n,εε} ~ n/(2σ⁴)`, normalized cross terms
  `→ 0`), Assumption `ass:infoeps` holds (block step: `GaussianLean.block_quad_lower`,
  `GaussianLean.psd_quad_le_of_diag_le`).
* `P2_nlnoise_of_eigen`: the two `prop:nlnoise` inputs from the eigenvalue form (`P2_Ieps_asymp`,
  `P2_ratio_zero`).
* `P2_hypNlOrders`: the named hypothesis `HypNlOrders` of `Skeleton/Part2.lean` follows from the finer
  list `HypNlOrdersInputs` (each field one step of the paper's proof).
-/

namespace GaussianLean.Skeleton
noncomputable section
open Filter Topology Matrix

/-! ## The lower bound in the jet span -/

/-- `B(v) = ∑_a v_a² b_a(K')²`. -/
def nlB {q : ℕ} (b2 : Fin q → ℝ) (v : Fin q → ℝ) : ℝ := ∑ a, v a ^ 2 * b2 a

/-- **Inputs of the lower bound of `prop:nlorders`** (for the matrices `I n`, noise index `e`, orders
`menv n a = ∫_{|ω|≤N_n}m_a²`; `v` ranges over the jet span `{v_e = 0}`):
* `pb` — `eq:pb-lower` (`lem:tv-sum`(d) for the construction with `M = 1`, which gives `κ_Uϖ^{-1} ≥ κ`):
  for every `R ≥ 1` and `η ∈ (0,1]` there is `o(1)` with
  `vᵀIₙv ≥ ½κ{(1-η)∫_{ρ≤|ω|≤K'}s_v² - (η⁻¹Cqτ_R² + o(1))B(v)}` (`SR R n v = ∫_{ρ(R)≤|ω|≤K'}s_v²`);
* `tau` — `τ_R → 0`;
* `band` — the band `1 ≤ |ω| ≤ ρ` costs `C_ρ|v|²`;
* `gram` — the Gram condition of `ass:nlnondeg`: `∫_{1≤|ω|≤K'}s_v² ≥ 2c₁B(v)` (`Sfull n v`);
* `bdiv` — `b_a(K')² → ∞` for jet coordinates (`|v|² = o(B(v))`);
* `bN` — `K' ≥ cN_n`, so `b_a(K')² ≥ c∫_{|ω|≤N_n}m_a²`. -/
structure NlPbInputs {q : ℕ} (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (e : Fin q) (menv : ℕ → Fin q → ℝ)
    (b2 : ℕ → Fin q → ℝ) (Sfull : ℕ → (Fin q → ℝ) → ℝ) (SR : ℝ → ℕ → (Fin q → ℝ) → ℝ)
    (τ : ℝ → ℝ) : Prop where
  pb : ∃ κ Cq : ℝ, 0 < κ ∧ 0 ≤ Cq ∧ ∀ R : ℝ, 1 ≤ R → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v e = 0 →
      κ / 2 * ((1 - η) * SR R n v - (η⁻¹ * Cq * τ R ^ 2 + o n) * nlB (b2 n) v) ≤ v ⬝ᵥ (I n *ᵥ v)
  tau : Tendsto τ atTop (𝓝 0)
  band : ∀ R : ℝ, 1 ≤ R → ∃ Cρ : ℝ, ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v e = 0 →
    Sfull n v - SR R n v ≤ Cρ * ∑ a, v a ^ 2
  gram : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v e = 0 → 2 * c₁ * nlB (b2 n) v ≤ Sfull n v
  bdiv : ∀ a, a ≠ e → Tendsto (fun n => b2 n a) atTop atTop
  bN : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ a, a ≠ e → c * menv n a ≤ b2 n a

/-- **`prop:nlorders`, first sentence** (paragraph *Proposition `prop:nlorders`* of the proof): there is
`c > 0` with `vᵀIₙv ≥ c∑_a v_a²∫_{|ω|≤N_n}m_a²` for all large `n` and all `v` in the jet span. -/
theorem nlorders_lower {q : ℕ} {I : ℕ → Matrix (Fin q) (Fin q) ℝ} {e : Fin q} {menv : ℕ → Fin q → ℝ}
    {b2 : ℕ → Fin q → ℝ} {Sfull : ℕ → (Fin q → ℝ) → ℝ} {SR : ℝ → ℕ → (Fin q → ℝ) → ℝ} {τ : ℝ → ℝ}
    (h : NlPbInputs I e menv b2 Sfull SR τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v e = 0 →
      c * ∑ a, v a ^ 2 * menv n a ≤ v ⬝ᵥ (I n *ᵥ v) := by
  obtain ⟨κ, Cq, hκ, hCq, hpb⟩ := h.pb
  obtain ⟨c₁, hc₁, hgram⟩ := h.gram
  obtain ⟨cN, hcN, hbN⟩ := h.bN
  -- choose `R ≥ 1` with `2Cqτ_R² ≤ c₁/4`
  have hτ2 : Tendsto (fun R => 2 * Cq * τ R ^ 2) atTop (𝓝 0) := by
    have := (h.tau.pow 2).const_mul (2 * Cq); simpa using this
  obtain ⟨R, hR1, hRτ⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hτ2.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c₁ / 4)))).exists
  obtain ⟨o, ho, hpbR⟩ := hpb R hR1 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Cρ, hband⟩ := h.band R hR1
  set Cρ' := max Cρ 0
  have hb_big : ∀ᶠ n in atTop, ∀ a, a ≠ e → 2 * Cρ' / c₁ ≤ b2 n a := by
    refine eventually_all.2 fun a => ?_
    by_cases ha : a = e
    · exact Eventually.of_forall fun _ h => absurd ha h
    · exact (h.bdiv a ha).eventually_ge_atTop _ |>.mono fun _ h _ => h
  have ho' : ∀ᶠ n in atTop, o n ≤ c₁ / 4 := ho.eventually (ge_mem_nhds (by positivity))
  refine ⟨κ * c₁ * cN / 8, by positivity, ?_⟩
  filter_upwards [hpbR, hband, hgram, hbN, hb_big, ho'] with n hpb' hband' hgram' hbN' hbig hon
  intro v hv
  set B := nlB (b2 n) v
  set V := ∑ a, v a ^ 2
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- `B ≥ (2Cρ'/c₁)|v|²`
  have hBV : 2 * Cρ' / c₁ * V ≤ B := by
    simp only [B, V, nlB, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : a = e
    · subst ha; simp [hv]
    · have := hbig a ha; nlinarith [sq_nonneg (v a)]
  have hCρ0 : 0 ≤ Cρ' := le_max_right _ _
  have hB0 : 0 ≤ B := le_trans (by positivity) hBV
  have hCV : Cρ' / 2 * V ≤ c₁ / 4 * B := by
    have : Cρ' / 2 * V = c₁ / 4 * (2 * Cρ' / c₁ * V) := by field_simp; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hBV (by positivity)
  -- the `menv` bound
  have hBm : cN * ∑ a, v a ^ 2 * menv n a ≤ B := by
    simp only [B, nlB, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : a = e
    · subst ha; simp [hv]
    · have := hbN' a ha; nlinarith [sq_nonneg (v a)]
  have h1 := hpb' v hv
  have h2 := hband' v hv
  have h3 := hgram' v hv
  have hSR : 2 * c₁ * B - Cρ' * V ≤ SR R n v := by
    have : Cρ * V ≤ Cρ' * V := mul_le_mul_of_nonneg_right (le_max_left _ _) hV0
    linarith
  have hmain : c₁ / 4 * B ≤ (1 - 1 / 2) * SR R n v - ((1 / 2)⁻¹ * Cq * τ R ^ 2 + o n) * B := by
    have e2 : ((1 / 2 : ℝ)⁻¹ * Cq * τ R ^ 2) = 2 * Cq * τ R ^ 2 := by norm_num
    rw [e2]
    have : (2 * Cq * τ R ^ 2 + o n) * B ≤ (c₁ / 4 + c₁ / 4) * B :=
      mul_le_mul_of_nonneg_right (by linarith) hB0
    nlinarith
  calc κ * c₁ * cN / 8 * ∑ a, v a ^ 2 * menv n a
      = κ / 2 * (c₁ / 4 * (cN * ∑ a, v a ^ 2 * menv n a)) := by ring
    _ ≤ κ / 2 * (c₁ / 4 * B) := by gcongr
    _ ≤ κ / 2 * ((1 - 1 / 2) * SR R n v - ((1 / 2)⁻¹ * Cq * τ R ^ 2 + o n) * B) := by gcongr
    _ ≤ v ⬝ᵥ (I n *ᵥ v) := h1

/-! ## Assumption `ass:infoeps` -/

lemma P2qf_eq_dot {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (u : P2Vec q) :
    P2qf A u = (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp u) := rfl

lemma P2_norm_sq_eq {q : ℕ} (u : P2Vec q) : ‖u‖ ^ 2 = ∑ i, (WithLp.ofLp u) i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

/-- `vᵀ(ΔIΔ)v = (Δv)ᵀI(Δv)`. -/
lemma P2norm_dot {q : ℕ} (δ : Fin q → ℝ) (A : Matrix (Fin q) (Fin q) ℝ) (v : Fin q → ℝ) :
    v ⬝ᵥ (P2norm δ A *ᵥ v) = (fun i => δ i * v i) ⬝ᵥ (A *ᵥ fun i => δ i * v i) := by
  simp only [dotProduct, mulVec, P2norm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **`prop:nlorders`, second sentence** (`ass:infoeps`): from the lower bound in the jet span, the upper
bounds `I_{n,aa} ≤ C∫_{|ω|≤N_n}m_a²` (`gd-lem:bessel`(c), `eq:tr-noisyk`), `prop:nlnoise`
(`I_{n,εε}/(n/(2σ⁴)) → 1` and `I_{n,aε}/(I_{n,aa}I_{n,εε})^{1/2} → 0`), the norming
`Δ_{n,a}²I_{n,aa} ∈ [c₀,C₀]` (`Δₙ = diag(Iₙ)^{-1/2}` gives `c₀ = C₀ = 1`) and `Iₙ ⪰ 0`. -/
theorem P2_nlorders_infoEps {q r : ℕ} {M : P2Model q r} (D : P2Design M) (e : Fin q)
    (hnoise : M.noise = some e)
    (hpsd : ∀ᶠ n in atTop, (M.Info n 0 M.η0).PosSemidef)
    (hΔ : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop, ∀ a,
      c₀ ≤ M.Δ n a ^ 2 * M.Info n 0 M.η0 a a ∧ M.Δ n a ^ 2 * M.Info n 0 M.η0 a a ≤ C₀)
    (hlow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v e = 0 →
      c * ∑ a, v a ^ 2 * D.menv n a ≤ v ⬝ᵥ (M.Info n 0 M.η0 *ᵥ v))
    (hup : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ a, a ≠ e → M.Info n 0 M.η0 a a ≤ C * D.menv n a)
    (hee : ∃ σ2 : ℝ, 0 < σ2 ∧
      Tendsto (fun n : ℕ => M.Info n 0 M.η0 e e / ((n : ℝ) / (2 * σ2 ^ 2))) atTop (𝓝 1))
    (hcross : ∀ a, a ≠ e → Tendsto (fun n => M.Info n 0 M.η0 a e /
      Real.sqrt (M.Info n 0 M.η0 a a * M.Info n 0 M.η0 e e)) atTop (𝓝 0)) :
    D.InfoEps e := by
  obtain ⟨c₀, C₀, hc₀, hΔ'⟩ := hΔ
  obtain ⟨cl, hcl, hlow'⟩ := hlow
  obtain ⟨Cu, hCu, hup'⟩ := hup
  obtain ⟨σ2, hσ, hee'⟩ := hee
  set I := fun n => M.Info n 0 M.η0
  have hjet : ∀ a, M.jet a → a ≠ e := fun a ha h => ha (h ▸ hnoise)
  -- constants
  set cj := cl * c₀ / Cu
  set c2 := min cj c₀
  have hc2 : 0 < c2 := lt_min (by positivity) hc₀
  have hC₀ : 0 < C₀ := by
    obtain ⟨n, hn⟩ := hΔ'.exists
    exact lt_of_lt_of_le hc₀ ((hn e).1.trans (hn e).2)
  set δ := c2 / (2 * ((q : ℝ) + 1) * C₀)
  have hδ : 0 < δ := by positivity
  have hcr : ∀ᶠ n in atTop, ∀ a, a ≠ e →
      |M.Info n 0 M.η0 a e / Real.sqrt (M.Info n 0 M.η0 a a * M.Info n 0 M.η0 e e)| ≤ δ := by
    refine eventually_all.2 fun a => ?_
    by_cases ha : a = e
    · exact Eventually.of_forall fun _ h => absurd ha h
    · have := (hcross a ha).abs
      simp only [abs_zero] at this
      exact (this.eventually (ge_mem_nhds hδ)).mono fun _ h _ => h
  have hee2 : ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ M.Info n 0 M.η0 e e / ((n : ℝ) / (2 * σ2 ^ 2)) :=
    hee'.eventually (le_mem_nhds (by norm_num))
  refine ⟨hnoise, min cl (min (1 / (4 * σ2 ^ 2)) (c2 / 2)), q * C₀, by positivity, ?_⟩
  filter_upwards [hpsd, hΔ', hlow', hup', hcr, hee2, eventually_gt_atTop 0] with n hP hD hL hU hC hE hn0
  have hIaa : ∀ a, 0 < I n a a := by
    intro a
    have h1 := (hD a).1
    have : 0 ≤ I n a a := hP.diag_nonneg
    rcases this.lt_or_eq with h | h
    · exact h
    · exfalso; simp only [I] at h; rw [← h] at h1; simp at h1; linarith
  refine ⟨fun a ha => ?_, ?_, fun u => ?_⟩
  · -- `c menv ≤ I_aa`
    have := hL (Pi.single a 1) (by simp [hjet a ha])
    have e1 : (Pi.single a (1 : ℝ)) ⬝ᵥ (M.Info n 0 M.η0 *ᵥ Pi.single a 1) = M.Info n 0 M.η0 a a := by
      simp [dotProduct, mulVec, Pi.single_apply]
    have e2 : ∑ b, (Pi.single a (1 : ℝ) : Fin q → ℝ) b ^ 2 * D.menv n b = D.menv n a := by
      simp [Pi.single_apply]
    rw [e1, e2] at this
    have hm : 0 ≤ D.menv n a := by
      have := hU a (hjet a ha)
      have := hIaa a
      by_contra hneg; rw [not_le] at hneg; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm) this
  · -- `c n ≤ I_εε`
    have hn : (0 : ℝ) < n := by exact_mod_cast hn0
    have hpos : 0 < (n : ℝ) / (2 * σ2 ^ 2) := by positivity
    rw [le_div_iff₀ hpos] at hE
    have : min cl (min (1 / (4 * σ2 ^ 2)) (c2 / 2)) * n ≤ 1 / (4 * σ2 ^ 2) * n :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hn.le
    have e3 : 1 / (4 * σ2 ^ 2) * (n : ℝ) = 1 / 2 * ((n : ℝ) / (2 * σ2 ^ 2)) := by field_simp; ring
    linarith
  · -- eigenvalues of `Γₙ`
    set Γ := M.Γn n M.η0
    have hΓ : ∀ a b, Γ a b = M.Δ n a * I n a b * M.Δ n b := fun a b => P2norm_apply _ _ a b
    have hsymI : ∀ i j, I n i j = I n j i := fun i j => by
      have := hP.isHermitian.apply i j; simpa using this.symm
    have hsym : ∀ i j, Γ i j = Γ j i := fun i j => by rw [hΓ, hΓ, hsymI]; ring
    have hΓpsd : Γ.PosSemidef := by
      have := hP.mul_mul_conjTranspose_same (P2diag (M.Δ n))
      simpa [Γ, P2Model.Γn, P2norm, P2diag, Matrix.diagonal_conjTranspose] using this
    have hdiag : ∀ a, Γ a a = M.Δ n a ^ 2 * I n a a := fun a => by rw [hΓ]; ring
    -- jet block
    have hjetΓ : ∀ v : Fin q → ℝ, v e = 0 → c2 * ∑ i, v i ^ 2 ≤ v ⬝ᵥ (Γ *ᵥ v) := by
      intro v hv
      rw [show Γ = P2norm (M.Δ n) (M.Info n 0 M.η0) from rfl, P2norm_dot]
      have h := hL (fun i => M.Δ n i * v i) (by simp [hv])
      refine le_trans ?_ h
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases ha : a = e
      · subst ha; simp [hv]
      · have hIa := hIaa a
        have hUa := hU a ha
        have hDa := (hD a).1
        have hm : I n a a / Cu ≤ D.menv n a := by rw [div_le_iff₀ hCu]; simp only [I]; linarith
        have : cj * v a ^ 2 ≤ cl * ((M.Δ n a * v a) ^ 2 * D.menv n a) := by
          have h1 : (M.Δ n a * v a) ^ 2 * (I n a a / Cu) ≤ (M.Δ n a * v a) ^ 2 * D.menv n a :=
            mul_le_mul_of_nonneg_left hm (sq_nonneg _)
          have h2 : (M.Δ n a * v a) ^ 2 * (I n a a / Cu) = (M.Δ n a ^ 2 * I n a a) * v a ^ 2 / Cu := by
            ring
          have h3 : c₀ * v a ^ 2 / Cu ≤ (M.Δ n a ^ 2 * I n a a) * v a ^ 2 / Cu := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by simpa [I] using hDa) (sq_nonneg _)) hCu.le
          have h4 : cj * v a ^ 2 = cl * (c₀ * v a ^ 2 / Cu) := by simp only [cj]; ring
          rw [h4]; exact mul_le_mul_of_nonneg_left (by linarith) hcl.le
        exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) this
    have heeΓ : c2 ≤ Γ e e := by rw [hdiag]; exact (min_le_right _ _).trans (by simpa [I] using (hD e).1)
    have hcrossΓ : ∀ a, a ≠ e → |Γ a e| ≤ δ * C₀ := by
      intro a ha
      set ρ := I n a e / Real.sqrt (I n a a * I n e e)
      have hpos : 0 < I n a a * I n e e := mul_pos (hIaa a) (hIaa e)
      have hsq : Real.sqrt (I n a a * I n e e) ^ 2 = I n a a * I n e e := Real.sq_sqrt hpos.le
      have hIae : I n a e = ρ * Real.sqrt (I n a a * I n e e) := by
        simp only [ρ]; field_simp
      have hρ : |ρ| ≤ δ := hC a ha
      have h1 : Γ a e ^ 2 = ρ ^ 2 * ((M.Δ n a ^ 2 * I n a a) * (M.Δ n e ^ 2 * I n e e)) := by
        rw [hΓ]; simp only [I] at hIae ⊢; rw [hIae, mul_pow, mul_pow, mul_pow, hsq]; ring
      have h2 : (M.Δ n a ^ 2 * I n a a) * (M.Δ n e ^ 2 * I n e e) ≤ C₀ * C₀ :=
        mul_le_mul (by simpa [I] using (hD a).2) (by simpa [I] using (hD e).2)
          (le_trans hc₀.le (by simpa [I] using (hD e).1)) hC₀.le
      have h3 : Γ a e ^ 2 ≤ (δ * C₀) ^ 2 := by
        rw [h1]
        have : ρ ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρ 2
        calc ρ ^ 2 * ((M.Δ n a ^ 2 * I n a a) * (M.Δ n e ^ 2 * I n e e)) ≤ δ ^ 2 * (C₀ * C₀) :=
              mul_le_mul this h2 (mul_nonneg (hc₀.le.trans (by simpa [I] using (hD a).1))
                (hc₀.le.trans (by simpa [I] using (hD e).1))) (by positivity)
          _ = (δ * C₀) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 (by rwa [sq_abs])
    have hsmall : 4 * q * (δ * C₀) ^ 2 ≤ c2 ^ 2 := by
      have e4 : δ * C₀ = c2 / (2 * ((q : ℝ) + 1)) := by simp only [δ]; field_simp
      rw [e4, div_pow, mul_pow]
      have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg c2, mul_nonneg hq (sq_nonneg c2)]
    have hlo := GaussianLean.block_quad_lower hsym e hc2 hjetΓ heeΓ hcrossΓ hsmall (WithLp.ofLp u)
    have hhi := GaussianLean.psd_quad_le_of_diag_le hΓpsd (C := C₀)
      (fun a => by rw [hdiag]; simpa [I] using (hD a).2) (WithLp.ofLp u)
    rw [P2qf_eq_dot, P2_norm_sq_eq]
    refine ⟨le_trans ?_ hlo, by simpa [Γ] using hhi⟩
    have : min cl (min (1 / (4 * σ2 ^ 2)) (c2 / 2)) ≤ c2 / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **`prop:nlnoise` in the form used above**, from the eigenvalue form (`P2_Ieps_asymp`,
`P2_ratio_zero`): if `I_{n,εε} = ½∑_k(λ_k + σ²)^{-2}` over the `n` eigenvalues of `Σ_f`, `lem:nlmass`
holds and `N_n^d/n → 0`, then `I_{n,εε}/(n/(2σ⁴)) → 1`; and the normalized cross term tends to zero
when `|I_{n,aε}| ≤ aₙ`, `bₙ ≤ I_{n,aa}I_{n,εε}`, `aₙ²/bₙ → 0`. -/
theorem P2_nlnoise_of_eigen (Iee Iae Iaa : ℕ → ℝ) (lam : ∀ m, Fin m → ℝ) (s C : ℝ) (Nd a b : ℕ → ℝ)
    (hs : 0 < s) (hl : ∀ m k, 0 ≤ lam m k)
    (hid : ∀ᶠ m in atTop, Iee m = (1 / 2) * ∑ k, 1 / (lam m k + s) ^ 2)
    (hmass : ∀ m, ∑ k, lam m k / (lam m k + s) ≤ C * Nd m) (hNd0 : ∀ m, 0 ≤ Nd m)
    (hNd : Tendsto (fun m => Nd m / m) atTop (𝓝 0))
    (hxa : ∀ᶠ m in atTop, |Iae m| ≤ a m) (hb : ∀ᶠ m in atTop, 0 < b m ∧ b m ≤ Iaa m * Iee m)
    (hab : Tendsto (fun m => a m ^ 2 / b m) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => Iee m / ((m : ℝ) / (2 * s ^ 2))) atTop (𝓝 1) ∧
    Tendsto (fun m => Iae m / Real.sqrt (Iaa m * Iee m)) atTop (𝓝 0) := by
  refine ⟨?_, P2_ratio_zero hxa hb hab⟩
  -- shift by one to have `0 < n`
  have hsh : Tendsto (fun m : ℕ => ((1 / 2) * ∑ k, 1 / (lam (m + 1) k + s) ^ 2) /
      (((m + 1 : ℕ) : ℝ) / (2 * s ^ 2))) atTop (𝓝 1) :=
    P2_Ieps_asymp (fun m => m + 1) (fun m => lam (m + 1)) s C (fun m => Nd (m + 1)) hs
      (fun m k => hl _ k) (fun m => Nat.succ_pos m) (fun m => hmass _) (fun m => hNd0 _)
      ((tendsto_add_atTop_iff_nat 1).2 hNd)
  have h2 : Tendsto (fun m : ℕ => ((1 / 2) * ∑ k, 1 / (lam m k + s) ^ 2) / ((m : ℝ) / (2 * s ^ 2)))
      atTop (𝓝 1) := (tendsto_add_atTop_iff_nat 1).1 hsh
  refine h2.congr' ?_
  filter_upwards [hid] with m hm
  rw [hm]

/-! ## Discharging `HypNlOrders` -/

/-- **The inputs of `prop:nlorders` / `prop:nlregular`** (each one step of the paper's proof), under
`ass:nlnondeg` and the design hypothesis (fill distance `≤ C₀n^{-1/d}`, Construction 2, or
`ass:nlregular`, Construction 4): the inputs `NlPbInputs` of the lower bound (`eq:pb-lower` from
`lem:tv-sum`(d) with `lem:tv-close`, `lem:tv-noise`, `gd-lem:lpr`/`lem:nllpr`; the Gram condition;
`K' ≍ N_n`), the upper bounds (`gd-lem:bessel`(c), `eq:tr-noisyk`), `prop:nlnoise`, `Iₙ ⪰ 0`, and the
norming `Δₙ = diag(Iₙ)^{-1/2}` up to constants. -/
def P2Design.HypNlOrdersInputs {q r : ℕ} {M : P2Model q r} (D : P2Design M) (e : Fin q) : Prop :=
  D.AssStd → D.nondeg → (D.fill ∨ D.locreg) →
    M.noise = some e ∧
    (∀ᶠ n in atTop, (M.Info n 0 M.η0).PosSemidef) ∧
    (∃ c₀ C₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop, ∀ a,
      c₀ ≤ M.Δ n a ^ 2 * M.Info n 0 M.η0 a a ∧ M.Δ n a ^ 2 * M.Info n 0 M.η0 a a ≤ C₀) ∧
    (∃ (b2 : ℕ → Fin q → ℝ) (Sfull : ℕ → (Fin q → ℝ) → ℝ) (SR : ℝ → ℕ → (Fin q → ℝ) → ℝ) (τ : ℝ → ℝ),
      NlPbInputs (fun n => M.Info n 0 M.η0) e D.menv b2 Sfull SR τ) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ a, a ≠ e → M.Info n 0 M.η0 a a ≤ C * D.menv n a) ∧
    (∃ σ2 : ℝ, 0 < σ2 ∧
      Tendsto (fun n : ℕ => M.Info n 0 M.η0 e e / ((n : ℝ) / (2 * σ2 ^ 2))) atTop (𝓝 1)) ∧
    (∀ a, a ≠ e → Tendsto (fun n => M.Info n 0 M.η0 a e /
      Real.sqrt (M.Info n 0 M.η0 a a * M.Info n 0 M.η0 e e)) atTop (𝓝 0))

/-- **`prop:nlorders` and `prop:nlregular`** (`ass:infoeps`): the named hypothesis `HypNlOrders`
follows from its inputs `HypNlOrdersInputs`. -/
theorem P2_hypNlOrders {q r : ℕ} {M : P2Model q r} (D : P2Design M) (e : Fin q)
    (h : D.HypNlOrdersInputs e) : D.HypNlOrders e := by
  intro hS hnd hdes
  obtain ⟨hn, hpsd, hΔ, ⟨b2, Sfull, SR, τ, hpb⟩, hup, hee, hcr⟩ := h hS hnd hdes
  exact P2_nlorders_infoEps D e hn hpsd hΔ (nlorders_lower hpb) hup hee hcr

/-- **`thm:part2`(d)** with `HypNlOrders` replaced by its inputs. -/
theorem P2_thm_part2_d_inputs {q r : ℕ} {M : P2Model q r} (D : P2Design M) (nobs : ℕ → ℝ) (e : Fin q)
    (tool : P2LkMain M nobs) (H : Set (P2Vec r)) (hord : D.HypNlOrdersInputs e)
    (hver : D.HypNuggetVerif nobs e H) (hS : D.AssStd) (hnd : D.nondeg) (hdes : D.fill ∨ D.locreg) :
    D.InfoEps e ∧ M.LAN M.η0 ∧
    (∀ (U : ℕ → Set (P2Vec q)), D.HypNlKL U → D.nlglobal → P2IdentEps M U) :=
  P2_thm_part2_d D nobs e tool H (P2_hypNlOrders D e hord) hver hS hnd hdes

end
end GaussianLean.Skeleton
