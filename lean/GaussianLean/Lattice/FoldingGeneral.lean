import GaussianLean.Lattice.FoldingCells

/-!
# The general folding lemma (`lem:foldgen`) and the folded densities on all of `ℝ^d` (`lem:fold`(1))

Conventions of `GaussianLean.Lattice.Folding`: frequencies in `Fin d → ℝ` with the sup norm `|·|_∞`, the closed cell
`C_h = {|ω|_∞ ≤ π/h}`, aliases `ω_q = ω + (2π/h) q`, foldings `g_h(ω) = ∑_q g(ω_q)`, envelopes
`w_γ(ω) = (1+|ω|_∞)^{-γ}` (`wEnv`).

* `dualLattice h = Λ_h^* = (2π/h) ℤ^d` and the **periodic envelope** `m_γ(ω) = (1 + dist(ω, Λ_h^*))^{-γ}` (`mEnv`);
  `infDist_dualLattice_eq`: `dist(ω, Λ_h^*) = |ω - (2π/h)p|_∞` whenever `ω - (2π/h)p ∈ C_h`; so `m_γ = w_γ` on `C_h`
  (`mEnv_eq_wEnv`), `m_γ` is periodic (`mEnv_periodic`) and `(1+|ξ|)^{-γ} m_γ(ω) ≤ m_γ(ω+ξ) ≤ (1+|ξ|)^γ m_γ(ω)`
  (`mEnv_shift`).
* `FoldAdmissible h a C_W W W^h`: the admissible pairs of the paper (Section `sec:tr-fold`), with `|q|_∞` in place of the
  Euclidean `|q|` (equivalent up to a factor `d^{a/2}` in `C_W`); `FoldAdmissible.mul` (products: constants multiply,
  exponents add), `foldAdmissible_wEnv` (`(w_γ, m_γ)` is admissible with exponent `0` and constant `1`).
* `foldgen`: **`lem:foldgen`**. If `c(1+|η|)^{-s} ≤ f ≤ C(1+|η|)^{-s}` (`s = 2b > d`), `(W, W^h)` is admissible with
  exponent `a`, `s - a > d`, and `‖g‖ ≤ W f` (`g` with values in any Banach space, so it covers gradients), then the
  folded series of `g` converges absolutely and `‖g_h‖ ≤ C' W^h f_h` on all of `ℝ^d`, `C' = foldGenConst` depending only
  on `c, C, s, a, C_W, d` (`f` need not be even here).
* `fold_one`, `fold_one_shift`: **`lem:fold`(1)**: `c m_s ≤ f_h ≤ C₁ m_s` on `ℝ^d`, and
  `(c/C₁)(1+|ξ|)^{-s} f_h(ω) ≤ f_h(ω+ξ) ≤ (C₁/c)(1+|ξ|)^s f_h(ω)`.
* `fold_two_value_global`, `fold_two_global`: **`lem:fold`(2)** on all of `ℝ^d` (the gradient claim off the lattice
  `Λ_h^*`, where the folded series is differentiable), from the cell versions `fold_two_value`, `fold_two` by periodicity.
* `fold_three_log_global`: the log-gradient claim of **`lem:fold`(3)** on `ℝ^d \ Λ_h^*`.
-/

namespace GaussianLean

open Real Finset

variable {d : ℕ}

/-! ## The dual lattice and the periodic envelope -/

/-- The dual lattice `Λ_h^* = (2π/h) ℤ^d`. -/
noncomputable def dualLattice (h : ℝ) : Set (Fin d → ℝ) := Set.range fun q : Fin d → ℤ => (2 * π / h) • intVec q

lemma intVec_sub (p q : Fin d → ℤ) : intVec (p - q) = intVec p - intVec q := by
  funext i; simp [intVec]

lemma intVec_neg (q : Fin d → ℤ) : intVec (-q) = -intVec q := by
  funext i; simp [intVec]

/-- On the cell, no alias is shorter: `|ω|_∞ ≤ |ω + (2π/h)q|_∞` for every `q`. -/
lemma norm_le_norm_alias {h : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ π / h) (q : Fin d → ℤ) :
    ‖ω‖ ≤ ‖ω + (2 * π / h) • intVec q‖ := by
  by_cases hq : q = 0
  · subst hq; simp
  · obtain ⟨h1, h2, h3⟩ := alias_norm_ge hh hω hq; linarith

/-- The distance to `Λ_h^*` is the norm of the cell representative. -/
theorem infDist_dualLattice_eq {h : ℝ} (hh : 0 < h) (ω : Fin d → ℝ) (p : Fin d → ℤ)
    (hp : ‖ω - (2 * π / h) • intVec p‖ ≤ π / h) :
    Metric.infDist ω (dualLattice h) = ‖ω - (2 * π / h) • intVec p‖ := by
  apply le_antisymm
  · have hmem : (2 * π / h) • intVec p ∈ dualLattice (d := d) h := ⟨p, rfl⟩
    have := Metric.infDist_le_dist_of_mem (x := ω) hmem
    rwa [dist_eq_norm] at this
  · have hne : (dualLattice (d := d) h).Nonempty := ⟨_, ⟨0, rfl⟩⟩
    refine (Metric.le_infDist hne).2 ?_
    rintro y ⟨q, rfl⟩
    rw [dist_eq_norm]
    have e : ω - (2 * π / h) • intVec q = (ω - (2 * π / h) • intVec p) + (2 * π / h) • intVec (p - q) := by
      rw [intVec_sub, smul_sub]; abel
    rw [e]; exact norm_le_norm_alias hh hp _

/-- The periodic envelope `m_γ(ω) = (1 + dist(ω, Λ_h^*))^{-γ}`. -/
noncomputable def mEnv (h γ : ℝ) (ω : Fin d → ℝ) : ℝ :=
  (1 + Metric.infDist ω (dualLattice h)) ^ (-γ)

lemma mEnv_nonneg (h γ : ℝ) (ω : Fin d → ℝ) : 0 ≤ mEnv h γ ω :=
  rpow_nonneg (by have := Metric.infDist_nonneg (x := ω) (s := dualLattice h); linarith) _

lemma mEnv_pos (h γ : ℝ) (ω : Fin d → ℝ) : 0 < mEnv h γ ω :=
  rpow_pos_of_pos (by have := Metric.infDist_nonneg (x := ω) (s := dualLattice h); linarith) _

/-- `m_γ ≤ 1` for `γ ≥ 0` (round-26 merge: one copy, was in `MLEJets/GridEnvelopes` and `Lattice/FoldingEuclid`). -/
lemma mEnv_le_one {h γ : ℝ} (hγ : 0 ≤ γ) (ω : Fin d → ℝ) : mEnv h γ ω ≤ 1 := by
  unfold mEnv
  exact rpow_le_one_of_one_le_of_nonpos
    (by have := Metric.infDist_nonneg (x := ω) (s := dualLattice (d := d) h); linarith) (by linarith)

/-- `m_γ(ω) = w_γ(ω - (2π/h)p)` for the cell representative. -/
lemma mEnv_eq_wEnv_rep {h γ : ℝ} (hh : 0 < h) (ω : Fin d → ℝ) (p : Fin d → ℤ)
    (hp : ‖ω - (2 * π / h) • intVec p‖ ≤ π / h) : mEnv h γ ω = wEnv γ (ω - (2 * π / h) • intVec p) := by
  unfold mEnv wEnv; rw [infDist_dualLattice_eq hh ω p hp]

/-- On the cell `m_γ = w_γ`. -/
lemma mEnv_eq_wEnv {h γ : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ π / h) : mEnv h γ ω = wEnv γ ω := by
  have := mEnv_eq_wEnv_rep (γ := γ) hh ω 0 (by simpa using hω)
  simpa using this

/-- `m_γ` is `Λ_h^*`-periodic. -/
lemma mEnv_periodic {h γ : ℝ} (hh : 0 < h) (ω : Fin d → ℝ) (q : Fin d → ℤ) :
    mEnv h γ (ω + (2 * π / h) • intVec q) = mEnv h γ ω := by
  obtain ⟨p, hp⟩ := exists_rep_cell hh ω
  have hp' : ‖ω + (2 * π / h) • intVec q - (2 * π / h) • intVec (p + q)‖ ≤ π / h := by
    have e : ω + (2 * π / h) • intVec q - (2 * π / h) • intVec (p + q) = ω - (2 * π / h) • intVec p := by
      rw [show p + q = q + p from add_comm p q, intVec_add, smul_add]; abel
    rwa [e]
  rw [mEnv_eq_wEnv_rep hh _ _ hp', mEnv_eq_wEnv_rep hh _ _ hp]
  congr 1
  rw [show p + q = q + p from add_comm p q, intVec_add, smul_add]; abel

/-- `m_γ` changes by at most `(1+|ξ|)^{±γ}` under a shift by `ξ` (`γ ≥ 0`; the distance is `1`-Lipschitz). -/
theorem mEnv_shift {h γ : ℝ} (hγ : 0 ≤ γ) (ω ξ : Fin d → ℝ) :
    (1 + ‖ξ‖) ^ (-γ) * mEnv h γ ω ≤ mEnv h γ (ω + ξ) ∧ mEnv h γ (ω + ξ) ≤ (1 + ‖ξ‖) ^ γ * mEnv h γ ω := by
  unfold mEnv
  set D1 := Metric.infDist ω (dualLattice (d := d) h)
  set D2 := Metric.infDist (ω + ξ) (dualLattice (d := d) h)
  have hD1 : 0 ≤ D1 := Metric.infDist_nonneg
  have hD2 : 0 ≤ D2 := Metric.infDist_nonneg
  have hξ := norm_nonneg ξ
  have l1 : D2 ≤ D1 + ‖ξ‖ := by
    have := Metric.infDist_le_infDist_add_dist (s := dualLattice (d := d) h) (x := ω + ξ) (y := ω)
    rwa [dist_eq_norm, add_sub_cancel_left] at this
  have l2 : D1 ≤ D2 + ‖ξ‖ := by
    have := Metric.infDist_le_infDist_add_dist (s := dualLattice (d := d) h) (x := ω) (y := ω + ξ)
    rwa [dist_eq_norm, sub_add_cancel_left, norm_neg] at this
  have u1 : 1 + D2 ≤ (1 + ‖ξ‖) * (1 + D1) := by nlinarith [mul_nonneg hξ hD1]
  have u2 : 1 + D1 ≤ (1 + ‖ξ‖) * (1 + D2) := by nlinarith [mul_nonneg hξ hD2]
  have hX : 0 < 1 + ‖ξ‖ := by positivity
  constructor
  · rw [← mul_rpow hX.le (by positivity)]
    exact rpow_le_rpow_of_nonpos (by positivity) u1 (by linarith)
  · have k : (1 + ‖ξ‖) ^ (-γ) * (1 + D2) ^ (-γ) ≤ (1 + D1) ^ (-γ) := by
      rw [← mul_rpow hX.le (by positivity)]
      exact rpow_le_rpow_of_nonpos (by positivity) u2 (by linarith)
    have e : (1 + D2) ^ (-γ) = (1 + ‖ξ‖) ^ γ * ((1 + ‖ξ‖) ^ (-γ) * (1 + D2) ^ (-γ)) := by
      rw [← mul_assoc, ← rpow_add hX, add_neg_cancel, rpow_zero, one_mul]
    rw [e]; exact mul_le_mul_of_nonneg_left k (rpow_nonneg hX.le _)


/-! ## Admissible pairs -/

/-- **Admissible pair** `(W, W^h)` with exponent `a` and constant `C_W` (Section `sec:tr-fold`): `W, W^h ≥ 0`, `W^h`
periodic, and for `ω ∈ C_h`, `q ≠ 0`: `W(ω) ≤ C_W W^h(ω)` and `W(ω + 2πq/h) ≤ C_W (2+|q|_∞)^a W^h(ω)`. -/
structure FoldAdmissible (h a CW : ℝ) (W Wh : (Fin d → ℝ) → ℝ) : Prop where
  W_nonneg : ∀ ω, 0 ≤ W ω
  Wh_nonneg : ∀ ω, 0 ≤ Wh ω
  periodic : ∀ ω (q : Fin d → ℤ), Wh (ω + (2 * π / h) • intVec q) = Wh ω
  cell : ∀ ω, ‖ω‖ ≤ π / h → W ω ≤ CW * Wh ω
  aliasBound : ∀ ω, ‖ω‖ ≤ π / h → ∀ q : Fin d → ℤ, q ≠ 0 →
    W (ω + (2 * π / h) • intVec q) ≤ CW * (2 + ‖intVec q‖) ^ a * Wh ω

/-- **Products of admissible pairs are admissible** (constants multiply, exponents add). -/
theorem FoldAdmissible.mul {h a₁ a₂ C₁ C₂ : ℝ} {W₁ W₁h W₂ W₂h : (Fin d → ℝ) → ℝ}
    (h₁ : FoldAdmissible h a₁ C₁ W₁ W₁h) (h₂ : FoldAdmissible h a₂ C₂ W₂ W₂h) :
    FoldAdmissible h (a₁ + a₂) (C₁ * C₂) (W₁ * W₂) (W₁h * W₂h) where
  W_nonneg ω := mul_nonneg (h₁.W_nonneg ω) (h₂.W_nonneg ω)
  Wh_nonneg ω := mul_nonneg (h₁.Wh_nonneg ω) (h₂.Wh_nonneg ω)
  periodic ω q := by simp only [Pi.mul_apply, h₁.periodic, h₂.periodic]
  cell ω hω := by
    simp only [Pi.mul_apply]
    calc W₁ ω * W₂ ω ≤ (C₁ * W₁h ω) * (C₂ * W₂h ω) :=
          mul_le_mul (h₁.cell ω hω) (h₂.cell ω hω) (h₂.W_nonneg ω) ((h₁.W_nonneg ω).trans (h₁.cell ω hω))
      _ = C₁ * C₂ * (W₁h ω * W₂h ω) := by ring
  aliasBound ω hω q hq := by
    simp only [Pi.mul_apply]
    have hb : 0 < 2 + ‖intVec q‖ := by positivity
    calc W₁ (ω + (2 * π / h) • intVec q) * W₂ (ω + (2 * π / h) • intVec q)
        ≤ (C₁ * (2 + ‖intVec q‖) ^ a₁ * W₁h ω) * (C₂ * (2 + ‖intVec q‖) ^ a₂ * W₂h ω) :=
          mul_le_mul (h₁.aliasBound ω hω q hq) (h₂.aliasBound ω hω q hq) (h₂.W_nonneg _)
            ((h₁.W_nonneg _).trans (h₁.aliasBound ω hω q hq))
      _ = C₁ * C₂ * (2 + ‖intVec q‖) ^ (a₁ + a₂) * (W₁h ω * W₂h ω) := by
          rw [rpow_add hb]; ring

/-- **`lem:foldgen`, first claim**: `(w_γ, m_γ)`, `γ ≥ 0`, is admissible with exponent `0` and constant `1`. -/
theorem foldAdmissible_wEnv {h γ : ℝ} (hh : 0 < h) (hγ : 0 ≤ γ) :
    FoldAdmissible (d := d) h 0 1 (wEnv γ) (mEnv h γ) where
  W_nonneg := wEnv_nonneg γ
  Wh_nonneg := mEnv_nonneg h γ
  periodic ω q := mEnv_periodic hh ω q
  cell ω hω := by rw [mEnv_eq_wEnv hh hω, one_mul]
  aliasBound ω hω q _ := by rw [rpow_zero, mul_one, one_mul, mEnv_eq_wEnv hh hω]; exact wEnv_alias_le hγ hh hω q

/-- A constant multiple of an admissible pair is admissible. -/
theorem FoldAdmissible.const_mul {h a CW A : ℝ} {W Wh : (Fin d → ℝ) → ℝ} (hA : 0 ≤ A)
    (hW : FoldAdmissible h a CW W Wh) : FoldAdmissible h a CW (fun ω => A * W ω) (fun ω => A * Wh ω) where
  W_nonneg ω := mul_nonneg hA (hW.W_nonneg ω)
  Wh_nonneg ω := mul_nonneg hA (hW.Wh_nonneg ω)
  periodic ω q := by simp only [hW.periodic]
  cell ω hω := by
    calc A * W ω ≤ A * (CW * Wh ω) := mul_le_mul_of_nonneg_left (hW.cell ω hω) hA
      _ = CW * (A * Wh ω) := by ring
  aliasBound ω hω q hq := by
    calc A * W (ω + (2 * π / h) • intVec q) ≤ A * (CW * (2 + ‖intVec q‖) ^ a * Wh ω) :=
          mul_le_mul_of_nonneg_left (hW.aliasBound ω hω q hq) hA
      _ = CW * (2 + ‖intVec q‖) ^ a * (A * Wh ω) := by ring

/-! ## The general folding lemma -/

/-- The constant of `lem:foldgen`: `C' = C_W (1 + C π^{-s} (1+π)^s 3^a S_{s-a} / c)`, `S_r = ∑_q |q|_∞^{-r}`. -/
noncomputable def foldGenConst (c C s a CW : ℝ) (d : ℕ) : ℝ :=
  CW * (1 + C * π ^ (-s) * (1 + π) ^ s * 3 ^ a * (∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(s - a))) / c)

/-- Periodicity of a Banach-valued folded series. -/
lemma tsum_alias_periodic {E : Type*} [AddCommGroup E] [TopologicalSpace E] (g : (Fin d → ℝ) → E) (h : ℝ)
    (ω : Fin d → ℝ) (p : Fin d → ℤ) :
    ∑' q : Fin d → ℤ, g (ω + (2 * π / h) • intVec p + (2 * π / h) • intVec q) =
      ∑' q : Fin d → ℤ, g (ω + (2 * π / h) • intVec q) := by
  have : ∀ q : Fin d → ℤ, ω + (2 * π / h) • intVec p + (2 * π / h) • intVec q =
      ω + (2 * π / h) • intVec (q + p) := by
    intro q; rw [intVec_add, smul_add]; abel
  simp_rw [this]
  exact (Equiv.addRight p).tsum_eq (fun q => g (ω + (2 * π / h) • intVec q))

lemma summable_alias_periodic {E : Type*} [SeminormedAddCommGroup E] (g : (Fin d → ℝ) → E) (h : ℝ)
    (ω : Fin d → ℝ) (p : Fin d → ℤ) :
    Summable (fun q : Fin d → ℤ => ‖g (ω + (2 * π / h) • intVec p + (2 * π / h) • intVec q)‖) ↔
      Summable (fun q : Fin d → ℤ => ‖g (ω + (2 * π / h) • intVec q)‖) := by
  have : ∀ q : Fin d → ℤ, ω + (2 * π / h) • intVec p + (2 * π / h) • intVec q =
      ω + (2 * π / h) • intVec (q + p) := by
    intro q; rw [intVec_add, smul_add]; abel
  simp_rw [this]
  exact (Equiv.addRight p).summable_iff (f := fun q => ‖g (ω + (2 * π / h) • intVec q)‖)

/-- **`lem:foldgen`, on the cell.** -/
theorem foldgen_cell {E : Type*} [NormedAddCommGroup E] {g : (Fin d → ℝ) → E}
    {f W Wh : (Fin d → ℝ) → ℝ} {c C s a CW h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (ha : 0 ≤ a) (has : (d : ℝ) < s - a) (hh : 0 < h) (hh1 : h ≤ 1)
    (hW : FoldAdmissible h a CW W Wh) (hg : ∀ η, ‖g η‖ ≤ W η * f η) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ π / h) :
    Summable (fun q : Fin d → ℤ => ‖g (ω + (2 * π / h) • intVec q)‖) ∧
    ∑' q : Fin d → ℤ, ‖g (ω + (2 * π / h) • intVec q)‖ ≤ foldGenConst c C s a CW d * Wh ω * foldSum h f ω := by
  have hs : (d : ℝ) < s := by linarith
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  have hC : 0 ≤ C := by have := (hf0 0).trans (hhi 0); simp at this; linarith
  have hWh := hW.Wh_nonneg ω
  have hP : 0 ≤ CW * Wh ω := (hW.W_nonneg ω).trans (hW.cell ω hω)
  set P := CW * Wh ω
  set K0 := C * π ^ (-s) * h ^ s
  have hK0 : 0 ≤ K0 := by positivity
  set S := ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(s - a))
  have hSs := summable_norm_intVec_rpow has
  have hS0 : 0 ≤ S := tsum_nonneg fun q => rpow_nonneg (norm_nonneg _) _
  set b : (Fin d → ℤ) → ℝ := fun q => P * ((if q = 0 then f ω else 0) + 3 ^ a * K0 * ‖intVec q‖ ^ (-(s - a)))
  have hind : Summable fun q : Fin d → ℤ => (if q = 0 then f ω else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun q hq => by simp at hq; simp [hq]
  have hbs : Summable b := (hind.add (hSs.mul_left _)).mul_left _
  have hterm : ∀ q : Fin d → ℤ, ‖g (ω + (2 * π / h) • intVec q)‖ ≤ b q := by
    intro q
    by_cases hq : q = 0
    · subst hq
      simp only [intVec_zero, smul_zero, add_zero, ite_true, b]
      have h0 : (0 : ℝ) ≤ 3 ^ a * K0 * ‖intVec (0 : Fin d → ℤ)‖ ^ (-(s - a)) := by positivity
      calc ‖g ω‖ ≤ W ω * f ω := hg ω
        _ ≤ P * f ω := mul_le_mul_of_nonneg_right (hW.cell ω hω) (hf0 ω)
        _ ≤ P * (f ω + 3 ^ a * K0 * ‖intVec (0 : Fin d → ℤ)‖ ^ (-(s - a))) := by gcongr; linarith
    · simp only [hq, ite_false, zero_add, b]
      obtain ⟨ha1, -, -⟩ := alias_norm_ge hh hω hq
      have hq1 := one_le_norm_intVec hq
      have hqpos : 0 < ‖intVec q‖ := by linarith
      have hgq : f (ω + (2 * π / h) • intVec q) ≤ K0 * ‖intVec q‖ ^ (-s) := by
        have hpos : 0 < ‖intVec q‖ * (π / h) := by have := div_pos pi_pos hh; positivity
        have h2 : ‖intVec q‖ * (π / h) ≤ (2 * ‖intVec q‖ - 1) * (π / h) := by
          have := div_pos pi_pos hh; nlinarith
        calc f _ ≤ C * (1 + ‖ω + (2 * π / h) • intVec q‖) ^ (-s) := hhi _
          _ ≤ C * (‖intVec q‖ * (π / h)) ^ (-s) := by
              refine mul_le_mul_of_nonneg_left ?_ hC
              exact rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)
          _ = K0 * ‖intVec q‖ ^ (-s) := by
              simp only [K0]
              rw [mul_rpow (by positivity) (by positivity), div_rpow pi_pos.le hh.le, rpow_neg hh.le]
              field_simp
      have h3 : (2 + ‖intVec q‖) ^ a ≤ 3 ^ a * ‖intVec q‖ ^ a := by
        rw [← mul_rpow (by norm_num) hqpos.le]; exact rpow_le_rpow (by positivity) (by linarith) ha
      have hfq := hf0 (ω + (2 * π / h) • intVec q)
      have hWq := hW.aliasBound ω hω q hq
      have e : P * (3 ^ a * K0 * ‖intVec q‖ ^ (-(s - a))) =
          P * (3 ^ a * ‖intVec q‖ ^ a) * (K0 * ‖intVec q‖ ^ (-s)) := by
        rw [show -(s - a) = a + -s by ring, rpow_add hqpos]; ring
      rw [e]
      calc ‖g (ω + (2 * π / h) • intVec q)‖ ≤ W (ω + (2 * π / h) • intVec q) * f (ω + (2 * π / h) • intVec q) :=
            hg _
        _ ≤ (CW * (2 + ‖intVec q‖) ^ a * Wh ω) * f (ω + (2 * π / h) • intVec q) :=
            mul_le_mul_of_nonneg_right hWq hfq
        _ = P * (2 + ‖intVec q‖) ^ a * f (ω + (2 * π / h) • intVec q) := by simp only [P]; ring
        _ ≤ P * (3 ^ a * ‖intVec q‖ ^ a) * (K0 * ‖intVec q‖ ^ (-s)) := by
            have := rpow_nonneg (by positivity : (0:ℝ) ≤ 2 + ‖intVec q‖) a
            gcongr
  have hsum : Summable (fun q : Fin d → ℤ => ‖g (ω + (2 * π / h) • intVec q)‖) :=
    Summable.of_nonneg_of_le (fun q => norm_nonneg _) hterm hbs
  refine ⟨hsum, ?_⟩
  -- `f(ω) ≤ f_h(ω)`
  have hfs : Summable fun q : Fin d → ℤ => f (ω + (2 * π / h) • intVec q) :=
    Summable.of_nonneg_of_le (fun q => hf0 _) (le_foldMajorant_all hs0 hC hh hhi hω) (summable_foldMajorant hs)
  have hfh : f ω ≤ foldSum h f ω := by
    have := hfs.le_tsum 0 (fun q _ => hf0 _)
    simpa [foldSum] using this
  -- `h^s ≤ (1+π)^s f(ω)/c`
  have hhs : h ^ s ≤ (1 + π) ^ s * (1 + ‖ω‖) ^ (-s) := by
    have h1 : h * (1 + ‖ω‖) ≤ 1 + π := by
      have : h * ‖ω‖ ≤ π := by rw [le_div_iff₀ hh] at hω; linarith
      nlinarith
    have h2 : 0 < 1 + ‖ω‖ := by positivity
    rw [rpow_neg h2.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos h2 _), ← mul_rpow hh.le h2.le]
    exact rpow_le_rpow (by positivity) h1 hs0.le
  have hwf : (1 + ‖ω‖) ^ (-s) ≤ f ω / c := by rw [le_div_iff₀ hc, mul_comm]; exact hlo ω
  have hK0le : K0 ≤ C * π ^ (-s) * (1 + π) ^ s * (f ω / c) := by
    simp only [K0]
    calc C * π ^ (-s) * h ^ s ≤ C * π ^ (-s) * ((1 + π) ^ s * (1 + ‖ω‖) ^ (-s)) := by gcongr
      _ ≤ C * π ^ (-s) * ((1 + π) ^ s * (f ω / c)) := by gcongr
      _ = _ := by ring
  have hQ : 0 ≤ C * π ^ (-s) * (1 + π) ^ s * 3 ^ a * S / c := by positivity
  calc ∑' q : Fin d → ℤ, ‖g (ω + (2 * π / h) • intVec q)‖ ≤ ∑' q, b q := hsum.tsum_le_tsum hterm hbs
    _ = P * (f ω + 3 ^ a * K0 * S) := by
        simp only [b]
        rw [tsum_mul_left, hind.tsum_add (hSs.mul_left _), tsum_mul_left, tsum_ite_eq]
    _ ≤ P * (f ω + 3 ^ a * (C * π ^ (-s) * (1 + π) ^ s * (f ω / c)) * S) := by gcongr
    _ = P * (1 + C * π ^ (-s) * (1 + π) ^ s * 3 ^ a * S / c) * f ω := by ring
    _ ≤ P * (1 + C * π ^ (-s) * (1 + π) ^ s * 3 ^ a * S / c) * foldSum h f ω := by gcongr
    _ = foldGenConst c C s a CW d * Wh ω * foldSum h f ω := by simp only [foldGenConst, P, S]; ring

/-- **`lem:foldgen`**: let `c(1+|η|_∞)^{-s} ≤ f(η) ≤ C(1+|η|_∞)^{-s}` (`c > 0`; `s = 2b`), `0 < h ≤ 1`, `(W, W^h)`
admissible with exponent `a ≥ 0`, `s - a > d`, and `‖g‖ ≤ W f`, `g` with values in a Banach space. Then at every
`ω ∈ ℝ^d` the folded series `g_h(ω) = ∑_q g(ω_q)` converges absolutely and
`‖g_h(ω)‖ ≤ C' W^h(ω) f_h(ω)`, `C' = foldGenConst c C s a C_W d` (depending only on `c, C, s, a, C_W, d`). -/
theorem foldgen {E : Type*} [NormedAddCommGroup E] {g : (Fin d → ℝ) → E}
    {f W Wh : (Fin d → ℝ) → ℝ} {c C s a CW h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (ha : 0 ≤ a) (has : (d : ℝ) < s - a) (hh : 0 < h) (hh1 : h ≤ 1)
    (hW : FoldAdmissible h a CW W Wh) (hg : ∀ η, ‖g η‖ ≤ W η * f η) (ω : Fin d → ℝ) :
    Summable (fun q : Fin d → ℤ => ‖g (ω + (2 * π / h) • intVec q)‖) ∧
    ‖∑' q : Fin d → ℤ, g (ω + (2 * π / h) • intVec q)‖ ≤ foldGenConst c C s a CW d * Wh ω * foldSum h f ω := by
  obtain ⟨p, hp⟩ := exists_rep_cell hh ω
  set ω' := ω - (2 * π / h) • intVec p
  have e : ω = ω' + (2 * π / h) • intVec p := by simp [ω']
  obtain ⟨hs', hle⟩ := foldgen_cell hc hlo hhi ha has hh hh1 hW hg hp
  have hsum : Summable (fun q : Fin d → ℤ => ‖g (ω + (2 * π / h) • intVec q)‖) := by
    rw [e]; exact (summable_alias_periodic g h ω' p).2 hs'
  refine ⟨hsum, ?_⟩
  rw [e, tsum_alias_periodic g h ω' p, hW.periodic, foldSum_periodic]
  exact (norm_tsum_le_tsum_norm hs').trans hle


/-! ## `lem:fold` on all of `ℝ^d` -/

/-- The constant `C₁ = C + C π^{-s} (1+π)^s S_s` of `lem:fold`(1). -/
noncomputable def foldOneConst (C s : ℝ) (d : ℕ) : ℝ :=
  C + C * π ^ (-s) * (1 + π) ^ s * ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s)

/-- **`lem:fold`(1), two-sided bound**: if `c(1+|η|_∞)^{-s} ≤ f(η) ≤ C(1+|η|_∞)^{-s}`, `s > d`, `0 < h ≤ 1`, then
`c m_s ≤ f_h ≤ C₁ m_s` on all of `ℝ^d`, `C₁ = foldOneConst C s d` (independent of `h`). -/
theorem fold_one {f : (Fin d → ℝ) → ℝ} {c C s h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hs : (d : ℝ) < s) (hh : 0 < h) (hh1 : h ≤ 1) (ω : Fin d → ℝ) :
    c * mEnv h s ω ≤ foldSum h f ω ∧ foldSum h f ω ≤ foldOneConst C s d * mEnv h s ω := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  have hC : 0 ≤ C := by have := (hf0 0).trans (hhi 0); simp at this; linarith
  obtain ⟨p, hp⟩ := exists_rep_cell hh ω
  set ω' := ω - (2 * π / h) • intVec p
  have e : ω = ω' + (2 * π / h) • intVec p := by simp [ω']
  have hm : mEnv h s ω = wEnv s ω' := mEnv_eq_wEnv_rep hh ω p hp
  have hF : foldSum h f ω = foldSum h f ω' := by rw [e, foldSum_periodic]
  rw [hm, hF]
  have hfs : Summable fun q : Fin d → ℤ => f (ω' + (2 * π / h) • intVec q) :=
    Summable.of_nonneg_of_le (fun q => hf0 _) (le_foldMajorant_all hs0 hC hh hhi hp) (summable_foldMajorant hs)
  have hsplit := hfs.tsum_eq_add_tsum_ite 0
  simp only [intVec_zero, smul_zero, add_zero] at hsplit
  obtain ⟨-, htail⟩ := fold_tail_le hf0 hhi hs hh hh1 hp
  have htail0 : 0 ≤ ∑' q : Fin d → ℤ, (if q = 0 then 0 else f (ω' + (2 * π / h) • intVec q)) :=
    tsum_nonneg fun q => by split_ifs <;> simp [hf0]
  unfold foldSum wEnv
  rw [hsplit]
  constructor
  · linarith [hlo ω']
  · have := hhi ω'
    unfold foldOneConst; nlinarith

/-- **`lem:fold`(1), comparison**: under the hypotheses of `fold_one`, with `C₁ = foldOneConst C s d`,
`(c/C₁)(1+|ξ|)^{-s} f_h(ω) ≤ f_h(ω+ξ) ≤ (C₁/c)(1+|ξ|)^s f_h(ω)` for all `ω, ξ`. -/
theorem fold_one_shift {f : (Fin d → ℝ) → ℝ} {c C s h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hs : (d : ℝ) < s) (hh : 0 < h) (hh1 : h ≤ 1) (ω ξ : Fin d → ℝ) :
    c / foldOneConst C s d * (1 + ‖ξ‖) ^ (-s) * foldSum h f ω ≤ foldSum h f (ω + ξ) ∧
    foldSum h f (ω + ξ) ≤ foldOneConst C s d / c * (1 + ‖ξ‖) ^ s * foldSum h f ω := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  obtain ⟨l1, u1⟩ := fold_one hc hlo hhi hs hh hh1 ω
  obtain ⟨l2, u2⟩ := fold_one hc hlo hhi hs hh hh1 (ω + ξ)
  obtain ⟨m1, m2⟩ := mEnv_shift (h := h) hs0.le ω ξ
  set K := foldOneConst C s d
  have hcC : c ≤ C := by
    have := (hlo 0).trans (hhi 0); simp at this; linarith
  have hK : 0 < K := by
    unfold K foldOneConst
    have : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s) := tsum_nonneg fun q => rpow_nonneg (norm_nonneg _) _
    have := pi_pos
    have : 0 ≤ C * π ^ (-s) * (1 + π) ^ s * ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s) := by
      have : 0 ≤ C := by linarith
      positivity
    linarith
  have hX : 0 < 1 + ‖ξ‖ := by positivity
  have hm := mEnv_nonneg h s ω
  constructor
  · calc c / K * (1 + ‖ξ‖) ^ (-s) * foldSum h f ω ≤ c / K * (1 + ‖ξ‖) ^ (-s) * (K * mEnv h s ω) := by
          gcongr
      _ = c * ((1 + ‖ξ‖) ^ (-s) * mEnv h s ω) := by field_simp
      _ ≤ c * mEnv h s (ω + ξ) := by gcongr
      _ ≤ foldSum h f (ω + ξ) := l2
  · calc foldSum h f (ω + ξ) ≤ K * mEnv h s (ω + ξ) := u2
      _ ≤ K * ((1 + ‖ξ‖) ^ s * mEnv h s ω) := by gcongr
      _ = K / c * (1 + ‖ξ‖) ^ s * (c * mEnv h s ω) := by field_simp
      _ ≤ K / c * (1 + ‖ξ‖) ^ s * foldSum h f ω := by gcongr

/-- Points off the dual lattice have a nonzero cell representative. -/
lemma rep_ne_zero_of_not_mem {h : ℝ} {ω : Fin d → ℝ} (hω : ω ∉ dualLattice h) (p : Fin d → ℤ) :
    ω - (2 * π / h) • intVec p ≠ 0 := by
  intro h0; exact hω ⟨p, (sub_eq_zero.1 h0).symm⟩

/-- **`lem:fold`(2) on `ℝ^d`**: under the hypotheses of `fold_two` (`g` differentiable off the origin,
`|g| ≤ A w_γ f`, `‖g'‖ ≤ A w_γ w_1 f`, `0 ≤ f ≤ C(1+|η|_∞)^{-s}`, `s > d`), at every `ω ∉ Λ_h^*`: `g_h` is
differentiable with the termwise derivative, `|g_h(ω)| ≤ A m_γ(ω) f_h(ω)` and `|∇g_h(ω)| ≤ A m_γ(ω) m_1(ω) f_h(ω)`. -/
theorem fold_two_global {g f : (Fin d → ℝ) → ℝ} {g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A γ C s h : ℝ}
    (hs : (d : ℝ) < s) (hγ : 0 ≤ γ) (hh : 0 < h) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hf0 : ∀ η, 0 ≤ f η) (hfC : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hg : ∀ η, η ≠ 0 → HasFDerivAt g (g' η) η)
    (hgf : ∀ η, |g η| ≤ A * wEnv γ η * f η)
    (hg'f : ∀ η, η ≠ 0 → ‖g' η‖ ≤ A * wEnv γ η * wEnv 1 η * f η)
    {ω : Fin d → ℝ} (hω : ω ∉ dualLattice h) :
    HasFDerivAt (foldSum h g) (∑' q : Fin d → ℤ, g' (ω + (2 * π / h) • intVec q)) ω ∧
    |foldSum h g ω| ≤ A * mEnv h γ ω * foldSum h f ω ∧
    ‖∑' q : Fin d → ℤ, g' (ω + (2 * π / h) • intVec q)‖ ≤ A * mEnv h γ ω * mEnv h 1 ω * foldSum h f ω := by
  obtain ⟨p, hp⟩ := exists_rep_cell hh ω
  set P := (2 * π / h) • intVec p
  set ω' := ω - P
  have e : ω = ω' + P := by simp [ω']
  obtain ⟨hd, hv, hgr⟩ := fold_two hs hγ hh hA hC hf0 hfC hg hgf hg'f hp (rep_ne_zero_of_not_mem hω p)
  have hT : (∑' q : Fin d → ℤ, g' (ω + (2 * π / h) • intVec q)) =
      ∑' q : Fin d → ℤ, g' (ω' + (2 * π / h) • intVec q) := by
    rw [e]; exact tsum_alias_periodic g' h ω' p
  rw [hT, mEnv_eq_wEnv_rep hh ω p hp, mEnv_eq_wEnv_rep hh ω p hp]
  have hF : foldSum h g = fun x => foldSum h g (x + -P) := by
    funext x
    have := foldSum_periodic h g (x + -P) p
    rw [show x + -P + (2 * π / h) • intVec p = x by simp [P]] at this
    exact this
  have hfω : foldSum h f ω = foldSum h f ω' := by rw [e, foldSum_periodic]
  have hgω : foldSum h g ω = foldSum h g ω' := by rw [e, foldSum_periodic]
  refine ⟨?_, ?_, ?_⟩
  · rw [hF]; refine (hasFDerivAt_comp_add_right (-P)).2 ?_
    simpa [ω', sub_eq_add_neg] using hd
  · rw [hgω, hfω]; exact hv
  · rw [hfω]; exact hgr

/-- **`lem:fold`(3), log-gradient, on `ℝ^d \ Λ_h^*`**: if `c(1+|η|_∞)^{-s} ≤ f ≤ C(1+|η|_∞)^{-s}` (`s > d`,
`0 < h ≤ 1`), `f` is differentiable off the origin with `‖f'‖ ≤ A w_1 f`, then `log f_h` is differentiable at every
`ω ∉ Λ_h^*` with derivative of norm `≤ max(A,1) m_1(ω)`. -/
theorem fold_three_log_global {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s h : ℝ}
    (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hs : (d : ℝ) < s) (hh : 0 < h) (hh1 : h ≤ 1) (hA : 0 ≤ A)
    (hf : ∀ η, η ≠ 0 → HasFDerivAt f (f' η) η) (hf' : ∀ η, η ≠ 0 → ‖f' η‖ ≤ A * wEnv 1 η * f η)
    {ω : Fin d → ℝ} (hω : ω ∉ dualLattice h) :
    ∃ L : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => Real.log (foldSum h f y)) L ω ∧
      ‖L‖ ≤ max A 1 * mEnv h 1 ω := by
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  have hC : 0 ≤ C := by have := (hf0 0).trans (hhi 0); simp at this; linarith
  have hw0 : ∀ η : Fin d → ℝ, wEnv 0 η = 1 := fun η => by simp [wEnv]
  set A' := max A 1
  have hA' : 0 ≤ A' := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨hd, -, hgr⟩ := fold_two_global (γ := 0) (A := A') hs le_rfl hh hA' hC hf0 hhi hf
    (fun η => by
      rw [hw0, mul_one, abs_of_nonneg (hf0 η)]
      exact le_mul_of_one_le_left (hf0 η) (le_max_right _ _))
    (fun η hη => by
      rw [hw0, mul_one]
      exact (hf' η hη).trans (by
        have := wEnv_nonneg 1 η; have := hf0 η
        gcongr; exact le_max_left _ _)) hω
  obtain ⟨l1, -⟩ := fold_one hc hlo hhi hs hh hh1 ω
  have hpos : 0 < foldSum h f ω := lt_of_lt_of_le (mul_pos hc (mEnv_pos h s ω)) l1
  have hm0 : mEnv h 0 ω = 1 := by simp [mEnv]
  rw [hm0, mul_one] at hgr
  obtain ⟨hlog, hnorm⟩ := fold_three_log hd hpos (B := A' * mEnv h 1 ω) (by linarith [hgr])
  exact ⟨_, hlog, hnorm⟩


/-- **`lem:fold`(3), folded scores, on `ℝ^d \ Λ_h^*`**: let `f` be as in `fold_three_log_global`
(`c(1+|η|)^{-s} ≤ f ≤ C(1+|η|)^{-s}`, `‖f'‖ ≤ B w_1 f`) and `g` (in the paper `∂_j f_θ`) differentiable off the origin
with `|g| ≤ A w_γ f`, `‖g'‖ ≤ A w_γ w_1 f`. Then `s_h = g_h / f_h` satisfies `|s_h| ≤ A m_γ` and is differentiable at
every `ω ∉ Λ_h^*` with derivative of norm `≤ A m_γ m_1 + A m_γ max(B,1) m_1`. -/
theorem fold_three_score_global {f g : (Fin d → ℝ) → ℝ} {f' g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {A B γ c C s h : ℝ} (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s) (hh : 0 < h) (hh1 : h ≤ 1) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hf : ∀ η, η ≠ 0 → HasFDerivAt f (f' η) η) (hf' : ∀ η, η ≠ 0 → ‖f' η‖ ≤ B * wEnv 1 η * f η)
    (hg : ∀ η, η ≠ 0 → HasFDerivAt g (g' η) η) (hgf : ∀ η, |g η| ≤ A * wEnv γ η * f η)
    (hg'f : ∀ η, η ≠ 0 → ‖g' η‖ ≤ A * wEnv γ η * wEnv 1 η * f η)
    {ω : Fin d → ℝ} (hω : ω ∉ dualLattice h) :
    |foldSum h g ω / foldSum h f ω| ≤ A * mEnv h γ ω ∧
    ∃ L : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => foldSum h g y / foldSum h f y) L ω ∧
      ‖L‖ ≤ A * mEnv h γ ω * mEnv h 1 ω + A * mEnv h γ ω * (max B 1 * mEnv h 1 ω) := by
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  have hC : 0 ≤ C := by have := (hf0 0).trans (hhi 0); simp at this; linarith
  have hw0 : ∀ η : Fin d → ℝ, wEnv 0 η = 1 := fun η => by simp [wEnv]
  set B' := max B 1
  have hB' : 0 ≤ B' := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨hdf, -, hgrf⟩ := fold_two_global (γ := 0) (A := B') hs le_rfl hh hB' hC hf0 hhi hf
    (fun η => by
      rw [hw0, mul_one, abs_of_nonneg (hf0 η)]
      exact le_mul_of_one_le_left (hf0 η) (le_max_right _ _))
    (fun η hη => by
      rw [hw0, mul_one]
      exact (hf' η hη).trans (by
        have := wEnv_nonneg 1 η; have := hf0 η
        gcongr; exact le_max_left _ _)) hω
  obtain ⟨hdg, hvg, hgrg⟩ := fold_two_global hs hγ hh hA hC hf0 hhi hg hgf hg'f hω
  obtain ⟨l1, -⟩ := fold_one hc hlo hhi hs hh hh1 ω
  have hpos : 0 < foldSum h f ω := lt_of_lt_of_le (mul_pos hc (mEnv_pos h s ω)) l1
  have hm0 : mEnv h 0 ω = 1 := by simp [mEnv]
  rw [hm0, mul_one] at hgrf
  have hmγ := mEnv_nonneg h γ ω
  obtain ⟨hv, hd, hn⟩ := quotient_deriv_bound hdg hdf hpos (a := A * mEnv h γ ω) (b := mEnv h 1 ω)
    (b' := B' * mEnv h 1 ω) (by positivity) hvg (by linarith [hgrg]) hgrf
  exact ⟨hv, _, hd, hn⟩


/-! ## `lem:foldS`: envelopes with logarithmic factors -/

/-- `Λ_h(ω) = 1 + |log{h(1+|ω|_∞)}|`. -/
noncomputable def lamH (h : ℝ) (ω : Fin d → ℝ) : ℝ := 1 + |Real.log (h * (1 + ‖ω‖))|

lemma one_le_lamH (h : ℝ) (ω : Fin d → ℝ) : 1 ≤ lamH h ω := by
  unfold lamH; linarith [abs_nonneg (Real.log (h * (1 + ‖ω‖)))]

lemma one_le_LambdaBar {E : Type*} [NormedAddCommGroup E] (h : ℝ) (S : Set E) (ω : E) : 1 ≤ LambdaBar h S ω := by
  unfold LambdaBar; linarith [abs_nonneg (Real.log (h * (1 + Metric.infDist ω S)))]

/-- The distance to `Λ_h^*` is periodic. -/
lemma infDist_dualLattice_periodic {h : ℝ} (hh : 0 < h) (ω : Fin d → ℝ) (q : Fin d → ℤ) :
    Metric.infDist (ω + (2 * π / h) • intVec q) (dualLattice h) = Metric.infDist ω (dualLattice h) := by
  obtain ⟨p, hp⟩ := exists_rep_cell hh ω
  have e : ω + (2 * π / h) • intVec q - (2 * π / h) • intVec (p + q) = ω - (2 * π / h) • intVec p := by
    rw [show p + q = q + p from add_comm p q, intVec_add, smul_add]; abel
  have hp' : ‖ω + (2 * π / h) • intVec q - (2 * π / h) • intVec (p + q)‖ ≤ π / h := by rwa [e]
  rw [infDist_dualLattice_eq hh _ _ hp', infDist_dualLattice_eq hh _ _ hp, e]

/-- On the cell `Λ̄_h = Λ_h`. -/
lemma LambdaBar_eq_lamH {h : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ π / h) :
    LambdaBar h (dualLattice h) ω = lamH h ω := by
  unfold LambdaBar lamH
  rw [infDist_dualLattice_eq hh ω 0 (by simpa using hω)]; simp

/-- On the cell (`0 < h ≤ 1`): `Λ_h(ω) ≤ 1 + log(1+π) + log(1/h)`. -/
lemma lamH_le_cell {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ π / h) :
    lamH h ω ≤ 1 + Real.log (1 + π) + Real.log (1 / h) := by
  unfold lamH
  have hx0 : 0 < h * (1 + ‖ω‖) := by positivity
  have hxlo : h ≤ h * (1 + ‖ω‖) := by nlinarith [norm_nonneg ω]
  have hxhi : h * (1 + ‖ω‖) ≤ 1 + π := by
    have : h * ‖ω‖ ≤ π := by rw [le_div_iff₀ hh] at hω; linarith
    nlinarith
  have l1 : Real.log (h * (1 + ‖ω‖)) ≤ Real.log (1 + π) := Real.log_le_log hx0 hxhi
  have l2 : Real.log h ≤ Real.log (h * (1 + ‖ω‖)) := Real.log_le_log hh hxlo
  have l3 : Real.log (1 / h) = -Real.log h := by rw [one_div, Real.log_inv]
  have l4 : 0 ≤ Real.log (1 + π) := Real.log_nonneg (by linarith [pi_pos])
  have l5 : 0 ≤ Real.log (1 / h) := by rw [l3]; linarith [Real.log_nonpos hh.le hh1]
  have : |Real.log (h * (1 + ‖ω‖))| ≤ Real.log (1 + π) + Real.log (1 / h) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- At the aliases (`ω ∈ C_h`, `q ≠ 0`, `0 < h ≤ 1`): `Λ_h(ω_q) ≤ 1 + log(1+2π) + log(2+|q|_∞)`. -/
lemma lamH_alias_le {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ π / h) {q : Fin d → ℤ}
    (hq : q ≠ 0) : lamH h (ω + (2 * π / h) • intVec q) ≤ 1 + Real.log (1 + 2 * π) + Real.log (2 + ‖intVec q‖) := by
  unfold lamH
  obtain ⟨ha1, ha2, -⟩ := alias_norm_ge hh hω hq
  have hq1 := one_le_norm_intVec hq
  set N := ‖ω + (2 * π / h) • intVec q‖
  have hπ := pi_gt_three
  have hlo : 1 ≤ h * (1 + N) := by
    have : ‖intVec q‖ * (π / h) ≤ N := by linarith
    have e : h * (‖intVec q‖ * (π / h)) = ‖intVec q‖ * π := by field_simp
    have := mul_le_mul_of_nonneg_left this hh.le
    rw [e] at this; nlinarith
  have hhi : h * (1 + N) ≤ (1 + 2 * π) * (2 + ‖intVec q‖) := by
    have h1 : N ≤ ‖ω‖ + 2 * π / h * ‖intVec q‖ := by
      calc N ≤ ‖ω‖ + ‖(2 * π / h) • intVec q‖ := norm_add_le _ _
        _ = ‖ω‖ + 2 * π / h * ‖intVec q‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2 : h * N ≤ π + 2 * π * ‖intVec q‖ := by
      have := mul_le_mul_of_nonneg_left h1 hh.le
      have e : h * (‖ω‖ + 2 * π / h * ‖intVec q‖) = h * ‖ω‖ + 2 * π * ‖intVec q‖ := by field_simp
      have : h * ‖ω‖ ≤ π := by rw [le_div_iff₀ hh] at hω; linarith
      linarith
    nlinarith
  rw [abs_of_nonneg (Real.log_nonneg hlo)]
  have := Real.log_le_log (by linarith) hhi
  rw [Real.log_mul (x := 1 + 2 * π) (y := 2 + ‖intVec q‖) (by positivity) (by positivity)] at this
  linarith

/-- **`(Λ_h, Λ̄_h)` is admissible** with any exponent `ε > 0`, constant `1 + log(1+2π) + 1/ε` (`0 < h ≤ 1`). -/
theorem foldAdmissible_lamH {h ε : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hε : 0 < ε) :
    FoldAdmissible (d := d) h ε (1 + Real.log (1 + 2 * π) + 1 / ε) (lamH h) (LambdaBar h (dualLattice h)) where
  W_nonneg ω := le_trans zero_le_one (one_le_lamH h ω)
  Wh_nonneg ω := le_trans zero_le_one (one_le_LambdaBar h _ ω)
  periodic ω q := by unfold LambdaBar; rw [infDist_dualLattice_periodic hh]
  cell ω hω := by
    rw [LambdaBar_eq_lamH hh hω]
    have h1 : 0 ≤ Real.log (1 + 2 * π) := Real.log_nonneg (by linarith [pi_pos])
    have := one_le_lamH h ω
    have : 0 ≤ 1 / ε := by positivity
    nlinarith
  aliasBound ω hω q hq := by
    have hL := lamH_alias_le hh hh1 hω hq
    have hq0 := norm_nonneg (intVec q)
    have hX : 1 ≤ (2 + ‖intVec q‖) ^ ε := one_le_rpow (by linarith) hε.le
    have hlog : Real.log (2 + ‖intVec q‖) ≤ (2 + ‖intVec q‖) ^ ε / ε := log_le_rpow_div (by linarith) hε
    have h1 : 0 ≤ Real.log (1 + 2 * π) := Real.log_nonneg (by linarith [pi_pos])
    have hB := one_le_LambdaBar h (dualLattice (d := d) h) ω
    have hstep : lamH h (ω + (2 * π / h) • intVec q) ≤ (1 + Real.log (1 + 2 * π) + 1 / ε) * (2 + ‖intVec q‖) ^ ε := by
      have e : (1 + Real.log (1 + 2 * π) + 1 / ε) * (2 + ‖intVec q‖) ^ ε =
          (1 + Real.log (1 + 2 * π)) * (2 + ‖intVec q‖) ^ ε + (2 + ‖intVec q‖) ^ ε / ε := by ring
      rw [e]; nlinarith
    calc lamH h (ω + (2 * π / h) • intVec q) ≤ (1 + Real.log (1 + 2 * π) + 1 / ε) * (2 + ‖intVec q‖) ^ ε * 1 := by
          rw [mul_one]; exact hstep
      _ ≤ _ := by
          have : 0 ≤ (1 + Real.log (1 + 2 * π) + 1 / ε) * (2 + ‖intVec q‖) ^ ε := by positivity
          gcongr

/-- The constant pair `(1, 1)` is admissible with exponent `0` and constant `1`. -/
theorem foldAdmissible_one {h : ℝ} : FoldAdmissible (d := d) h 0 1 (fun _ => 1) (fun _ => 1) where
  W_nonneg _ := zero_le_one
  Wh_nonneg _ := zero_le_one
  periodic _ _ := rfl
  cell _ _ := by norm_num
  aliasBound _ _ _ _ := by simp

/-- Powers of an admissible pair: `(W^k, (W^h)^k)` is admissible with exponent `k a` and constant `C_W^k`. -/
theorem FoldAdmissible.pow {h a CW : ℝ} {W Wh : (Fin d → ℝ) → ℝ} (hW : FoldAdmissible h a CW W Wh) :
    ∀ k : ℕ, FoldAdmissible h (k * a) (CW ^ k) (fun ω => W ω ^ k) (fun ω => Wh ω ^ k)
  | 0 => by simpa using (foldAdmissible_one (d := d) (h := h))
  | k + 1 => by
    have := (FoldAdmissible.pow hW k).mul hW
    have e1 : ((k : ℝ) * a + a) = ((k + 1 : ℕ) : ℝ) * a := by push_cast; ring
    rw [e1, ← pow_succ] at this
    convert this using 1 <;> (funext ω; simp [pow_succ])

/-- **`(e^{eΛ_h}, 1)` is admissible** with exponent `e₀` and constant `exp(e₀(1+log(1+2π)) + K)` when
`0 ≤ e ≤ e₀`, `e log(1/h) ≤ K` and `0 < h ≤ 1` (this is the uniformity in `ε_h → 0`, `ε_h log(1/h) ≤ C`). -/
theorem foldAdmissible_expLam {h e e₀ K : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (he : 0 ≤ e) (hee : e ≤ e₀)
    (hK : 0 ≤ K) (heK : e * Real.log (1 / h) ≤ K) :
    FoldAdmissible (d := d) h e₀ (Real.exp (e₀ * (1 + Real.log (1 + 2 * π)) + K))
      (fun ω => Real.exp (e * lamH h ω)) (fun _ => 1) where
  W_nonneg _ := (Real.exp_pos _).le
  Wh_nonneg _ := zero_le_one
  periodic _ _ := rfl
  cell ω hω := by
    rw [mul_one, Real.exp_le_exp]
    have hL := lamH_le_cell hh hh1 hω
    have h1 : Real.log (1 + π) ≤ Real.log (1 + 2 * π) := Real.log_le_log (by linarith [pi_pos]) (by linarith [pi_pos])
    have h2 : 0 ≤ Real.log (1 + 2 * π) := Real.log_nonneg (by linarith [pi_pos])
    calc e * lamH h ω ≤ e * (1 + Real.log (1 + 2 * π) + Real.log (1 / h)) := by gcongr; linarith
      _ = e * (1 + Real.log (1 + 2 * π)) + e * Real.log (1 / h) := by ring
      _ ≤ e₀ * (1 + Real.log (1 + 2 * π)) + K := by gcongr
  aliasBound ω hω q hq := by
    rw [mul_one]
    have hL := lamH_alias_le hh hh1 hω hq
    have hb : 0 < 2 + ‖intVec q‖ := by positivity
    have h2 : 0 ≤ Real.log (1 + 2 * π) := Real.log_nonneg (by linarith [pi_pos])
    have hlog0 : 0 ≤ Real.log (2 + ‖intVec q‖) := Real.log_nonneg (by linarith [norm_nonneg (intVec q)])
    rw [rpow_def_of_pos hb, ← Real.exp_add, Real.exp_le_exp]
    calc e * lamH h (ω + (2 * π / h) • intVec q)
        ≤ e * (1 + Real.log (1 + 2 * π) + Real.log (2 + ‖intVec q‖)) := by gcongr
      _ = e * (1 + Real.log (1 + 2 * π)) + e * Real.log (2 + ‖intVec q‖) := by ring
      _ ≤ e₀ * (1 + Real.log (1 + 2 * π)) + K + Real.log (2 + ‖intVec q‖) * e₀ := by
          have := mul_le_mul_of_nonneg_right hee hlog0
          nlinarith


/-- **`lem:foldS`** (sup-norm form). Let `c(1+|η|_∞)^{-s} ≤ f ≤ C(1+|η|_∞)^{-s}` (`f = F^c(·;θ₀)`, `s = 2β₀`),
`0 < h ≤ 1`, and let the envelope be `M = w_γ Λ_h^k` (`γ ≥ 0`, `k ∈ ℕ`; every `M` of the paper's list is of this form,
as `w_a w_b = w_{a+b}`), with periodic counterpart `M^h = m_γ Λ̄_h^k`. If
`‖g‖ ≤ A M e^{eΛ_h} f` with `0 ≤ e ≤ e₀`, `e log(1/h) ≤ K` (`e = Cε_h`), `ε > 0` and `s - (kε + e₀) > d`, then the folded
series of `g` converges absolutely and `‖g_h‖ ≤ C' A M^h f_h` on `ℝ^d`, with
`C' = foldGenConst c C s (kε + e₀) ((1 + log(1+2π) + 1/ε)^k e^{e₀(1+log(1+2π)) + K}) d`, independent of `h`, `e`
and `g`. The gradient claim is the case `γ + 1` applied to `g'` (`wEnv_add`, `mEnv_add`). -/
theorem foldS {E : Type*} [NormedAddCommGroup E] {g : (Fin d → ℝ) → E} {f : (Fin d → ℝ) → ℝ}
    {c C s γ e e₀ ε K A h : ℝ} (k : ℕ) (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hγ : 0 ≤ γ) (he : 0 ≤ e) (hee : e ≤ e₀) (hε : 0 < ε) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (has : (d : ℝ) < s - (k * ε + e₀)) (hh : 0 < h) (hh1 : h ≤ 1) (heK : e * Real.log (1 / h) ≤ K)
    (hg : ∀ η, ‖g η‖ ≤ A * wEnv γ η * lamH h η ^ k * Real.exp (e * lamH h η) * f η) (ω : Fin d → ℝ) :
    Summable (fun q : Fin d → ℤ => ‖g (ω + (2 * π / h) • intVec q)‖) ∧
    ‖∑' q : Fin d → ℤ, g (ω + (2 * π / h) • intVec q)‖ ≤
      foldGenConst c C s (k * ε + e₀) ((1 + Real.log (1 + 2 * π) + 1 / ε) ^ k *
        Real.exp (e₀ * (1 + Real.log (1 + 2 * π)) + K)) d *
      A * mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k * foldSum h f ω := by
  have he₀ : 0 ≤ e₀ := he.trans hee
  have hadm := (((foldAdmissible_wEnv (d := d) hh hγ).mul ((foldAdmissible_lamH (d := d) hh hh1 hε).pow k)).mul
    (foldAdmissible_expLam (d := d) hh hh1 he hee hK heK)).const_mul hA
  have ha : 0 ≤ 0 + k * ε + e₀ := by positivity
  have has' : (d : ℝ) < s - (0 + k * ε + e₀) := by simpa using has
  obtain ⟨hs, hb⟩ := foldgen hc hlo hhi ha has' hh hh1 hadm
    (fun η => (hg η).trans_eq (by simp only [Pi.mul_apply]; ring)) ω
  refine ⟨hs, hb.trans_eq ?_⟩
  simp only [Pi.mul_apply, zero_add, one_mul, mul_one]
  ring

/-- `w_a w_b = w_{a+b}`. -/
lemma wEnv_add (a b : ℝ) (η : Fin d → ℝ) : wEnv (a + b) η = wEnv a η * wEnv b η := by
  unfold wEnv; rw [neg_add, rpow_add (by positivity)]

/-- `m_a m_b = m_{a+b}`. -/
lemma mEnv_add (h a b : ℝ) (η : Fin d → ℝ) : mEnv h (a + b) η = mEnv h a η * mEnv h b η := by
  unfold mEnv
  rw [neg_add, rpow_add (by have := Metric.infDist_nonneg (x := η) (s := dualLattice (d := d) h); linarith)]

/-- **`lem:foldS`, paper form of the hypothesis**: if `F, f > 0` and `|log(F/f)| ≤ C₀ + eΛ_h` (the hypothesis
`|log{F^c(ω;θ)/F^c(ω;θ₀)}| ≤ C + Cε_hΛ_h`), then `|g| ≤ A M F` gives `|g| ≤ (A e^{C₀}) M e^{eΛ_h} f`, the hypothesis
of `foldS`. -/
lemma foldS_hyp_of_logRatio {F f M A C₀ e L x : ℝ} (hF : 0 < F) (hf : 0 < f) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hlog : |Real.log (F / f)| ≤ C₀ + e * L) (hx : x ≤ A * M * F) :
    x ≤ A * Real.exp C₀ * M * Real.exp (e * L) * f := by
  have h1 : Real.log (F / f) ≤ C₀ + e * L := (le_abs_self _).trans hlog
  have h2 : F / f ≤ Real.exp (C₀ + e * L) := by
    rw [← Real.exp_log (div_pos hF hf)]; exact Real.exp_le_exp.2 h1
  have h3 : F ≤ Real.exp C₀ * Real.exp (e * L) * f := by
    rw [div_le_iff₀ hf, Real.exp_add] at h2; exact h2
  calc x ≤ A * M * F := hx
    _ ≤ A * M * (Real.exp C₀ * Real.exp (e * L) * f) := by gcongr
    _ = A * Real.exp C₀ * M * Real.exp (e * L) * f := by ring


/-! ## `lem:symS`: folded score symbols with logarithmic envelopes -/

/-- Termwise differentiation of the folded series at every point off the dual lattice. -/
theorem hasFDerivAt_foldSum_global {g : (Fin d → ℝ) → ℝ} {g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {C s h : ℝ}
    (hs : (d : ℝ) < s) (hh : 0 < h) (hC : 0 ≤ C)
    (hg : ∀ η, η ≠ 0 → HasFDerivAt g (g' η) η)
    (hgb : ∀ η, η ≠ 0 → |g η| ≤ C * (1 + ‖η‖) ^ (-s))
    (hg'b : ∀ η, η ≠ 0 → ‖g' η‖ ≤ C * (1 + ‖η‖) ^ (-s))
    {ω : Fin d → ℝ} (hω : ω ∉ dualLattice h) :
    HasFDerivAt (foldSum h g) (∑' q : Fin d → ℤ, g' (ω + (2 * π / h) • intVec q)) ω := by
  obtain ⟨p, hp⟩ := exists_rep_cell hh ω
  set P := (2 * π / h) • intVec p
  set ω' := ω - P
  have e : ω = ω' + P := by simp [ω']
  obtain ⟨-, -, hd⟩ := hasFDerivAt_foldSum hs hh hC hg hgb hg'b hp (rep_ne_zero_of_not_mem hω p)
  have hT : (∑' q : Fin d → ℤ, g' (ω + (2 * π / h) • intVec q)) =
      ∑' q : Fin d → ℤ, g' (ω' + (2 * π / h) • intVec q) := by
    rw [e]; exact tsum_alias_periodic g' h ω' p
  rw [hT]
  have hF : foldSum h g = fun x => foldSum h g (x + -P) := by
    funext x
    have := foldSum_periodic h g (x + -P) p
    rw [show x + -P + (2 * π / h) • intVec p = x by simp [P]] at this
    exact this
  rw [hF]; refine (hasFDerivAt_comp_add_right (-P)).2 ?_
  simpa [ω', sub_eq_add_neg] using hd

/-- `Λ_h(η) ≤ (1 + log(1/h) + 1/ε)(1+|η|_∞)^ε` for `0 < h ≤ 1`, `ε > 0`. -/
lemma lamH_le_rpow {h ε : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hε : 0 < ε) (η : Fin d → ℝ) :
    lamH h η ≤ (1 + Real.log (1 / h) + 1 / ε) * (1 + ‖η‖) ^ ε := by
  unfold lamH
  have hn := norm_nonneg η
  have hX : 1 ≤ (1 + ‖η‖) ^ ε := one_le_rpow (by linarith) hε.le
  have hl0 : 0 ≤ Real.log (1 + ‖η‖) := Real.log_nonneg (by linarith)
  have hl1 : Real.log (1 + ‖η‖) ≤ (1 + ‖η‖) ^ ε / ε := log_le_rpow_div (by linarith) hε
  have hlh : Real.log (1 / h) = -Real.log h := by rw [one_div, Real.log_inv]
  have hlh0 : 0 ≤ Real.log (1 / h) := by rw [hlh]; linarith [Real.log_nonpos hh.le hh1]
  have habs : |Real.log (h * (1 + ‖η‖))| ≤ Real.log (1 / h) + Real.log (1 + ‖η‖) := by
    rw [Real.log_mul hh.ne' (by positivity)]
    exact abs_le.2 ⟨by linarith, by linarith [Real.log_nonpos hh.le hh1]⟩
  have e : (1 + Real.log (1 / h) + 1 / ε) * (1 + ‖η‖) ^ ε =
      (1 + Real.log (1 / h)) * (1 + ‖η‖) ^ ε + (1 + ‖η‖) ^ ε / ε := by ring
  rw [e]; nlinarith

/-- **`lem:symS`, general form.** Let `c(1+|η|_∞)^{-s} ≤ f ≤ C(1+|η|_∞)^{-s}` (`f = f_{θ₀}`, Assumption E),
`f` differentiable off the origin with `‖f'‖ ≤ B w_1 f`, and `g` (in the paper `∂_{θ_j} f`, with `k = 0`, `γ = γ_j`,
or `κ_h f`, with `k = 1`, `γ = 0`) differentiable off the origin with `|g| ≤ A w_γ Λ_h^k f` and
`‖g'‖ ≤ A w_γ w_1 Λ_h^k f`. Let `ε > 0` with `s - kε > d`, `0 < h ≤ 1`. Then at every `ω ∉ Λ_h^*` the folded symbol
`u = g_h / f_h` satisfies `|u| ≤ C' m_γ Λ̄_h^k` and is differentiable with `|∇u| ≤ C' m_γ Λ̄_h^k m_1 (1 + max(B,1))`,
with `C' = A · foldGenConst c C s (kε) ((1 + log(1+2π) + 1/ε)^k e^0) d` independent of `h`. -/
theorem symS_general {f g : (Fin d → ℝ) → ℝ} {f' g' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {A B γ c C s ε h : ℝ} (k : ℕ) (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hε : 0 < ε) (hs : (d : ℝ) < s - k * ε)
    (hh : 0 < h) (hh1 : h ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hf : ∀ η, η ≠ 0 → HasFDerivAt f (f' η) η) (hf' : ∀ η, η ≠ 0 → ‖f' η‖ ≤ B * wEnv 1 η * f η)
    (hg : ∀ η, η ≠ 0 → HasFDerivAt g (g' η) η) (hgb : ∀ η, |g η| ≤ A * wEnv γ η * lamH h η ^ k * f η)
    (hg'b : ∀ η, ‖g' η‖ ≤ A * wEnv γ η * wEnv 1 η * lamH h η ^ k * f η)
    {ω : Fin d → ℝ} (hω : ω ∉ dualLattice h) :
    |foldSum h g ω / foldSum h f ω| ≤
        A * foldGenConst c C s (k * ε + 0) ((1 + Real.log (1 + 2 * π) + 1 / ε) ^ k *
          Real.exp (0 * (1 + Real.log (1 + 2 * π)) + 0)) d * mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k ∧
    ∃ L : (Fin d → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => foldSum h g y / foldSum h f y) L ω ∧
      ‖L‖ ≤ A * foldGenConst c C s (k * ε + 0) ((1 + Real.log (1 + 2 * π) + 1 / ε) ^ k *
          Real.exp (0 * (1 + Real.log (1 + 2 * π)) + 0)) d * mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k *
        (mEnv h 1 ω + max B 1 * mEnv h 1 ω) := by
  set K1 := foldGenConst c C s (k * ε + 0) ((1 + Real.log (1 + 2 * π) + 1 / ε) ^ k *
      Real.exp (0 * (1 + Real.log (1 + 2 * π)) + 0)) d
  have hkε : 0 ≤ (k : ℝ) * ε := by positivity
  have hs' : (d : ℝ) < s := by linarith
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  have hC : 0 ≤ C := by have := (hf0 0).trans (hhi 0); simp at this; linarith
  have hexp0 : ∀ η : Fin d → ℝ, Real.exp (0 * lamH h η) = 1 := fun η => by simp
  -- value and gradient bounds through `foldS`
  obtain ⟨-, hvb⟩ := foldS (g := g) (e := 0) (e₀ := 0) (K := 0) (γ := γ) (A := A) k hc hlo hhi hγ le_rfl le_rfl hε
    le_rfl hA (by simpa using hs) hh hh1 (by simp)
    (fun η => by rw [hexp0, mul_one, Real.norm_eq_abs]; exact hgb η) ω
  obtain ⟨-, hgrb⟩ := foldS (g := g') (e := 0) (e₀ := 0) (K := 0) (γ := γ + 1) (A := A) k hc hlo hhi
    (by linarith) le_rfl le_rfl hε le_rfl hA (by simpa using hs) hh hh1 (by simp)
    (fun η => by rw [hexp0, mul_one, wEnv_add]; linarith [hg'b η]) ω
  rw [mEnv_add] at hgrb
  -- differentiability of the folded series
  set L0 := 1 + Real.log (1 / h) + 1 / ε
  have hL0 : 0 ≤ L0 := by
    have : 0 ≤ Real.log (1 / h) := by
      rw [one_div, Real.log_inv]; linarith [Real.log_nonpos hh.le hh1]
    positivity
  have hdec : ∀ η : Fin d → ℝ, A * lamH h η ^ k * f η ≤ A * L0 ^ k * C * (1 + ‖η‖) ^ (-(s - k * ε)) := by
    intro η
    have hL := lamH_le_rpow hh hh1 hε η
    have hl1 := one_le_lamH h η
    have hp : 0 < 1 + ‖η‖ := by positivity
    calc A * lamH h η ^ k * f η ≤ A * (L0 * (1 + ‖η‖) ^ ε) ^ k * (C * (1 + ‖η‖) ^ (-s)) := by
          gcongr <;> first | exact hf0 η | exact hhi η | linarith
      _ = A * L0 ^ k * C * (1 + ‖η‖) ^ (-(s - k * ε)) := by
          rw [mul_pow, ← rpow_natCast ((1 + ‖η‖) ^ ε), ← rpow_mul hp.le,
            show -(s - k * ε) = ε * k + -s by ring, rpow_add hp]
          ring
  have hw1 : ∀ γ' : ℝ, 0 ≤ γ' → ∀ η : Fin d → ℝ, wEnv γ' η ≤ 1 := fun γ' h η => wEnv_le_one h η
  have hCd : 0 ≤ A * L0 ^ k * C := by positivity
  have hpowk : ∀ η : Fin d → ℝ, 0 ≤ lamH h η ^ k := fun η => pow_nonneg (by linarith [one_le_lamH h η]) k
  have hgd : HasFDerivAt (foldSum h g) (∑' q : Fin d → ℤ, g' (ω + (2 * π / h) • intVec q)) ω := by
    refine hasFDerivAt_foldSum_global (C := A * L0 ^ k * C) (s := s - k * ε) hs hh hCd hg (fun η _ => ?_)
      (fun η _ => ?_) hω
    · refine (hgb η).trans (le_trans ?_ (hdec η))
      have := wEnv_nonneg γ η; have := hf0 η; have := hpowk η
      calc A * wEnv γ η * lamH h η ^ k * f η ≤ A * 1 * lamH h η ^ k * f η := by gcongr; exact hw1 γ hγ η
        _ = A * lamH h η ^ k * f η := by ring
    · refine (hg'b η).trans (le_trans ?_ (hdec η))
      have := wEnv_nonneg γ η; have := wEnv_nonneg 1 η; have := hf0 η; have := hpowk η
      calc A * wEnv γ η * wEnv 1 η * lamH h η ^ k * f η ≤ A * 1 * 1 * lamH h η ^ k * f η := by
            gcongr
            · exact hw1 γ hγ η
            · exact hw1 1 zero_le_one η
        _ = A * lamH h η ^ k * f η := by ring
  -- `f_h`
  have hw0 : ∀ η : Fin d → ℝ, wEnv 0 η = 1 := fun η => by simp [wEnv]
  set B' := max B 1
  have hB' : 0 ≤ B' := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨hdf, -, hgrf⟩ := fold_two_global (γ := 0) (A := B') hs' le_rfl hh hB' hC hf0 hhi hf
    (fun η => by
      rw [hw0, mul_one, abs_of_nonneg (hf0 η)]
      exact le_mul_of_one_le_left (hf0 η) (le_max_right _ _))
    (fun η hη => by
      rw [hw0, mul_one]
      exact (hf' η hη).trans (by
        have := wEnv_nonneg 1 η; have := hf0 η
        gcongr; exact le_max_left _ _)) hω
  obtain ⟨l1, -⟩ := fold_one hc hlo hhi hs' hh hh1 ω
  have hpos : 0 < foldSum h f ω := lt_of_lt_of_le (mul_pos hc (mEnv_pos h s ω)) l1
  have hm0 : mEnv h 0 ω = 1 := by simp [mEnv]
  rw [hm0, mul_one] at hgrf
  have hΛ : 0 ≤ LambdaBar h (dualLattice h) ω ^ k :=
    pow_nonneg (le_trans zero_le_one (one_le_LambdaBar h _ ω)) k
  have hK1 : 0 ≤ K1 := by
    unfold K1 foldGenConst
    have : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(s - (k * ε + 0))) := tsum_nonneg fun q => rpow_nonneg (norm_nonneg _) _
    have : 0 ≤ 1 + Real.log (1 + 2 * π) + 1 / ε := by
      have := Real.log_nonneg (by linarith [pi_pos] : (1:ℝ) ≤ 1 + 2 * π); positivity
    have := pi_pos
    positivity
  have hmγ := mEnv_nonneg h γ ω
  have hm1 := mEnv_nonneg h 1 ω
  set a := A * K1 * mEnv h γ ω * LambdaBar h (dualLattice h) ω ^ k
  obtain ⟨hv, hd, hn⟩ := quotient_deriv_bound hgd hdf hpos (a := a) (b := mEnv h 1 ω)
    (b' := B' * mEnv h 1 ω) (by positivity)
    (by have := hvb; simp only [foldSum, Real.norm_eq_abs] at this ⊢; simp only [a]; linarith)
    (by simp only [a]; linarith [hgrb]) hgrf
  refine ⟨by simpa [a] using hv, _, hd, ?_⟩
  calc _ ≤ a * mEnv h 1 ω + a * (B' * mEnv h 1 ω) := hn
    _ = _ := by simp only [a]; ring


/-- **`lem:symS`, from log-scores to scores** (product rule, the step "`∇(κ_h f) = ∇κ_h f + κ_h ∇f`" of the proof):
if `f(η) ≥ 0`, `‖f'‖ ≤ b f`, `|ℓ| ≤ a`, `‖ℓ'‖ ≤ a₁` at `η`, then `g = ℓ f` has derivative `f(η) ℓ' + ℓ(η) f'` with
`|g| ≤ a f` and `‖g'‖ ≤ (a₁ + a b) f`. With `ℓ = ∂_{θ_j} log f` (`a = C w_j`, `a₁ = C w_j w_1`, `b = C w_1`) or
`ℓ = κ_h` (`a = CΛ_h`, `a₁ = C w_1 ≤ C Λ_h w_1`) this gives the hypotheses of `symS_general`. -/
lemma score_of_logScore {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f ℓ : E → ℝ} {f' ℓ' : E →L[ℝ] ℝ}
    {η : E} (hf : HasFDerivAt f f' η) (hℓ : HasFDerivAt ℓ ℓ' η) {a a₁ b : ℝ} (hf0 : 0 ≤ f η)
    (hf' : ‖f'‖ ≤ b * f η) (hℓa : |ℓ η| ≤ a) (hℓ' : ‖ℓ'‖ ≤ a₁) :
    HasFDerivAt (fun y => ℓ y * f y) (ℓ η • f' + f η • ℓ') η ∧ |ℓ η * f η| ≤ a * f η ∧
      ‖ℓ η • f' + f η • ℓ'‖ ≤ (a₁ + a * b) * f η := by
  refine ⟨hℓ.mul hf, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hf0]; exact mul_le_mul_of_nonneg_right hℓa hf0
  · calc ‖ℓ η • f' + f η • ℓ'‖ ≤ |ℓ η| * ‖f'‖ + f η * ‖ℓ'‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf0]
      _ ≤ a * (b * f η) + f η * a₁ := by
          have := abs_nonneg (ℓ η); have := norm_nonneg f'
          gcongr; exact (abs_nonneg _).trans hℓa
      _ = (a₁ + a * b) * f η := by ring

end GaussianLean
