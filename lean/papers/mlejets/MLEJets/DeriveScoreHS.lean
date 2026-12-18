import MLEJets.DeriveScoreHSC1
import MLEJets.DeriveResCore
import AsymptoticStats.ContiguityEigen

/-!
# `ScoreHSBounds` from the paper's hypotheses (proof of (b), estimates (1)–(3), at `η*`, change of base by (c))

The bounds `ScoreHSBounds C η* (scDσ C η*) (scS' C η*) (scA' C η*)` on the closed-form score-remainder fields
(`MLEJets.DeriveScoreRem`) are derived from a `C²` representation at `η*` (`RepC2At`, giving the fields), the
conditions of (c) at `η*` in the `W`-invariant form (`NuisCondEigen C η*`: spectrum of `WWᵀ`, `tr((WWᵀ - I)²) ≤ C`,
`htrM`, `hshift`), (c1) (`Γₙ(η*) - Γₙ(η₀) → 0`) and `C.IsDeriv`.

In the coordinates `Q = Σ₀^{-1/2}V'` of the representation at `η*` (`Σₙ(u,η*) = V'(I + E'ᵤ)V'ᵀ`), the whitened fields
are congruent: `S(u) = Q(I + E'ᵤ)Qᵀ`, `Aₐ(u) = QB'ₐ(u)Qᵀ`, `∂ₖS = QB'ₖ(u)Qᵀ`, `∂ₖAₐ = QḂ'ₐₖ(u)Qᵀ`, so
`Mqₐ(u) - Mqₐ(0) = Q⁻ᵀ(W'ₐ(u) - D'ₐ)Q⁻¹` (`W' = (I+E')⁻¹B'(I+E')⁻¹`), and the scalar fields differ from their
`η*`-forms by traces against `Q⁻¹Q⁻ᵀ - I` (Hilbert–Schmidt bounded by (c3)). The estimates in the coordinates of
`η*` are the paper's (1)–(3) (`‖E'‖_op → 0`, `‖E' - B'ᵤ‖_HS → 0`, `‖B'ₐ‖_op → 0` by (F2), `‖B'ₐ - D'ₐ‖_HS → 0` and
`‖Ḃ'ₐₖ‖_HS → 0` by (E), (F3), (F4)); the base terms `Mqₐ(0)`, `cₐ(0)` are the matrices of `htrM`, `hshift` ((c2)),
and `Γₙ(η*) - Γₙ(η₀) → 0` is (c1).

## Main results

* `exists_rate_of_unif`: uniform smallness for every `ε` gives a common rate `δₙ → 0`.
* `ScoreSeqHyp`, `ScoreSeqHyp.hs2_W_sub`, `.scalar`, `.hs2_dW`, `.dscalar`: the deterministic estimates (1)–(3) of the
  proof of (b) along a sequence, in the coordinates of a representation.
* `scoreHSBounds_of_rep`, `scoreHSBounds_sel`: `ScoreHSBounds` at `η*` from `RepC2At` and (c) at `η*`.
* `scoreHSBounds_of_paperHyps`: **`∀ η*, HypC X R η* → ScoreHSBounds C η* (scDσ C η*) (scS' C η*) (scA' C η*)`**
  from `PaperHyp0`, `RepMatches` and `BptC2`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.DeriveScoreHS

open MeasureTheory Filter Topology Matrix Set MLEJets.Bridge GaussianLean.Skeleton.LK
open MLEJets.HSAnalysis MLEJets.DeriveRes AsymptoticStats
open AsymptoticStats (dirMat gInfo gLin gRem)
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

/-! ### A common rate from uniform smallness -/

/-- **A common rate**: if for every `ε > 0`, eventually `g n x ≤ ε` on `{P}` (`g ≥ 0`), then there is `δₙ → 0` with,
eventually, `g n x ≤ δₙ` on `{P}`. -/
lemma exists_rate_of_unif {α : Type*} {P : α → Prop} {g : ℕ → α → ℝ} (hg0 : ∀ n x, 0 ≤ g n x)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, P x → g n x ≤ ε) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ x, P x → g n x ≤ δ n := by
  refine ⟨fun n => ⨆ x : {x // P x}, min (g n x) 1, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (by linarith))
    refine ⟨N, fun n hn => ?_⟩
    have h0 : 0 ≤ ⨆ x : {x // P x}, min (g n x) 1 :=
      Real.iSup_nonneg fun x => le_min (hg0 n x) zero_le_one
    have h1 : (⨆ x : {x // P x}, min (g n x) 1) ≤ ε / 2 :=
      Real.iSup_le (fun x => (min_le_left _ _).trans (hN n hn x x.2)) (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith
  · filter_upwards [h 1 one_pos] with n hn x hx
    have hb : BddAbove (Set.range fun x : {x // P x} => min (g n x) 1) :=
      ⟨1, by rintro _ ⟨y, rfl⟩; exact min_le_right _ _⟩
    calc g n x = min (g n x) 1 := (min_eq_left (hn x hx)).symm
      _ ≤ _ := le_ciSup hb (⟨x, hx⟩ : {x // P x})

/-- **A common rate for four families of quantities** that tend to zero along every sequence in `{P}`. -/
lemma rate_of_four {q : ℕ} {P : (Fin q → ℝ) → Prop} {f1 f2 : ℕ → Fin q → (Fin q → ℝ) → ℝ}
    {f3 f4 : ℕ → Fin q → Fin q → (Fin q → ℝ) → ℝ}
    (h : ∀ v : ℕ → Fin q → ℝ, (∀ n, P (v n)) → ∀ a, Tendsto (fun n => f1 n a (v n)) atTop (𝓝 0) ∧
      Tendsto (fun n => f2 n a (v n)) atTop (𝓝 0) ∧
      ∀ k, Tendsto (fun n => f3 n a k (v n)) atTop (𝓝 0) ∧ Tendsto (fun n => f4 n a k (v n)) atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ a, ∀ u, P u →
      f1 n a u ≤ δ n ∧ |f2 n a u| ≤ δ n ∧ ∀ k, f3 n a k u ≤ δ n ∧ |f4 n a k u| ≤ δ n := by
  set g : ℕ → (Fin q → ℝ) → ℝ := fun n u =>
    ∑ a, (|f1 n a u| + |f2 n a u| + ∑ k, (|f3 n a k u| + |f4 n a k u|)) with hg
  have hterm : ∀ n u a, 0 ≤ |f1 n a u| + |f2 n a u| + ∑ k, (|f3 n a k u| + |f4 n a k u|) := fun n u a =>
    add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.sum_nonneg fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hg0 : ∀ n u, 0 ≤ g n u := fun n u => Finset.sum_nonneg fun a _ => hterm n u a
  have hseq : ∀ v : ℕ → Fin q → ℝ, (∀ n, P (v n)) → Tendsto (fun n => g n (v n)) atTop (𝓝 0) := by
    intro v hv
    have := tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun a _ => by
      obtain ⟨h1, h2, h3⟩ := h v hv a
      exact (h1.abs.add h2.abs).add (tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun k _ =>
        ((h3 k).1.abs.add (h3 k).2.abs))
    simpa using this
  have hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u, P u → g n u ≤ ε := fun ε hε =>
    (DeriveSup.unif_of_seq hseq ε hε).mono fun n hn u hu => (le_abs_self _).trans (hn u hu)
  obtain ⟨δ, hδ, hev⟩ := exists_rate_of_unif hg0 hunif
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with n hn a u hu
  have ha : |f1 n a u| + |f2 n a u| + ∑ k, (|f3 n a k u| + |f4 n a k u|) ≤ δ n :=
    (Finset.single_le_sum (fun b _ => hterm n u b) (Finset.mem_univ a)).trans (hn u hu)
  have hk : ∀ k, |f3 n a k u| + |f4 n a k u| ≤ ∑ k, (|f3 n a k u| + |f4 n a k u|) := fun k =>
    Finset.single_le_sum (f := fun k => |f3 n a k u| + |f4 n a k u|)
      (fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
  have hs : 0 ≤ ∑ k, (|f3 n a k u| + |f4 n a k u|) :=
    Finset.sum_nonneg fun k _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨?_, ?_, fun k => ⟨?_, ?_⟩⟩
  · linarith [le_abs_self (f1 n a u), abs_nonneg (f2 n a u)]
  · linarith [abs_nonneg (f1 n a u)]
  · linarith [le_abs_self (f3 n a k u), abs_nonneg (f4 n a k u), hk k, abs_nonneg (f1 n a u),
      abs_nonneg (f2 n a u)]
  · linarith [abs_nonneg (f3 n a k u), hk k, abs_nonneg (f1 n a u), abs_nonneg (f2 n a u)]

/-! ### Small and bounded traces -/

section Small

variable {m : ℕ → ℕ}

lemma tendsto_of_abs_le_tendsto {x b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (h : ∀ᶠ n in atTop, |x n| ≤ b n) :
    Tendsto x atTop (𝓝 0) :=
  squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using h) hb

/-- `tr(XₙYₙ) → 0` when `‖Xₙ‖²_HS → 0` and `‖Yₙ‖²_HS` is eventually bounded. -/
lemma tendsto_trace_mul_of {X Y : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {C : ℝ}
    (hX : Tendsto (fun n => hs2 (X n)) atTop (𝓝 0)) (hY : ∀ᶠ n in atTop, hs2 (Y n) ≤ C) :
    Tendsto (fun n => (X n * Y n).trace) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => √(hs2 (X n)) * √|C|) atTop (𝓝 0) := by
    simpa using hX.sqrt.mul_const √|C|
  refine tendsto_of_abs_le_tendsto hb ?_
  filter_upwards [hY] with n hn
  exact (abs_trace_mul_le_hs2' _ _).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hn.trans (le_abs_self _))) (Real.sqrt_nonneg _))

/-- `hs2` of a sum of two small sequences is small. -/
lemma tendsto_hs2_add {X Y : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : Tendsto (fun n => hs2 (X n)) atTop (𝓝 0)) (hY : Tendsto (fun n => hs2 (Y n)) atTop (𝓝 0)) :
    Tendsto (fun n => hs2 (X n + Y n)) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => 2 * hs2 (X n) + 2 * hs2 (Y n)) atTop (𝓝 0) := by
    simpa using (hX.const_mul 2).add (hY.const_mul 2)
  refine tendsto_of_abs_le_tendsto hb (Eventually.of_forall fun n => ?_)
  rw [abs_of_nonneg (hs2_nonneg _)]; exact hs2_add_le _ _

lemma tendsto_hs2_sub {X Y : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : Tendsto (fun n => hs2 (X n)) atTop (𝓝 0)) (hY : Tendsto (fun n => hs2 (Y n)) atTop (𝓝 0)) :
    Tendsto (fun n => hs2 (X n - Y n)) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => 2 * hs2 (X n) + 2 * hs2 (Y n)) atTop (𝓝 0) := by
    simpa using (hX.const_mul 2).add (hY.const_mul 2)
  refine tendsto_of_abs_le_tendsto hb (Eventually.of_forall fun n => ?_)
  rw [abs_of_nonneg (hs2_nonneg _)]; exact hs2_sub_le _ _

/-- Bounded `hs2` of a sum. -/
lemma hs2_bdd_add {X Y : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {C₁ C₂ : ℝ}
    (hX : ∀ᶠ n in atTop, hs2 (X n) ≤ C₁) (hY : ∀ᶠ n in atTop, hs2 (Y n) ≤ C₂) :
    ∀ᶠ n in atTop, hs2 (X n + Y n) ≤ 2 * C₁ + 2 * C₂ := by
  filter_upwards [hX, hY] with n h1 h2
  linarith [hs2_add_le (X n) (Y n)]

/-- A sequence with `hs2 → 0` is eventually bounded by `1`. -/
lemma hs2_bdd_of_tendsto {X : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hX : Tendsto (fun n => hs2 (X n)) atTop (𝓝 0)) : ∀ᶠ n in atTop, hs2 (X n) ≤ 1 :=
  hX.eventually (ge_mem_nhds one_pos)

/-- `‖∑ᵢ Aᵢ‖²_HS ≤ n ∑ᵢ ‖Aᵢ‖²_HS` (`n = |s|`). -/
lemma hs2_sum_le {k : ℕ} {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin k) (Fin k) ℝ) :
    hs2 (∑ i ∈ s, A i) ≤ s.card * ∑ i ∈ s, hs2 (A i) := by
  simp only [hs2_eq_sum]
  have hab : ∀ a b, (∑ i ∈ s, A i) a b ^ 2 ≤ s.card * ∑ i ∈ s, A i a b ^ 2 := fun a b => by
    simpa [Matrix.sum_apply] using sq_sum_le_card_mul_sum_sq (α := ℝ) (s := s) (f := fun i => A i a b)
  calc _ ≤ ∑ a, ∑ b, (s.card : ℝ) * ∑ i ∈ s, A i a b ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hab a b
    _ = _ := by
      simp only [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- `hs2(AXB) ≤ ‖A‖²‖B‖² hs2 X`. -/
lemma hs2_mul3_le' {k : ℕ} (A X B : Matrix (Fin k) (Fin k) ℝ) : hs2 (A * X * B) ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 * hs2 X := by
  calc hs2 (A * X * B) ≤ hs2 (A * X) * ‖B‖ ^ 2 := hs2_mul_right _ _
    _ ≤ ‖A‖ ^ 2 * hs2 X * ‖B‖ ^ 2 := by gcongr; exact hs2_mul_left _ _
    _ = _ := by ring

/-- `hs2(AₙXₙBₙ) → 0` when `‖Aₙ‖`, `‖Bₙ‖` are eventually bounded and `hs2 Xₙ → 0`. -/
lemma tendsto_hs2_mul3 {A X B : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {c : ℝ}
    (hA : ∀ᶠ n in atTop, ‖A n‖ ≤ c) (hB : ∀ᶠ n in atTop, ‖B n‖ ≤ c)
    (hX : Tendsto (fun n => hs2 (X n)) atTop (𝓝 0)) :
    Tendsto (fun n => hs2 (A n * X n * B n)) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => c ^ 2 * c ^ 2 * hs2 (X n)) atTop (𝓝 0) := by simpa using hX.const_mul (c ^ 2 * c ^ 2)
  refine tendsto_of_abs_le_tendsto hb ?_
  filter_upwards [hA, hB] with n h1 h2
  rw [abs_of_nonneg (hs2_nonneg _)]
  refine (hs2_mul3_le' _ _ _).trans ?_
  have e1 : ‖A n‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have e2 : ‖B n‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have := hs2_nonneg (X n)
  gcongr

/-- `hs2(YₙZₙ) → 0` and `hs2(ZₙYₙ) → 0` when `hs2 Yₙ` is bounded and `‖Zₙ‖ → 0`. -/
lemma tendsto_hs2_mul_op {Y Z : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {C : ℝ}
    (hY : ∀ᶠ n in atTop, hs2 (Y n) ≤ C) (hZ : Tendsto (fun n => ‖Z n‖) atTop (𝓝 0)) :
    Tendsto (fun n => hs2 (Y n * Z n)) atTop (𝓝 0) ∧ Tendsto (fun n => hs2 (Z n * Y n)) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => |C| * ‖Z n‖ ^ 2) atTop (𝓝 0) := by simpa using (hZ.pow 2).const_mul |C|
  constructor
  · refine tendsto_of_abs_le_tendsto hb ?_
    filter_upwards [hY] with n hn
    rw [abs_of_nonneg (hs2_nonneg _)]
    exact (hs2_mul_right _ _).trans (mul_le_mul_of_nonneg_right (hn.trans (le_abs_self _)) (sq_nonneg _))
  · refine tendsto_of_abs_le_tendsto hb ?_
    filter_upwards [hY] with n hn
    rw [abs_of_nonneg (hs2_nonneg _)]
    refine (hs2_mul_left _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hn.trans (le_abs_self _)) (sq_nonneg _)

end Small

/-! ### The deterministic estimates of the proof of (b), in the coordinates of a representation -/

section Core

variable {m : ℕ → ℕ} {q : ℕ}

/-- The derivative of `W = S⁻¹BS⁻¹` along `v` at `S⁻¹ = X`, `Ṡ = Sd`, `Ḃ = Ad` (the shape of `dirMat_wDer`). -/
def dWf {k : ℕ} (X Ad Sd Bm : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  X * Ad * X - X * Sd * X * Bm * X - X * Bm * (X * Sd * X)

/-- The derivative of `S⁻¹B` along `v` (the shape of `dirMat_ivaDer`). -/
def ivf {k : ℕ} (X Ad Sd Bm : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  X * Ad - X * Sd * X * Bm

/-- **The hypotheses of the estimates (1)–(3) of the proof of (b)**, along a sequence `uₙ`, in the coordinates of a
representation: `Eₙ = E'_{uₙ}` symmetric with `‖Eₙ‖_op → 0`, `‖Eₙ - ∑_b uₙ_b D_b‖_HS → 0` ((1)), `‖D_a‖²_HS ≤ C_B`,
`‖B_a - D_a‖_HS → 0`, `‖B_a‖_op → 0` ((2), `B_a = B'_a(uₙ)`), `‖Ḃ_{ak}‖_HS → 0` ((3), `Ḃ_{ak} = ∂_kB'_a(uₙ)`), and
`uₙ` bounded. -/
structure ScoreSeqHyp (E : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (B D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Bd : ∀ n, Fin q → Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (u : ℕ → Fin q → ℝ) : Prop where
  E_symm : ∀ n, (E n)ᵀ = E n
  E_op : Tendsto (fun n => ‖E n‖) atTop (𝓝 0)
  rem : Tendsto (fun n => hs2 (E n - ∑ b, u n b • D n b)) atTop (𝓝 0)
  u_bdd : ∃ T, ∀ n, ‖u n‖ ≤ T
  D_hs : ∃ CB, ∀ᶠ n in atTop, ∀ a, hs2 (D n a) ≤ CB
  BD : ∀ a, Tendsto (fun n => hs2 (B n a - D n a)) atTop (𝓝 0)
  B_op : ∀ a, Tendsto (fun n => ‖B n a‖) atTop (𝓝 0)
  Bd_hs : ∀ a k, Tendsto (fun n => hs2 (Bd n a k)) atTop (𝓝 0)

namespace ScoreSeqHyp

variable {E : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {B D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {Bd : ∀ n, Fin q → Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} {u : ℕ → Fin q → ℝ}
  (h : ScoreSeqHyp E B D Bd u)
include h

/-- Eventually `‖(I+E)⁻¹‖ ≤ 2` and `I + E` is invertible. -/
lemma inv_bdd : ∀ᶠ n in atTop, ‖(1 + E n)⁻¹‖ ≤ 2 ∧ IsUnit (1 + E n).det := by
  filter_upwards [h.E_op.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  have hH := AsymptoticStats.isHermitian_of_transpose_eq (h.E_symm n)
  have heig : ∀ i, (1 / 2 : ℝ) ≤ 1 + hH.eigenvalues i := fun i => by
    have := (abs_le.1 ((AsymptoticStats.abs_eigenvalues_le_norm hH i).trans hn)).1
    linarith
  refine ⟨?_, isUnit_det_one_add hH (by norm_num) heig⟩
  have := norm_inv_one_add_le hH (by norm_num) heig
  norm_num at this; exact this

/-- `‖Eₙ‖²_HS` is eventually bounded. -/
lemma E_hs : ∃ CE, ∀ᶠ n in atTop, hs2 (E n) ≤ CE := by
  obtain ⟨T, hT⟩ := h.u_bdd
  obtain ⟨CB, hCB⟩ := h.D_hs
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT 0)
  have hlin : ∀ᶠ n in atTop, hs2 (∑ b, u n b • D n b) ≤ (q : ℝ) ^ 2 * T ^ 2 * |CB| := by
    filter_upwards [hCB] with n hn
    have hs : ∀ b, hs2 (u n b • D n b) ≤ T ^ 2 * |CB| := fun b => by
      rw [hs2_smul]
      have h1 : u n b ^ 2 ≤ T ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (u n) b).trans (hT n)) 2
      exact mul_le_mul h1 ((hn b).trans (le_abs_self _)) (hs2_nonneg _) (sq_nonneg _)
    calc hs2 (∑ b, u n b • D n b) ≤ (Finset.univ : Finset (Fin q)).card * ∑ b, hs2 (u n b • D n b) :=
          hs2_sum_le _ _
      _ ≤ q * ∑ _b : Fin q, T ^ 2 * |CB| := by
          rw [Finset.card_univ, Fintype.card_fin]
          gcongr with b; exact hs b
      _ = (q : ℝ) ^ 2 * T ^ 2 * |CB| := by simp; ring
  refine ⟨2 * 1 + 2 * ((q : ℝ) ^ 2 * T ^ 2 * |CB|), ?_⟩
  have := hs2_bdd_add (hs2_bdd_of_tendsto h.rem) hlin
  refine this.mono fun n hn => ?_
  simpa using hn

/-- `‖B_a‖²_HS` is eventually bounded. -/
lemma B_hs : ∃ C, ∀ᶠ n in atTop, ∀ a, hs2 (B n a) ≤ C := by
  obtain ⟨CB, hCB⟩ := h.D_hs
  refine ⟨2 * CB + 2 * 1, ?_⟩
  filter_upwards [hCB, eventually_all.2 fun a => hs2_bdd_of_tendsto (h.BD a)] with n h1 h2 a
  have := hs2_add_le (D n a) (B n a - D n a)
  rw [add_sub_cancel] at this
  linarith [h1 a, h2 a]

/-- `‖(I+E)⁻¹ B_a (I+E)⁻¹‖_op → 0`. -/
lemma W_op (a : Fin q) : Tendsto (fun n => ‖(1 + E n)⁻¹ * B n a * (1 + E n)⁻¹‖) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => 4 * ‖B n a‖) atTop (𝓝 0) := by simpa using (h.B_op a).const_mul 4
  refine tendsto_of_abs_le_tendsto hb ?_
  filter_upwards [h.inv_bdd.mono fun n hn => hn.1] with n hn
  rw [abs_of_nonneg (norm_nonneg _)]
  calc ‖(1 + E n)⁻¹ * B n a * (1 + E n)⁻¹‖ ≤ ‖(1 + E n)⁻¹‖ * ‖B n a‖ * ‖(1 + E n)⁻¹‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 2 * ‖B n a‖ * 2 := by gcongr
    _ = 4 * ‖B n a‖ := by ring

/-- `‖(I+E)⁻¹ B_a‖_op → 0`. -/
lemma XB_op (a : Fin q) : Tendsto (fun n => ‖(1 + E n)⁻¹ * B n a‖) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => 2 * ‖B n a‖) atTop (𝓝 0) := by simpa using (h.B_op a).const_mul 2
  refine tendsto_of_abs_le_tendsto hb ?_
  filter_upwards [h.inv_bdd.mono fun n hn => hn.1] with n hn
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (norm_mul_le _ _).trans (by gcongr)

/-- **Estimate (i)**: `‖W'_a - D_a‖_HS → 0`, `W'_a = (I+E)⁻¹B_a(I+E)⁻¹` (`W_sub_eq`, `‖(I+E)⁻¹‖ ≤ 2`). -/
lemma hs2_W_sub (a : Fin q) :
    Tendsto (fun n => hs2 ((1 + E n)⁻¹ * B n a * (1 + E n)⁻¹ - D n a)) atTop (𝓝 0) := by
  obtain ⟨CB, hCB⟩ := h.D_hs
  have hX : ∀ᶠ n in atTop, ‖(1 + E n)⁻¹‖ ≤ 2 := h.inv_bdd.mono fun n hn => hn.1
  have hDa : ∀ᶠ n in atTop, hs2 (D n a) ≤ CB := hCB.mono fun n hn => hn a
  have t1 := tendsto_hs2_mul3 hX hX (h.BD a)
  have t2 := tendsto_hs2_mul3 hX hX (tendsto_hs2_mul_op hDa h.E_op).2
  have t3' : Tendsto (fun n => hs2 (D n a * E n * (1 + E n)⁻¹)) atTop (𝓝 0) := by
    have hb : Tendsto (fun n => 4 * hs2 (D n a * E n)) atTop (𝓝 0) := by
      simpa using (tendsto_hs2_mul_op hDa h.E_op).1.const_mul 4
    refine tendsto_of_abs_le_tendsto hb ?_
    filter_upwards [hX] with n hn
    rw [abs_of_nonneg (hs2_nonneg _)]
    refine (hs2_mul_right _ _).trans ?_
    have : ‖(1 + E n)⁻¹‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 + E n)⁻¹]
    nlinarith [hs2_nonneg (D n a * E n)]
  refine (tendsto_hs2_sub (tendsto_hs2_sub t1 t2) t3').congr' ?_
  filter_upwards [h.inv_bdd.mono fun n hn => hn.2] with n hu
  exact congrArg hs2 (W_sub_eq hu).symm

/-- **The scalar estimate**: `-½tr(W'_aE) + ∑_b u_b ½tr(D_aD_b) → 0` (paper: `tr(W_aE_u) = 2(Γu)_a + o(1)`). -/
lemma scalar (a : Fin q) :
    Tendsto (fun n => -(1 / 2) * ((1 + E n)⁻¹ * B n a * (1 + E n)⁻¹ * E n).trace +
      ∑ b, u n b * ((D n a * D n b).trace / 2)) atTop (𝓝 0) := by
  obtain ⟨CE, hCE⟩ := h.E_hs
  obtain ⟨CB, hCB⟩ := h.D_hs
  have t1 := tendsto_trace_mul_of (h.hs2_W_sub a) hCE
  have t2 := tendsto_trace_mul_of h.rem (hCB.mono fun n hn => hn a)
  have hb := (t1.const_mul (-(1 / 2))).add (t2.const_mul (-(1 / 2)))
  simp only [mul_zero, add_zero] at hb
  refine hb.congr fun n => ?_
  rw [Matrix.sub_mul, trace_sub, Matrix.sub_mul, trace_sub, trace_mul_comm (∑ b, u n b • D n b),
    Finset.mul_sum, trace_sum]
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul]
  rw [trace_mul_comm (E n) (D n a)]
  simp only [mul_sub]
  rw [show ∑ b, u n b * ((D n a * D n b).trace / 2) = (1 / 2) * ∑ x, u n x * (D n a * D n x).trace by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring]
  ring

/-- **Estimate (3)**: `‖∂_kW'_a‖_HS → 0` (`‖Ḃ_{ak}‖_HS → 0`, `‖B_a‖_op → 0`, `‖B_k‖_HS ≤ C`). -/
lemma hs2_dW (a k : Fin q) :
    Tendsto (fun n => hs2 (dWf (1 + E n)⁻¹ (Bd n a k) (B n k) (B n a))) atTop (𝓝 0) := by
  obtain ⟨CB, hCB⟩ := h.B_hs
  have hX : ∀ᶠ n in atTop, ‖(1 + E n)⁻¹‖ ≤ 2 := h.inv_bdd.mono fun n hn => hn.1
  have hXBk : ∀ᶠ n in atTop, hs2 ((1 + E n)⁻¹ * B n k) ≤ 4 * |CB| := by
    filter_upwards [hX, hCB] with n hn hb
    refine (hs2_mul_left _ _).trans ?_
    have : ‖(1 + E n)⁻¹‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 + E n)⁻¹]
    exact mul_le_mul this ((hb k).trans (le_abs_self _)) (hs2_nonneg _) (by norm_num)
  have hXBkX : ∀ᶠ n in atTop, hs2 ((1 + E n)⁻¹ * B n k * (1 + E n)⁻¹) ≤ 16 * |CB| := by
    filter_upwards [hX, hCB] with n hn hb
    refine (hs2_mul3_le' _ _ _).trans ?_
    have : ‖(1 + E n)⁻¹‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 + E n)⁻¹]
    have := hs2_nonneg (B n k)
    calc ‖(1 + E n)⁻¹‖ ^ 2 * ‖(1 + E n)⁻¹‖ ^ 2 * hs2 (B n k) ≤ 4 * 4 * |CB| := by
          gcongr; exact (hb k).trans (le_abs_self _)
      _ = 16 * |CB| := by ring
  have t1 := tendsto_hs2_mul3 hX hX (h.Bd_hs a k)
  have t2 := (tendsto_hs2_mul_op hXBk (h.W_op a)).1
  have t3 := (tendsto_hs2_mul_op hXBkX (h.XB_op a)).2
  refine (tendsto_hs2_sub (tendsto_hs2_sub t1 t2) t3).congr fun n => ?_
  simp only [dWf, Matrix.mul_assoc]

/-- **The derivative of the scalar part**: `½(tr ∂_kW'_a - tr ∂_k((I+E)⁻¹B_a)) + ½tr(D_aD_k) → 0` (paper: the
derivative of `-½tr(W_aE) + (Γu)_a`). -/
lemma dscalar (a k : Fin q) :
    Tendsto (fun n => (1 / 2) * ((dWf (1 + E n)⁻¹ (Bd n a k) (B n k) (B n a)).trace -
      (ivf (1 + E n)⁻¹ (Bd n a k) (B n k) (B n a)).trace) + (D n a * D n k).trace / 2) atTop (𝓝 0) := by
  obtain ⟨CB, hCB⟩ := h.B_hs
  obtain ⟨CD, hCD⟩ := h.D_hs
  obtain ⟨CE, hCE⟩ := h.E_hs
  have hX : ∀ᶠ n in atTop, ‖(1 + E n)⁻¹‖ ≤ 2 := h.inv_bdd.mono fun n hn => hn.1
  -- `‖XṠX‖_HS`, `‖XṠ‖_HS` bounded
  have hXBk : ∀ᶠ n in atTop, hs2 ((1 + E n)⁻¹ * B n k) ≤ 4 * |CB| := by
    filter_upwards [hX, hCB] with n hn hb
    refine (hs2_mul_left _ _).trans ?_
    have : ‖(1 + E n)⁻¹‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 + E n)⁻¹]
    exact mul_le_mul this ((hb k).trans (le_abs_self _)) (hs2_nonneg _) (by norm_num)
  have hXBkX : ∀ᶠ n in atTop, hs2 ((1 + E n)⁻¹ * B n k * (1 + E n)⁻¹) ≤ 16 * |CB| := by
    filter_upwards [hX, hCB] with n hn hb
    refine (hs2_mul3_le' _ _ _).trans ?_
    have : ‖(1 + E n)⁻¹‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 + E n)⁻¹]
    have := hs2_nonneg (B n k)
    calc ‖(1 + E n)⁻¹‖ ^ 2 * ‖(1 + E n)⁻¹‖ ^ 2 * hs2 (B n k) ≤ 4 * 4 * |CB| := by
          gcongr; exact (hb k).trans (le_abs_self _)
      _ = 16 * |CB| := by ring
  have hBkX : ∀ᶠ n in atTop, hs2 (B n k * (1 + E n)⁻¹) ≤ 4 * |CB| := by
    filter_upwards [hX, hCB] with n hn hb
    refine (hs2_mul_right _ _).trans ?_
    have : ‖(1 + E n)⁻¹‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 + E n)⁻¹]
    rw [mul_comm]
    exact mul_le_mul this ((hb k).trans (le_abs_self _)) (hs2_nonneg _) (by norm_num)
  -- the pieces
  have q1 := tendsto_trace_mul_of (h.hs2_W_sub a) (hCB.mono fun n hn => hn k)
  have q2 := tendsto_trace_mul_of (h.BD k) (hCD.mono fun n hn => hn a)
  have p3 := tendsto_trace_mul_of (tendsto_hs2_mul3 hX hX (h.Bd_hs a k)) hCE
  have q4 := tendsto_trace_mul_of ((tendsto_hs2_mul_op hCE (h.W_op a)).2) hXBk
  have q5 := tendsto_trace_mul_of ((tendsto_hs2_mul_op hCE (h.W_op a)).1) hBkX
  have hb := (((((q1.add q2).neg).add q5).sub p3).add q4).const_mul (1 / 2)
  simp only [add_zero, neg_zero, sub_zero, mul_zero] at hb
  refine hb.congr' ?_
  filter_upwards [h.inv_bdd.mono fun n hn => hn.2] with n hu
  set X := (1 + E n)⁻¹ with hXdef
  have hX1 : X * (1 + E n) = 1 := nonsing_inv_mul _ hu
  have hX2 : X = 1 - X * E n := by
    rw [eq_sub_iff_add_eq]
    calc X + X * E n = X * (1 + E n) := by rw [Matrix.mul_add, Matrix.mul_one]
      _ = 1 := hX1
  have e1 : (X * Bd n a k).trace = (X * Bd n a k * X).trace + (X * Bd n a k * X * E n).trace := by
    rw [← trace_add]; congr 1
    calc X * Bd n a k = X * Bd n a k * (X * (1 + E n)) := by rw [hX1, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  have e2 : (X * B n k * X * B n a).trace = (X * B n k * X * B n a * X).trace +
      (X * B n k * X * B n a * X * E n).trace := by
    rw [← trace_add]; congr 1
    calc X * B n k * X * B n a = X * B n k * X * B n a * (X * (1 + E n)) := by rw [hX1, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  have e5 : (X * B n a * (X * B n k * X)).trace = (X * B n a * X * B n k).trace -
      (X * B n a * X * B n k * X * E n).trace := by
    rw [← trace_sub]; congr 1
    calc X * B n a * (X * B n k * X) = X * B n a * X * B n k * X := by simp only [Matrix.mul_assoc]
      _ = X * B n a * X * B n k * (1 - X * E n) := by rw [← hX2]
      _ = _ := by simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have e6 : (X * B n a * X * B n k).trace = ((X * B n a * X - D n a) * B n k).trace +
      ((B n k - D n k) * D n a).trace + (D n a * D n k).trace := by
    rw [Matrix.sub_mul, Matrix.sub_mul, trace_sub, trace_sub, trace_mul_comm (B n k) (D n a),
      trace_mul_comm (D n k) (D n a)]
    ring
  have e7 : (X * B n k * X * B n a * X * E n).trace = (X * B n a * X * E n * (X * B n k)).trace := by
    rw [show X * B n k * X * B n a * X * E n = (X * B n k) * (X * B n a * X * E n) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
  have e8 : (X * B n a * X * B n k * X * E n).trace = (E n * (X * B n a * X) * (B n k * X)).trace := by
    rw [show E n * (X * B n a * X) * (B n k * X) = E n * (X * B n a * X * B n k * X) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
  simp only [dWf, ivf, trace_sub]
  linear_combination (1 / 2 : ℝ) * e1 - (1 / 2 : ℝ) * e2 + (1 / 2 : ℝ) * e5 + (1 / 2 : ℝ) * e6 -
    (1 / 2 : ℝ) * e7 - (1 / 2 : ℝ) * e8

end ScoreSeqHyp

end Core

/-! ### Congruence by `Q` -/

section Congr

variable {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}

/-- `(QPQᵀ)⁻¹ = Q⁻ᵀP⁻¹Q⁻¹`. -/
lemma inv_cj (P : Matrix (Fin k) (Fin k) ℝ) : (Q * P * Qᵀ)⁻¹ = (Q⁻¹)ᵀ * P⁻¹ * Q⁻¹ := by
  rw [inv_congr_eq, transpose_nonsing_inv]

variable (hQ : IsUnit Q.det)
include hQ

lemma cancel_l (M : Matrix (Fin k) (Fin k) ℝ) : Q⁻¹ * (Q * M) = M := by
  rw [← Matrix.mul_assoc, nonsing_inv_mul _ hQ, Matrix.one_mul]

lemma cancel_r (M : Matrix (Fin k) (Fin k) ℝ) : Qᵀ * ((Q⁻¹)ᵀ * M) = M := by
  rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, nonsing_inv_mul _ hQ, Matrix.transpose_one, Matrix.one_mul]

lemma cancel_r' : Qᵀ * (Q⁻¹)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, nonsing_inv_mul _ hQ, Matrix.transpose_one]

/-- `(QPQᵀ)⁻¹(QBQᵀ)(QPQᵀ)⁻¹ = Q⁻ᵀ(P⁻¹BP⁻¹)Q⁻¹`. -/
lemma W_cj (P B : Matrix (Fin k) (Fin k) ℝ) :
    (Q * P * Qᵀ)⁻¹ * (Q * B * Qᵀ) * (Q * P * Qᵀ)⁻¹ = (Q⁻¹)ᵀ * (P⁻¹ * B * P⁻¹) * Q⁻¹ := by
  rw [inv_cj]
  simp only [Matrix.mul_assoc, cancel_l hQ, cancel_r hQ]

/-- `dirMat (wDer (QPQᵀ) (QBQᵀ) S' A') v = Q⁻ᵀ dWf(P⁻¹, Ȧ, Ṡ, B) Q⁻¹` when `Ṡ`, `Ȧ` are congruent. -/
lemma dirMat_wDer_cj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P B Sd Ad : Matrix (Fin k) (Fin k) ℝ)
    {S' A' : Fin k → Fin k → E →L[ℝ] ℝ} {v : E} (hS : dirMat S' v = Q * Sd * Qᵀ) (hA : dirMat A' v = Q * Ad * Qᵀ) :
    dirMat (wDer (Q * P * Qᵀ) (Q * B * Qᵀ) S' A') v = (Q⁻¹)ᵀ * dWf P⁻¹ Ad Sd B * Q⁻¹ := by
  rw [dirMat_wDer, hS, hA, inv_cj, dWf]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, cancel_l hQ, cancel_r hQ]

/-- `tr dirMat (ivaDer (QPQᵀ) (QBQᵀ) S' A') v = tr ivf(P⁻¹, Ȧ, Ṡ, B)`. -/
lemma trace_dirMat_ivaDer_cj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P B Sd Ad : Matrix (Fin k) (Fin k) ℝ) {S' A' : Fin k → Fin k → E →L[ℝ] ℝ} {v : E}
    (hS : dirMat S' v = Q * Sd * Qᵀ) (hA : dirMat A' v = Q * Ad * Qᵀ) :
    (dirMat (ivaDer (Q * P * Qᵀ) (Q * B * Qᵀ) S' A') v).trace = (ivf P⁻¹ Ad Sd B).trace := by
  rw [dirMat_ivaDer, hS, hA, inv_cj]
  have e : (Q⁻¹)ᵀ * P⁻¹ * Q⁻¹ * (Q * Ad * Qᵀ) - (Q⁻¹)ᵀ * P⁻¹ * Q⁻¹ * (Q * Sd * Qᵀ) * ((Q⁻¹)ᵀ * P⁻¹ * Q⁻¹) *
      (Q * B * Qᵀ) = (Q⁻¹)ᵀ * (ivf P⁻¹ Ad Sd B * Qᵀ) := by
    rw [ivf]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, cancel_l hQ, cancel_r hQ]
  rw [e, trace_mul_comm, Matrix.mul_assoc, cancel_r' hQ, Matrix.mul_one]

/-- `tr(Q⁻ᵀMQ⁻¹) = tr(M H)`, `H = Q⁻¹Q⁻ᵀ`. -/
lemma trace_cj_inv (M : Matrix (Fin k) (Fin k) ℝ) :
    ((Q⁻¹)ᵀ * M * Q⁻¹).trace = (M * (Q⁻¹ * (Q⁻¹)ᵀ)).trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm]

/-- `Q⁻¹Q⁻ᵀ - I = Q⁻¹((QQᵀ)⁻¹ - I)Q`, so `tr((Q⁻¹Q⁻ᵀ - I)²) = tr(((QQᵀ)⁻¹ - I)²)`. -/
lemma trace_H_sub_sq : ((Q⁻¹ * (Q⁻¹)ᵀ - 1) * (Q⁻¹ * (Q⁻¹)ᵀ - 1)).trace =
    (((Q * Qᵀ)⁻¹ - 1) * ((Q * Qᵀ)⁻¹ - 1)).trace := by
  have hG : (Q * Qᵀ)⁻¹ = (Q⁻¹)ᵀ * Q⁻¹ := by rw [Matrix.mul_inv_rev, transpose_nonsing_inv]
  have e : Q⁻¹ * (Q⁻¹)ᵀ - 1 = Q⁻¹ * ((Q * Qᵀ)⁻¹ - 1) * Q := by
    rw [hG, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, nonsing_inv_mul _ hQ]
    simp only [Matrix.mul_assoc, nonsing_inv_mul _ hQ, Matrix.mul_one]
  rw [e]
  have e2 : Q⁻¹ * ((Q * Qᵀ)⁻¹ - 1) * Q * (Q⁻¹ * ((Q * Qᵀ)⁻¹ - 1) * Q) =
      Q⁻¹ * (((Q * Qᵀ)⁻¹ - 1) * ((Q * Qᵀ)⁻¹ - 1) * Q) := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q, mul_nonsing_inv _ hQ, Matrix.one_mul]
  rw [e2, trace_mul_comm, Matrix.mul_assoc, mul_nonsing_inv _ hQ, Matrix.mul_one]

end Congr

/-! ### The fields in the coordinates of the representation at `η*`, and the base point -/

section Rep

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  {C : CovData m q N} {F' : FinRep q N m} {V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- The matrix `Q = Σ₀^{-1/2}V'`. -/
noncomputable def qMat (C : CovData m q N) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) :
    Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  C.wh n C.η₀ * V' n

lemma isUnit_qMat (hW : F'.WhitensAt C.Sig V') (n : ℕ) : IsUnit (qMat C V' n).det := by
  rw [qMat, det_mul]; exact (C.isUnit_det_wh n C.η₀).mul (hW n).1

/-- `S(u) = Q(I + E'ᵤ)Qᵀ`. -/
lemma St_rep (hW : F'.WhitensAt C.Sig V') (n : ℕ) (u : Fin q → ℝ) :
    C.St n u F'.η₀ = qMat C V' n * (1 + F'.E n u) * (qMat C V' n)ᵀ := by
  rw [CovData.St, sig_eq_of_whitensAt hW n u, qMat]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- `Aₐ(u) = QB'ₐ(u)Qᵀ`. -/
lemma A_rep (n : ℕ) (a : Fin q) (u : Fin q → ℝ) :
    C.wh n C.η₀ * DσOf F' V' n a u * (C.wh n C.η₀)ᵀ = qMat C V' n * DeriveSup.repBu F' n a u * (qMat C V' n)ᵀ := by
  simp only [DσOf, DeriveSup.repBu, qMat, Matrix.transpose_mul, Matrix.mul_assoc]; rfl

/-- A combination `∑ⱼ PcⱼPdⱼ gⱼ` with `P = QΦᵀ` is `QΦᵀdiag(g)ΦQᵀ`. -/
lemma dirMat_sum_rep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (L : Fin (F'.K n) → E →L[ℝ] ℝ) (v : E) :
    dirMat (fun c d => ∑ j, (pMatR C F' V' n c j * pMatR C F' V' n d j) • L j) v =
      qMat C V' n * symMat (F'.Φ n) (fun j => L j v) * (qMat C V' n)ᵀ := by
  have e : qMat C V' n * symMat (F'.Φ n) (fun j => L j v) * (qMat C V' n)ᵀ =
      cj (qMat C V' n) (symMat (F'.Φ n) (fun j => L j v)) := rfl
  rw [e, cj_symMat_eq]
  ext c d
  rw [mul_diagonal_mul_transpose_apply]
  simp [dirMat, pMatR, qMat, Matrix.mul_assoc]

lemma dirMat_SOf (n : ℕ) (u : Fin q → ℝ) (v : Fin q → ℝ) :
    dirMat (SOf C F' V' n u) v = qMat C V' n * symMat (F'.Φ n) (fun j => F'.Dr n u F'.η₀ j v) *
      (qMat C V' n)ᵀ :=
  dirMat_sum_rep n _ v

lemma dirMat_AOf (n : ℕ) (a : Fin q) (u : Fin q → ℝ) (v : Fin q → ℝ) :
    dirMat (AOf C F' V' n a u) v = qMat C V' n * symMat (F'.Φ n) (fun j => F'.D2r n a u F'.η₀ j v) *
      (qMat C V' n)ᵀ :=
  dirMat_sum_rep n _ v

/-- The derivative matrices at `η*` in the coordinates of the representation: `Σ'ₐ(η*) = V'D'ₐV'ᵀ` (`C.IsDeriv`,
uniqueness of derivatives, (E) at `(0,η*)`). -/
lemma dSig_eq_rep (hd : C.IsDeriv) (hW : F'.WhitensAt C.Sig V') {n : ℕ} (hE : F'.Ept n 0 F'.η₀) (a : Fin q) :
    C.dSig n F'.η₀ a = V' n * F'.D n a * (V' n)ᵀ := by
  have h1 := DeriveSup.hasDerivAt_sig_dir (V' n) (F'.Φ n) (fun v => C.Sig n v F'.η₀) (fun v => F'.r n v F'.η₀)
    (F'.Dr n 0 F'.η₀) 0 a (fun v => sig_eq_rep hW n v) (fun j => (hE j).1)
  simp only [zero_add] at h1
  exact (hd n F'.η₀ a).unique h1

/-- `Γₙ(η*)ₐᵦ = ½tr(D'ₐD'ᵦ)`. -/
lemma info_rep (hW : F'.WhitensAt C.Sig V') {n : ℕ} (h : ∀ a, C.dSig n F'.η₀ a = V' n * F'.D n a * (V' n)ᵀ)
    (a b : Fin q) : C.info n F'.η₀ a b = (F'.D n a * F'.D n b).trace / 2 := by
  have hS : C.Sig n 0 F'.η₀ = V' n * 1 * (V' n)ᵀ := by
    rw [sig_eq_of_whitensAt hW n 0, F'.E_zero, add_zero]
  rw [CovData.info, of_apply, hS, h a, h b, DeriveSup.trace_congr_inv (hW n).1]
  simp

/-- **The base matrix of `htrM`**: `W⁻ᵀD'(η)W⁻¹ = S₀⁻¹(Σ₀^{-1/2}Σ'(η)Σ₀^{-1/2})S₀⁻¹`, `S₀ = Σ₀^{-1/2}Σₙ(0,η)Σ₀^{-1/2}`. -/
lemma W_inv_Dw (C : CovData m q N) (n : ℕ) (η : N) (a : Fin q) :
    ((C.W n η)⁻¹)ᵀ * C.Dw n η a * (C.W n η)⁻¹ =
      (C.St n 0 η)⁻¹ * (C.wh n C.η₀ * C.dSig n η a * (C.wh n C.η₀)ᵀ) * (C.St n 0 η)⁻¹ := by
  have hSt : C.St n 0 η = C.W n η * (C.W n η)ᵀ := (C.W_mul_transpose n η).symm
  have k1 : ∀ M, (C.W n η)⁻¹ * (C.wh n C.η₀ * M) = C.wh n η * M := fun M => by
    rw [C.W_inv, ← Matrix.mul_assoc, Matrix.mul_assoc (C.wh n η), nonsing_inv_mul _ (C.isUnit_det_wh n C.η₀),
      Matrix.mul_one]
  have k2 : ∀ M, (C.wh n C.η₀)ᵀ * (((C.W n η)⁻¹)ᵀ * M) = (C.wh n η)ᵀ * M := fun M => by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, C.W_inv, Matrix.mul_assoc (C.wh n η),
      nonsing_inv_mul _ (C.isUnit_det_wh n C.η₀), Matrix.mul_one]
  rw [hSt, Matrix.mul_inv_rev, ← transpose_nonsing_inv, CovData.Dw]
  simp only [Matrix.mul_assoc, k1, k2]

/-- **The base trace of `hshift`**: `tr(S₀⁻¹Σ₀^{-1/2}Σ'(η)Σ₀^{-1/2}) = tr D'(η)`. -/
lemma trace_St_inv_A (C : CovData m q N) (n : ℕ) (η : N) (a : Fin q) :
    ((C.St n 0 η)⁻¹ * (C.wh n C.η₀ * C.dSig n η a * (C.wh n C.η₀)ᵀ)).trace = (C.Dw n η a).trace := by
  have hSt : C.St n 0 η = C.W n η * (C.W n η)ᵀ := (C.W_mul_transpose n η).symm
  have k1 : ∀ M, (C.W n η)⁻¹ * (C.wh n C.η₀ * M) = C.wh n η * M := fun M => by
    rw [C.W_inv, ← Matrix.mul_assoc, Matrix.mul_assoc (C.wh n η), nonsing_inv_mul _ (C.isUnit_det_wh n C.η₀),
      Matrix.mul_one]
  rw [hSt, Matrix.mul_inv_rev, ← transpose_nonsing_inv, CovData.Dw]
  simp only [Matrix.mul_assoc, k1]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.transpose_mul, C.W_inv, Matrix.mul_assoc (C.wh n η), nonsing_inv_mul _ (C.isUnit_det_wh n C.η₀),
    Matrix.mul_one]

end Rep

/-! ### The hypotheses of the estimates from the local hypotheses at `η*` -/

section Local

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {F : FinRep q N m}

/-- The second-derivative matrices `Ḃ_{ak}(u) = Φᵀdiag(∂_k∂_a r_{u,η₀})Φ`. -/
noncomputable def repBd (F : FinRep q N m) (n : ℕ) (a k : Fin q) (u : Fin q → ℝ) :
    Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  symMat (F.Φ n) (fun j => F.D2r n a u F.η₀ j (Pi.single k 1))

/-- **The estimates' hypotheses from the local hypotheses** (`F.LocalM`: (F2)–(F4), (E) on balls) along a bounded
sequence: (H1), (H2), (S1), `tendsto_trace_Bu_sub_D`, (F2) for `‖B'ₐ(u)‖_op`, and (E), (F3), (F4) for `Ḃ'`. -/
theorem scoreSeqHyp_of_local (hL : F.LocalM) (u : ℕ → Fin q → ℝ) {T : ℝ} (hu : ∀ n, ‖u n‖ ≤ T) :
    ScoreSeqHyp (fun n => F.E n (u n)) (fun n a => DeriveSup.repBu F n a (u n)) F.D (fun n a k => repBd F n a k (u n))
      u := by
  have hT : 0 ≤ T := (norm_nonneg _).trans (hu 0)
  obtain ⟨hF2, h3, h4, hE⟩ := hL
  refine ⟨fun n => F.E_symm n (u n), F.H1 ⟨hF2, h3, h4, hE⟩ u ⟨T, hu⟩, ?_, ⟨T, hu⟩, ?_, fun a => ?_, fun a => ?_,
    fun a k => ?_⟩
  · refine (F.H2 ⟨hF2, h3, h4, hE⟩ u ⟨T, hu⟩).congr fun n => ?_
    have hs : (AsymptoticStats.gRem F.E F.D n (u n))ᵀ = AsymptoticStats.gRem F.E F.D n (u n) := by
      rw [AsymptoticStats.gRem, Matrix.transpose_sub, F.E_symm, AsymptoticStats.gLin_transpose F.D_symm]
    rw [← hs2_of_symm hs]; rfl
  · obtain ⟨C, hC⟩ := F.trace_D_sq_le h3 h4 (hE 0)
    exact ⟨C, hC.mono fun n hn a => by rw [hs2_of_symm (F.D_symm n a)]; exact hn a⟩
  · refine (DeriveSup.tendsto_trace_Bu_sub_D F ⟨hF2, h3, h4, hE⟩ u hu a).congr fun n => ?_
    rw [hs2_of_symm (by rw [Matrix.transpose_sub, DeriveSup.repBu_symm, F.D_symm])]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hF2 T (ε / 2) (by linarith))
    refine ⟨N₀, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have := (norm_symMat_le_sig (F.Φ n) (F.Φ_iso n) _).trans (hN₀ n hn (u n) (hu n) F.η₀ rfl a)
    exact lt_of_le_of_lt this (by linarith)
  · have h4' : Tendsto (fun n => ∑ j, (F.M n a j ^ 4 + F.M n k j ^ 4) / 2 * F.μ n j) atTop (𝓝 0) := by
      have := ((h4.2.2.1 a).add (h4.2.2.1 k)).div_const 2
      simp only [zero_add, zero_div] at this
      refine this.congr fun n => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    refine squeeze_zero' (Eventually.of_forall fun n => hs2_nonneg _) ?_ h4'
    filter_upwards [h3, hE T] with n h3n hEn
    have hμ : ∀ j, 0 ≤ F.μ n j := fun j => F.μ_nonneg_of_F3 h3n j
    have hEu := hEn (u n) (mem_closedBall_zero_iff.2 (hu n)) F.η₀ rfl
    rw [repBd, hs2_of_symm (symMat_transpose _ _)]
    refine (trace_symMat_sq_le _ (F.Φ_iso n) _).trans (((h3n _).1).trans (Finset.sum_le_sum fun j _ => ?_))
    have hb := (hEu j).2.2.2 a k
    have hMa := h4.1 n a j
    have hMk := h4.1 n k j
    have hsq : F.D2r n a (u n) F.η₀ j (Pi.single k 1) ^ 2 ≤ (F.M n a j * F.M n k j) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have h2 : (F.M n a j * F.M n k j) ^ 2 ≤ (F.M n a j ^ 4 + F.M n k j ^ 4) / 2 := by
      nlinarith [sq_nonneg (F.M n a j ^ 2 - F.M n k j ^ 2)]
    exact mul_le_mul_of_nonneg_right (hsq.trans h2) (hμ j)

end Local

/-! ### The change of base: bounds from (c) at `η*` -/

section Base

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  {C : CovData m q N} {F' : FinRep q N m} {V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- `S₀ = QQᵀ` (`S₀ = Σ₀^{-1/2}Σₙ(0,η*)Σ₀^{-1/2}`). -/
lemma St0_rep (hW : F'.WhitensAt C.Sig V') (n : ℕ) :
    C.St n 0 F'.η₀ = qMat C V' n * (qMat C V' n)ᵀ := by
  rw [St_rep hW, F'.E_zero, add_zero, Matrix.mul_one]

/-- **The change-of-base bounds** from (c) at `η*` (`NuisCondEigen`: `c₁I ⪯ WWᵀ`, `tr((WWᵀ - I)²) ≤ C'`): eventually
`‖Q⁻¹‖ ≤ K` and `‖Q⁻¹Q⁻ᵀ - I‖²_HS ≤ C_H`. -/
lemma base_bounds (hW : F'.WhitensAt C.Sig V') (hη : NuisCondEigen C F'.η₀) :
    ∃ K CH : ℝ, ∀ᶠ n in atTop, ‖(qMat C V' n)⁻¹‖ ≤ K ∧
      hs2 ((qMat C V' n)⁻¹ * ((qMat C V' n)⁻¹)ᵀ - 1) ≤ CH := by
  obtain ⟨c₁, C₁, hc₁, hspec⟩ := hη.hspec
  obtain ⟨C', hC'⟩ := hη.htrF
  refine ⟨√(c₁⁻¹), c₁⁻¹ ^ 2 * C', ?_⟩
  filter_upwards [hspec, hC'] with n hn hCn
  set Q := qMat C V' n with hQdef
  have hQ : IsUnit Q.det := isUnit_qMat hW n
  have hS0 : C.W n F'.η₀ * (C.W n F'.η₀)ᵀ = Q * Qᵀ := by
    rw [C.W_mul_transpose, ← St0_rep hW n]; rfl
  set S0 := Q * Qᵀ with hS0def
  have hSs : (S0 - 1)ᵀ = S0 - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hS0def, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hH := AsymptoticStats.isHermitian_of_transpose_eq hSs
  have heig : ∀ i, c₁ ≤ 1 + hH.eigenvalues i := fun i =>
    (AsymptoticStats.eigenvalues_one_add_mem_of_quad hH (c := c₁) (C := C₁) (fun x => by
      rw [add_sub_cancel, ← hS0]; exact hn x) i).1
  have hinv : ‖S0⁻¹‖ ≤ c₁⁻¹ := by
    have := norm_inv_one_add_le hH hc₁ heig
    rwa [add_sub_cancel] at this
  have hG : S0⁻¹ = (Q⁻¹)ᵀ * Q⁻¹ := by rw [hS0def, Matrix.mul_inv_rev, transpose_nonsing_inv]
  constructor
  · rw [Real.le_sqrt (norm_nonneg _) (by positivity), sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      conjTranspose_eq_transpose_of_trivial, ← hG]
    exact hinv
  · have hHs : (Q⁻¹ * (Q⁻¹)ᵀ - 1)ᵀ = Q⁻¹ * (Q⁻¹)ᵀ - 1 := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hSis : (S0⁻¹ - 1)ᵀ = S0⁻¹ - 1 := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, transpose_nonsing_inv, hS0def, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    have hu : IsUnit S0.det := by rw [hS0def, det_mul, det_transpose]; exact hQ.mul hQ
    rw [hs2_of_symm hHs, trace_H_sub_sq hQ, ← hS0def, ← hs2_of_symm hSis]
    have e : S0⁻¹ - 1 = S0⁻¹ * (1 - S0) := by rw [Matrix.mul_sub, Matrix.mul_one, nonsing_inv_mul _ hu]
    rw [e]
    refine (hs2_mul_left _ _).trans ?_
    have h1 : hs2 (1 - S0) ≤ C' := by
      rw [← hs2_neg, neg_sub, hs2_of_symm hSs, ← hS0]; exact hCn
    have h2 : ‖S0⁻¹‖ ^ 2 ≤ c₁⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hinv 2
    exact mul_le_mul h2 h1 (hs2_nonneg _) (by positivity)

/-- `Σ₀^{-1/2}(V'D'V'ᵀ)Σ₀^{-1/2} = QD'Qᵀ`. -/
lemma wh_V_rep (n : ℕ) (M : Matrix (Fin (m n)) (Fin (m n)) ℝ) :
    C.wh n C.η₀ * (V' n * M * (V' n)ᵀ) * (C.wh n C.η₀)ᵀ = qMat C V' n * M * (qMat C V' n)ᵀ := by
  simp only [qMat, Matrix.transpose_mul, Matrix.mul_assoc]

/-- **The base matrix in the coordinates of `η*`**: `W⁻ᵀD'(η*)W⁻¹ = Q⁻ᵀD'Q⁻¹` (`D'` of the representation). -/
lemma base_matrix (hW : F'.WhitensAt C.Sig V') {n : ℕ}
    (hdS : ∀ a, C.dSig n F'.η₀ a = V' n * F'.D n a * (V' n)ᵀ) (a : Fin q) :
    ((C.W n F'.η₀)⁻¹)ᵀ * C.Dw n F'.η₀ a * (C.W n F'.η₀)⁻¹ =
      ((qMat C V' n)⁻¹)ᵀ * F'.D n a * (qMat C V' n)⁻¹ := by
  rw [W_inv_Dw, hdS a, wh_V_rep, St_rep hW, F'.E_zero, add_zero, W_cj (isUnit_qMat hW n)]
  simp

/-- **The base trace in the coordinates of `η*`**: `tr D'(η*) = tr D'` (`D'` of the representation). -/
lemma base_trace (hW : F'.WhitensAt C.Sig V') {n : ℕ}
    (hdS : ∀ a, C.dSig n F'.η₀ a = V' n * F'.D n a * (V' n)ᵀ) (a : Fin q) :
    (C.Dw n F'.η₀ a).trace = (F'.D n a).trace := by
  rw [← trace_St_inv_A, hdS a, wh_V_rep, St_rep hW, F'.E_zero, add_zero, congr_score_trace (isUnit_qMat hW n)]
  simp

end Base

/-! ### Assembly -/

section Assembly

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  {C : CovData m q N} {F' : FinRep q N m} {V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- `uₙ xₙ → 0` for bounded `uₙ` and `xₙ → 0`. -/
lemma tendsto_bdd_mul {u x : ℕ → ℝ} {T : ℝ} (hu : ∀ n, |u n| ≤ T) (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun n => u n * x n) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => T * |x n|) atTop (𝓝 0) := by simpa using hx.abs.const_mul T
  refine tendsto_of_abs_le_tendsto hb (Eventually.of_forall fun n => ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hu n) (abs_nonneg _)

/-- `|tr(MM)| ≤ ‖M‖²_HS`. -/
lemma abs_trace_mul_self_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : |(M * M).trace| ≤ hs2 M :=
  (abs_trace_mul_le_hs2' M M).trans (le_of_eq (Real.mul_self_sqrt (hs2_nonneg M)))

/-- **The four score-remainder quantities of `ScoreHSBounds` tend to zero along every bounded sequence**, from the
representation at `η*` (`F'.WhitensAt`, `F'.LocalM`), `C.IsDeriv`, (c) at `η*` (`NuisCondEigen`) and (c1). -/
theorem seq_bounds (hd : C.IsDeriv) (hW : F'.WhitensAt C.Sig V') (hL : F'.LocalM)
    (hη : NuisCondEigen C F'.η₀)
    (hc1 : ∀ i j, Tendsto (fun n => C.info n F'.η₀ i j - C.info n C.η₀ i j) atTop (𝓝 0))
    (u : ℕ → Fin q → ℝ) {T : ℝ} (hu : ∀ n, ‖u n‖ ≤ T) (a : Fin q) :
    Tendsto (fun n => (C.scoreMq n (u n) F'.η₀ a (DσOf F' V' n a (u n)) *
        C.scoreMq n (u n) F'.η₀ a (DσOf F' V' n a (u n))).trace) atTop (𝓝 0) ∧
    Tendsto (fun n => C.scoreC n (u n) F'.η₀ a (DσOf F' V' n a (u n))) atTop (𝓝 0) ∧
    ∀ k, Tendsto (fun n =>
      (dirMat (wDer (C.St n (u n) F'.η₀) (C.wh n C.η₀ * DσOf F' V' n a (u n) * (C.wh n C.η₀)ᵀ)
          (SOf C F' V' n (u n)) (AOf C F' V' n a (u n))) (Pi.basisFun ℝ (Fin q) k) *
        dirMat (wDer (C.St n (u n) F'.η₀) (C.wh n C.η₀ * DσOf F' V' n a (u n) * (C.wh n C.η₀)ᵀ)
          (SOf C F' V' n (u n)) (AOf C F' V' n a (u n))) (Pi.basisFun ℝ (Fin q) k)).trace) atTop (𝓝 0) ∧
      Tendsto (fun n => cDer (C.St n (u n) F'.η₀) (C.wh n C.η₀ * DσOf F' V' n a (u n) * (C.wh n C.η₀)ᵀ)
          (SOf C F' V' n (u n)) (AOf C F' V' n a (u n))
          (rowCLM (gInfo (fun n a => C.Dw n C.η₀ a) n) a) (Pi.basisFun ℝ (Fin q) k)) atTop (𝓝 0) := by
  have hS := scoreSeqHyp_of_local hL u hu
  obtain ⟨K, CH, hKb⟩ := base_bounds hW hη
  have hK1 : ∀ᶠ n in atTop, ‖((qMat C V' n)⁻¹)ᵀ‖ ≤ K := hKb.mono fun n hn => by rw [norm_transpose']; exact hn.1
  have hK2 : ∀ᶠ n in atTop, ‖(qMat C V' n)⁻¹‖ ≤ K := hKb.mono fun n hn => hn.1
  have hCH : ∀ᶠ n in atTop, hs2 ((qMat C V' n)⁻¹ * ((qMat C V' n)⁻¹)ᵀ - 1) ≤ CH := hKb.mono fun n hn => hn.2
  have hdS : ∀ᶠ n in atTop, ∀ b, C.dSig n F'.η₀ b = V' n * F'.D n b * (V' n)ᵀ := by
    filter_upwards [hL.2.2.2 0] with n hn b
    exact dSig_eq_rep hd hW (hn 0 (Metric.mem_closedBall_self le_rfl) F'.η₀ rfl) b
  have hU : ∀ᶠ n in atTop, IsUnit (1 + F'.E n (u n)).det := hS.inv_bdd.mono fun n hn => hn.2
  obtain ⟨T', hT'⟩ := hS.u_bdd
  have hub : ∀ n b, |u n b| ≤ T' := fun n b => (norm_le_pi_norm (u n) b).trans (hT' n)
  -- the score matrix in the coordinates of `η*`
  have eW : ∀ n, C.scoreW n (u n) F'.η₀ (DσOf F' V' n a (u n)) = ((qMat C V' n)⁻¹)ᵀ *
      ((1 + F'.E n (u n))⁻¹ * DeriveSup.repBu F' n a (u n) * (1 + F'.E n (u n))⁻¹) * (qMat C V' n)⁻¹ := fun n => by
    rw [CovData.scoreW, St_rep hW, A_rep, W_cj (isUnit_qMat hW n)]
  -- (f1)
  have hM0 : Tendsto (fun n => hs2 (((C.W n F'.η₀)⁻¹)ᵀ * C.Dw n F'.η₀ a * (C.W n F'.η₀)⁻¹ - C.Dw n C.η₀ a))
      atTop (𝓝 0) := by
    refine (hη.htrM a).congr fun n => (hs2_of_symm ?_).symm
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      C.Dw_symm, C.Dw_symm, Matrix.mul_assoc]
  have hMq : Tendsto (fun n => hs2 (C.scoreMq n (u n) F'.η₀ a (DσOf F' V' n a (u n)))) atTop (𝓝 0) := by
    refine (tendsto_hs2_add (tendsto_hs2_mul3 hK1 hK2 (hS.hs2_W_sub a)) hM0).congr' ?_
    filter_upwards [hdS] with n hn
    rw [CovData.scoreMq, eW, base_matrix hW hn]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  refine ⟨tendsto_of_abs_le_tendsto hMq (Eventually.of_forall fun n => abs_trace_mul_self_le _), ?_, fun k => ?_⟩
  · -- (f2)
    have t1 := (tendsto_trace_mul_of (hS.hs2_W_sub a) hCH).const_mul (1 / 2)
    have t2 := (hη.hshift a).const_mul (-(1 / 2))
    have t3 := hS.scalar a
    have t4 : Tendsto (fun n => ∑ b, u n b * (C.info n C.η₀ a b - C.info n F'.η₀ a b)) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun b _ =>
        tendsto_bdd_mul (fun n => hub n b) ((hc1 a b).neg)
      simpa [neg_sub] using this
    have hb := ((t1.add t2).add t3).add t4
    simp only [mul_zero, add_zero] at hb
    refine hb.congr' ?_
    filter_upwards [hdS, hU] with n hn hun
    set X := (1 + F'.E n (u n))⁻¹
    set Qi := (qMat C V' n)⁻¹
    have hX1 : X * (1 + F'.E n (u n)) = 1 := nonsing_inv_mul _ hun
    have eB : (X * DeriveSup.repBu F' n a (u n)).trace = (X * DeriveSup.repBu F' n a (u n) * X).trace +
        (X * DeriveSup.repBu F' n a (u n) * X * F'.E n (u n)).trace := by
      rw [← trace_add]; congr 1
      calc X * DeriveSup.repBu F' n a (u n) = X * DeriveSup.repBu F' n a (u n) * (X * (1 + F'.E n (u n))) := by
            rw [hX1, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
    have eA : ((C.St n (u n) F'.η₀)⁻¹ * (C.wh n C.η₀ * DσOf F' V' n a (u n) * (C.wh n C.η₀)ᵀ)).trace =
        (X * DeriveSup.repBu F' n a (u n)).trace := by
      rw [St_rep hW, A_rep, congr_score_trace (isUnit_qMat hW n)]
    have eG : (gInfo (fun n a => C.Dw n C.η₀ a) n *ᵥ u n) a = ∑ b, u n b * C.info n C.η₀ a b := by
      rw [← C.info_eq]; simp [mulVec, dotProduct, mul_comm]
    have eI : ∀ b, C.info n F'.η₀ a b = (F'.D n a * F'.D n b).trace / 2 := fun b => info_rep hW hn a b
    have eM := base_matrix hW hn a
    have eT := base_trace hW hn a
    rw [CovData.scoreC, eW, eA, eG, eM, eT, trace_cj_inv (isUnit_qMat hW n), trace_cj_inv (isUnit_qMat hW n)]
    simp only [eI]
    rw [eB]
    simp only [Matrix.sub_mul, Matrix.mul_one, trace_sub, mul_sub, Finset.sum_sub_distrib]
    ring
  · -- (f3), (f4)
    have hv : (Pi.basisFun ℝ (Fin q) k) = Pi.single k 1 := Pi.basisFun_apply ℝ (Fin q) k
    have eD : ∀ n, dirMat (wDer (C.St n (u n) F'.η₀) (C.wh n C.η₀ * DσOf F' V' n a (u n) * (C.wh n C.η₀)ᵀ)
          (SOf C F' V' n (u n)) (AOf C F' V' n a (u n))) (Pi.basisFun ℝ (Fin q) k) =
        ((qMat C V' n)⁻¹)ᵀ * dWf (1 + F'.E n (u n))⁻¹ (repBd F' n a k (u n)) (DeriveSup.repBu F' n k (u n))
          (DeriveSup.repBu F' n a (u n)) * (qMat C V' n)⁻¹ := fun n => by
      rw [St_rep hW, A_rep, hv]
      exact dirMat_wDer_cj (isUnit_qMat hW n) _ _ _ _ (dirMat_SOf n (u n) _) (dirMat_AOf n a (u n) _)
    have hdW : Tendsto (fun n => hs2 (dirMat (wDer (C.St n (u n) F'.η₀)
        (C.wh n C.η₀ * DσOf F' V' n a (u n) * (C.wh n C.η₀)ᵀ) (SOf C F' V' n (u n)) (AOf C F' V' n a (u n)))
          (Pi.basisFun ℝ (Fin q) k))) atTop (𝓝 0) :=
      (tendsto_hs2_mul3 hK1 hK2 (hS.hs2_dW a k)).congr fun n => by rw [eD]
    refine ⟨tendsto_of_abs_le_tendsto hdW (Eventually.of_forall fun n => abs_trace_mul_self_le _), ?_⟩
    have t1 := (tendsto_trace_mul_of (hS.hs2_dW a k) hCH).const_mul (1 / 2)
    have t2 := hS.dscalar a k
    have t3 := (hc1 a k).neg
    have hb := (t1.add t2).add t3
    simp only [mul_zero, add_zero, neg_zero] at hb
    refine hb.congr' ?_
    filter_upwards [hdS] with n hn
    have eI : C.info n F'.η₀ a k = (F'.D n a * F'.D n k).trace / 2 := info_rep hW hn a k
    have eV : (dirMat (ivaDer (C.St n (u n) F'.η₀) (C.wh n C.η₀ * DσOf F' V' n a (u n) * (C.wh n C.η₀)ᵀ)
        (SOf C F' V' n (u n)) (AOf C F' V' n a (u n))) (Pi.basisFun ℝ (Fin q) k)).trace =
        (ivf (1 + F'.E n (u n))⁻¹ (repBd F' n a k (u n)) (DeriveSup.repBu F' n k (u n))
          (DeriveSup.repBu F' n a (u n))).trace := by
      rw [St_rep hW, A_rep, hv]
      exact trace_dirMat_ivaDer_cj (isUnit_qMat hW n) _ _ _ _ (dirMat_SOf n (u n) _) (dirMat_AOf n a (u n) _)
    have eL : rowCLM (gInfo (fun n a => C.Dw n C.η₀ a) n) a (Pi.basisFun ℝ (Fin q) k) = C.info n C.η₀ a k := by
      rw [rowCLM_apply, hv, mulVec_single_one, ← C.info_eq]; rfl
    simp only [cDer, add_apply, sub_apply, smul_apply, trDer_apply, Matrix.one_mul, smul_eq_mul]
    rw [eD, eV, eL, trace_cj_inv (isUnit_qMat hW n), eI]
    simp only [Matrix.mul_sub, Matrix.mul_one, trace_sub]
    ring

/-- **`ScoreHSBounds` at `η*` from a representation at `η*`** (`F'.WhitensAt C.Sig V'`, `F'.LocalM`), `C.IsDeriv`,
(c) at `η*` in `W`-invariant form (`NuisCondEigen C η*`) and (c1): the four quantities tend to zero along every
sequence in the cube (`seq_bounds`), hence uniformly (`unif_of_seq`), with a common rate (`exists_rate_of_unif`). -/
theorem scoreHSBounds_of_rep (hd : C.IsDeriv) (hW : F'.WhitensAt C.Sig V') (hL : F'.LocalM)
    (hη : NuisCondEigen C F'.η₀)
    (hc1 : ∀ i j, Tendsto (fun n => C.info n F'.η₀ i j - C.info n C.η₀ i j) atTop (𝓝 0)) :
    ScoreHSBounds C F'.η₀ (DσOf F' V') (SOf C F' V') (AOf C F' V') := by
  intro T
  have hseq : ∀ v : ℕ → Fin q → ℝ, (∀ n, v n ∈ qcube q T) → ∀ a, _ := fun v hv a =>
    seq_bounds hd hW hL hη hc1 v (fun n => mem_closedBall_zero_iff.1 (qcube_subset_ball T (hv n))) a
  exact rate_of_four hseq

end Assembly

/-! ### The selected fields and the paper's hypotheses -/

section Paper

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {C : CovData m q N}

/-- **`ScoreHSBounds` for the selected fields** (`scDσ`, `scS'`, `scA'`) whenever a representation `RepC2At` at `η*`
exists, from `C.IsDeriv`, (c) at `η*` (`NuisCondEigen`) and (c1). -/
theorem scoreHSBounds_sel (hd : C.IsDeriv) {ηs : N}
    (h : ∃ (F' : FinRep q N m) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ), RepC2At C ηs F' V')
    (hη : NuisCondEigen C ηs)
    (hc1 : ∀ i j, Tendsto (fun n => C.info n ηs i j - C.info n C.η₀ i j) atTop (𝓝 0)) :
    ScoreHSBounds C ηs (scDσ C ηs) (scS' C ηs) (scA' C ηs) := by
  classical
  have hs := h.choose_spec.choose_spec
  have e1 : scDσ C ηs = DσOf h.choose h.choose_spec.choose := by simp only [scDσ, h, dite_true]
  have e2 : scS' C ηs = SOf C h.choose h.choose_spec.choose := by simp only [scS', h, dite_true]
  have e3 : scA' C ηs = AOf C h.choose h.choose_spec.choose := by simp only [scA', h, dite_true]
  rw [e1, e2, e3]
  have hη' : h.choose.η₀ = ηs := hs.1
  rw [← hη'] at hη hc1
  have := scoreHSBounds_of_rep hd hs.2.1 hs.2.2.1 hη hc1
  rwa [hη'] at this

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {F : FinRep q N m}
  {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {d : ℕ} {R : Rep q N d}

/-- **`ScoreHSBounds` from the paper's hypotheses** (proof of (b) at `η*` and change of base by (c)): under
`IsCovExper X C`, `PaperHyp0 C F V`, the link `RepMatches X R C F` (giving (c) at every `η*` with `HypC`:
`NuisCondEigen`, (c1)) and `BptC2 X R C` ((B) at `η*` with `C²` symbols, giving the fields), the bounds hold at every
`η*` with `HypC X R η*`. This discharges the named hypothesis `hHS` of the `_paper` theorems. -/
theorem scoreHSBounds_of_paperHyps (hX : IsCovExper X C) (h0 : PaperHyp0 C F V) (hM : RepMatches X R C F)
    (hC2 : BptC2 X R C) :
    ∀ ηs, HypC X R ηs → ScoreHSBounds C ηs (scDσ C ηs) (scS' C ηs) (scA' C ηs) := by
  intro ηs hH
  have hP := hcond_of_repMatches hM (h0.η₀_eq.trans hX.η₀_eq.symm) ηs hH
  have hη := nuisCondEigen_of_paperHyps h0 hP
  have hc1 := c1_of_cov_eigen hX (gaussCond0_of_paperHyps h0) hη R hH
  refine scoreHSBounds_sel h0.deriv (hC2 ηs hH) hη fun i j => (hc1 i j).congr fun n => ?_
  rw [hX.Γ_eq, hX.η₀_eq]

/-- **`ScoreUnifHS` from the paper's hypotheses and `BptC2`** (`scoreUnifHS_of_repC2` with
`scoreHSBounds_of_paperHyps`). -/
theorem scoreUnifHS_of_paperHyps (hX : IsCovExper X C) (h0 : PaperHyp0 C F V) (hM : RepMatches X R C F)
    (hC2 : BptC2 X R C) (ηs : N) (hH : HypC X R ηs) :
    (whitened X C).ScoreUnifHS (fun n a => C.Dw n C.η₀ a) ηs :=
  scoreUnifHS_of_repC2 hX (hC2 ηs hH) (scoreHSBounds_of_paperHyps hX h0 hM hC2 ηs hH)

end Paper

end MLEJets.DeriveScoreHS
