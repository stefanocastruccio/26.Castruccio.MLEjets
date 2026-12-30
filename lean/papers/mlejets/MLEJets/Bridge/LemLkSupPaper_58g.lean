import AsymptoticStats.MorreyWithin

/-!
# `lem:lk-sup`, paper form

Paper: `supp/tool_lik.tex`, Lemma `lem:lk-sup`. `K` a nonempty compact convex subset of a Euclidean space `F`, `W = vectorSpan ℝ K` the
direction of its affine hull, `k = dim W` (the interior of `K` in the hull is then nonempty), `s > k`. The gradient along the hull at `y`
is a linear form on `W`, `D y`, whose norm is `|∇X(y)|`; `C1Along_58g K W g D`: at every `y ∈ K`, `w ↦ g(y+w)` (`w ∈ W`, `y+w ∈ K`) is
differentiable at `0` with derivative `D y`, and `D` is continuous on `K`.
`lem_lk_sup_paper_58g`: one constant `C`, chosen from `K` and `s` only, serves all translates `a + K`, all probability spaces, all fields
with a.s. `C¹` paths and all `δ ∈ (0,1]`. Expectations are in `[0,∞]`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.LkSupR58g

open MeasureTheory Set Function Module AsymptoticStats
open scoped ENNReal Pointwise

section Det

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
  [FiniteDimensional ℝ W] (μ : Measure W) [μ.IsAddHaarMeasure]

/-- Morrey's inequality on the homothetic copy `x + δ(K-x) ⊂ K`. -/
lemma morrey_delta_58g {g : W → ℝ} {g' : W → W →L[ℝ] ℝ} {K : Set W} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hK0 : μ K ≠ 0) (hg : ∀ y ∈ K, HasFDerivWithinAt g (g' y) K y) (hg' : ContinuousOn g' K) {x : W} (hx : x ∈ K)
    {d : ℝ} (hd0 : 0 ≤ d) (hd : ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ} (hs1 : 1 < s) (hsk : (finrank ℝ W : ℝ) < s) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ‖g x‖ₑ ^ s ≤ 2 ^ (s - 1) * (μ K)⁻¹ *
      (ENNReal.ofReal (δ ^ (-(finrank ℝ W : ℝ))) * ∫⁻ y in K, ‖g y‖ₑ ^ s ∂μ +
        ENNReal.ofReal (δ ^ (s - finrank ℝ W)) * (ENNReal.ofReal (d * (s / (s - finrank ℝ W))) ^ s *
          ∫⁻ y in K, ‖g' y‖ₑ ^ s ∂μ)) := by
  set k := finrank ℝ W
  set Kx := AffineMap.homothety x δ '' K
  have hsub : Kx ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    exact hK.add_smul_sub_mem hx hy ⟨hδ.le, hδ1⟩
  have hvol : μ Kx = ENNReal.ofReal (δ ^ k) * μ K := by
    rw [Measure.addHaar_image_homothety, abs_of_pos (pow_pos hδ k)]
  have hKxc : IsCompact Kx := hKc.image (AffineMap.homothety_continuous x δ)
  have hδk : ENNReal.ofReal (δ ^ k) ≠ 0 := by simpa using pow_pos hδ k
  have h := enorm_rpow_le_morrey_within μ (K := Kx) (hK.affine_image _) hKxc.measurableSet
    (by rw [hvol]; exact mul_ne_zero hδk hK0) hKxc.measure_lt_top.ne (fun y hy => (hg y (hsub hy)).mono hsub)
    (hg'.mono hsub) (x := x) ⟨x, hx, by simp⟩ (d := δ * d) (by
      rintro _ ⟨y, hy, rfl⟩
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδ]
      exact mul_le_mul_of_nonneg_left (hd y hy) hδ.le) hs1 hsk
  refine h.trans ?_
  have hs0 : 0 < s := by linarith
  have hc0 : 0 ≤ d * (s / (s - k)) := mul_nonneg hd0 (div_nonneg hs0.le (by linarith))
  have e1 : (μ Kx)⁻¹ = (μ K)⁻¹ * ENNReal.ofReal (δ ^ (-(k : ℝ))) := by
    rw [hvol, ENNReal.mul_inv (Or.inl hδk) (Or.inl ENNReal.ofReal_ne_top), mul_comm, Real.rpow_neg hδ.le,
      ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hδ _), Real.rpow_natCast]
  have e2 : ENNReal.ofReal (δ * d * (s / (s - k))) ^ s = ENNReal.ofReal (δ ^ s) * ENNReal.ofReal (d * (s / (s - k))) ^ s := by
    rw [mul_assoc, ENNReal.ofReal_mul hδ.le, ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ENNReal.ofReal_rpow_of_pos hδ]
  have e3 : ENNReal.ofReal (δ ^ (s - k)) = ENNReal.ofReal (δ ^ (-(k : ℝ))) * ENNReal.ofReal (δ ^ s) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hδ]; congr 2; ring
  rw [e1, e2, e3]
  calc 2 ^ (s - 1) * ((μ K)⁻¹ * ENNReal.ofReal (δ ^ (-(k : ℝ)))) * (∫⁻ y in Kx, ‖g y‖ₑ ^ s ∂μ +
        ENNReal.ofReal (δ ^ s) * ENNReal.ofReal (d * (s / (s - k))) ^ s * ∫⁻ y in Kx, ‖g' y‖ₑ ^ s ∂μ) ≤
      2 ^ (s - 1) * ((μ K)⁻¹ * ENNReal.ofReal (δ ^ (-(k : ℝ)))) * (∫⁻ y in K, ‖g y‖ₑ ^ s ∂μ +
        ENNReal.ofReal (δ ^ s) * ENNReal.ofReal (d * (s / (s - k))) ^ s * ∫⁻ y in K, ‖g' y‖ₑ ^ s ∂μ) := by
        gcongr
    _ = _ := by ring

end Det

/-- Fubini on `Kt` for a field that is measurable in `ω` and continuous on `Kt`. -/
lemma fubini_58g {W F β Ω : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [FiniteDimensional ℝ W] (μ : Measure W) [IsLocallyFiniteMeasure μ] [NormedAddCommGroup β] [MeasurableSpace β] [BorelSpace β]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {Kt : Set W} (hKtc : IsCompact Kt) {A : Set F} {ι : W → F}
    (hmem : ∀ w ∈ Kt, ι w ∈ A) (Y : Ω → F → β) (hY : ∀ x ∈ A, Measurable fun ω => Y ω x)
    (hYc : ∀ ω, ContinuousOn (fun w : W => Y ω (ι w)) Kt) {s : ℝ} :
    Measurable (fun ω => ∫⁻ w in Kt, ‖Y ω (ι w)‖ₑ ^ s ∂μ) ∧
      ∫⁻ ω, ∫⁻ w in Kt, ‖Y ω (ι w)‖ₑ ^ s ∂μ ∂P ≤ μ Kt * ⨆ x ∈ A, ∫⁻ ω, ‖Y ω x‖ₑ ^ s ∂P := by
  have hKm := hKtc.measurableSet
  have hj : Measurable (uncurry fun (w : Kt) (ω : Ω) => Y ω (ι (w : W))) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => continuousOn_iff_continuous_domRestrict.1 (hYc ω))
      fun w => hY _ (hmem w w.2)
  have hj2 : Measurable (uncurry fun (ω : Ω) (w : Kt) => ‖Y ω (ι (w : W))‖ₑ ^ s) :=
    ((hj.comp measurable_swap).eNorm).pow_const s
  have e : ∀ ω, ∫⁻ w in Kt, ‖Y ω (ι w)‖ₑ ^ s ∂μ = ∫⁻ w : Kt, ‖Y ω (ι (w : W))‖ₑ ^ s ∂(μ.comap (↑)) := fun ω =>
    (lintegral_subtype_comap hKm (fun w : W => ‖Y ω (ι w)‖ₑ ^ s)).symm
  have : IsFiniteMeasure (μ.comap ((↑) : Kt → W)) := ⟨by
    rw [comap_subtypeVal_apply hKm]; simpa using hKtc.measure_lt_top⟩
  refine ⟨by simp only [e]; exact hj2.lintegral_prod_right, ?_⟩
  simp only [e]
  rw [lintegral_lintegral_swap hj2.aemeasurable]
  calc ∫⁻ w : Kt, ∫⁻ ω, ‖Y ω (ι (w : W))‖ₑ ^ s ∂P ∂(μ.comap (↑)) ≤
        ∫⁻ _ : Kt, (⨆ x ∈ A, ∫⁻ ω, ‖Y ω x‖ₑ ^ s ∂P) ∂(μ.comap (↑)) :=
        lintegral_mono fun w => le_iSup₂ (f := fun x (_ : x ∈ A) => ∫⁻ ω, ‖Y ω x‖ₑ ^ s ∂P) _ (hmem w w.2)
    _ = _ := by
        rw [lintegral_const, comap_subtypeVal_apply hKm]; simp [mul_comm]

section Field

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- `g` is `C¹` on `K` along the directions of `W`, with derivative (gradient) `D`. -/
def C1Along_58g (K : Set F) (W : Submodule ℝ F) (g : F → ℝ) (D : F → W →L[ℝ] ℝ) : Prop :=
  (∀ y ∈ K, HasFDerivWithinAt (fun w : W => g (y + w)) (D y) {w : W | y + (w : F) ∈ K} 0) ∧ ContinuousOn D K

/-- The derivative at `y` is measurable in `ω`: it is determined by the difference quotients towards the points of `K`. -/
lemma measurable_deriv_58g {Ω : Type*} [MeasurableSpace Ω] {K : Set F} (hK : Convex ℝ K) {W : Submodule ℝ F}
    (hW : W = vectorSpan ℝ K) {X : Ω → F → ℝ} {D : Ω → F → W →L[ℝ] ℝ} (hX : ∀ x ∈ K, Measurable fun ω => X ω x)
    (hC : ∀ ω, C1Along_58g K W (X ω) (D ω)) {y : F} (hy : y ∈ K) : Measurable fun ω => D ω y := by
  set S : Set W := {w | y + (w : F) ∈ K}
  have hspan : ⊤ ≤ Submodule.span ℝ S := by
    intro w _
    have hw : (w : F) ∈ Submodule.span ℝ ((fun z => z -ᵥ y) '' K) := by
      rw [← vectorSpan_eq_span_vsub_set_right ℝ hy, ← hW]; exact w.2
    have himg : (fun z => z -ᵥ y) '' K = W.subtype '' S := by
      ext v; constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨⟨z -ᵥ y, by rw [hW]; exact vsub_mem_vectorSpan ℝ hz hy⟩, ?_, rfl⟩
        simpa [S] using hz
      · rintro ⟨w, hw, rfl⟩
        exact ⟨y + w, hw, by simp⟩
    rw [himg, Submodule.span_image] at hw
    obtain ⟨w', hw', h⟩ := hw
    rwa [← Subtype.ext h]
  set b := Basis.ofSpan hspan
  have : Fintype _ := FiniteDimensional.fintypeBasisIndex b
  have hbS : ∀ i, b i ∈ S := fun i => Basis.ofSpan_subset hspan ⟨i, rfl⟩
  have hm : ∀ i, Measurable fun ω => D ω y (b i) := by
    intro i
    have hseg : ∀ n : ℕ, y + (((n : ℝ) + 1)⁻¹ • (b i : F)) ∈ K := fun n => by
      have h1 := hK.add_smul_sub_mem hy (hbS i) (t := ((n : ℝ) + 1)⁻¹)
        ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
      simpa using h1
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω =>
      ((n : ℝ) + 1) * (X ω (y + ((n : ℝ) + 1)⁻¹ • (b i : F)) - X ω y))
      (fun n => ((hX _ (hseg n)).sub (hX _ hy)).const_mul _) (tendsto_pi_nhds.2 fun ω => ?_)
    have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h1 := ((hC ω).1 y hy).lim (l := Filter.atTop) (c := fun n : ℕ => (n : ℝ) + 1)
      (d := fun n : ℕ => ((n : ℝ) + 1)⁻¹ • b i) (v := b i) (by simpa using hinv.smul_const (b i))
      (Filter.Eventually.of_forall fun n => by simpa using hseg n) (by
        refine tendsto_const_nhds.congr fun n => ?_
        rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul])
    simpa using h1
  have hrep : (fun ω => D ω y) = fun ω => ∑ i, D ω y (b i) • (LinearMap.toContinuousLinearMap (b.coord i)) := by
    funext ω
    ext w
    conv_lhs => rw [← b.sum_repr w, map_sum]
    simp [mul_comm]
  rw [hrep]
  exact Finset.measurable_sum _ fun i _ => (hm i).smul_const _

variable [MeasurableSpace F] [BorelSpace F]

universe v in
set_option maxHeartbeats 1000000 in
/-- **`lem:lk-sup`.** -/
theorem lem_lk_sup_paper_58g {K : Set F} (hK : Convex ℝ K) (hKc : IsCompact K) (hKn : K.Nonempty) {s : ℝ} (hs0 : 0 < s)
    (hs : (finrank ℝ (vectorSpan ℝ K) : ℝ) < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : F) (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → F → ℝ) (D : Ω → F → vectorSpan ℝ K →L[ℝ] ℝ), (∀ x ∈ a +ᵥ K, Measurable fun ω => X ω x) →
      (∀ᵐ ω ∂P, C1Along_58g (a +ᵥ K) (vectorSpan ℝ K) (X ω) (D ω)) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∫⁻ ω, (⨆ x ∈ a +ᵥ K, ‖X ω x‖ₑ ^ s) ∂P ≤
        ENNReal.ofReal (C * δ ^ (-(finrank ℝ (vectorSpan ℝ K) : ℝ))) * (⨆ x ∈ a +ᵥ K, ∫⁻ ω, ‖X ω x‖ₑ ^ s ∂P) +
        ENNReal.ofReal (C * δ ^ (s - finrank ℝ (vectorSpan ℝ K))) * (⨆ x ∈ a +ᵥ K, ∫⁻ ω, ‖D ω x‖ₑ ^ s ∂P) := by
  set W := vectorSpan ℝ K with hW
  set k := finrank ℝ W
  obtain ⟨x₀, hx₀⟩ := hKn
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · -- `K` is a point
    have hK1 : ∀ x ∈ K, x = x₀ := fun x hx => by
      have h1 : x -ᵥ x₀ ∈ W := vsub_mem_vectorSpan ℝ hx hx₀
      have h2 : W = ⊥ := Submodule.finrank_eq_zero.1 hk0
      rw [h2, Submodule.mem_bot] at h1
      exact vsub_eq_zero_iff_eq.1 h1
    refine ⟨1, one_pos, fun a Ω _ P _ X D _ _ δ _ _ => ?_⟩
    have hall : ∀ x ∈ a +ᵥ K, x = a + x₀ := by
      rintro _ ⟨y, hy, rfl⟩
      simp only [vadd_eq_add]; rw [hK1 y hy]
    have hmem : a + x₀ ∈ a +ᵥ K := ⟨x₀, hx₀, rfl⟩
    rw [hk0]
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one, ENNReal.ofReal_one, one_mul]
    refine le_add_right ?_
    refine le_trans (lintegral_mono fun ω => ?_) (le_iSup₂ (f := fun x (_ : x ∈ a +ᵥ K) => ∫⁻ ω, ‖X ω x‖ₑ ^ s ∂P) _ hmem)
    exact iSup₂_le fun x hx => by rw [hall x hx]
  have hs1 : 1 < s := lt_of_le_of_lt (by exact_mod_cast hk0) hs
  -- the convex set in the direction space
  set Kt : Set W := {w | x₀ + (w : F) ∈ K}
  have hKtc : IsCompact Kt := by
    have hemb : Topology.IsClosedEmbedding fun w : W => x₀ + (w : F) :=
      (Homeomorph.addLeft x₀).isClosedEmbedding.comp W.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal
    exact hemb.isCompact_preimage hKc
  have hKtx : Convex ℝ Kt := by
    intro u hu v hv p q hp hq hpq
    have := hK hu hv hp hq hpq
    simp only [Kt, mem_ofPred_eq, Submodule.coe_add, Submodule.coe_smul]
    convert this using 1
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hpq, one_smul]
  have h0Kt : (0 : W) ∈ Kt := by simpa [Kt] using hx₀
  have hspan : affineSpan ℝ Kt = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ W W ⟨0, h0Kt⟩, eq_top_iff]
    intro w _
    have hw : (w : F) ∈ Submodule.span ℝ ((fun z => z -ᵥ x₀) '' K) := by
      rw [← vectorSpan_eq_span_vsub_set_right ℝ hx₀]; exact w.2
    have himg : (fun z => z -ᵥ x₀) '' K = W.subtype '' Kt := by
      ext v; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z -ᵥ x₀, vsub_mem_vectorSpan ℝ hz hx₀⟩, by simpa [Kt] using hz, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨x₀ + w, hw, by simp⟩
    rw [himg, Submodule.span_image] at hw
    obtain ⟨w', hw', h⟩ := hw
    rw [vectorSpan_eq_span_vsub_set_right ℝ h0Kt]
    have : (fun z : W => z -ᵥ (0 : W)) '' Kt = Kt := by simp
    rw [this]
    rwa [← Subtype.ext h]
  have hint : (interior Kt).Nonempty := (hKtx.interior_nonempty_iff_affineSpan_eq_top).2 hspan
  set μ : Measure W := Measure.addHaar
  have hμ0 : μ Kt ≠ 0 := (lt_of_lt_of_le (isOpen_interior.measure_pos μ hint) (measure_mono interior_subset)).ne'
  have hμt : μ Kt ≠ ⊤ := hKtc.measure_lt_top.ne
  obtain ⟨d, hd⟩ := hKtc.isBounded.exists_norm_le
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd 0 h0Kt)
  have hdd : ∀ x ∈ Kt, ∀ y ∈ Kt, ‖y - x‖ ≤ 2 * d := fun x hx y hy =>
    (norm_sub_le _ _).trans (by linarith [hd x hx, hd y hy])
  set c := 2 * d * (s / (s - k))
  have hc0 : 0 ≤ c := mul_nonneg (by linarith) (div_nonneg hs0.le (by linarith))
  set C : ℝ := 2 ^ (s - 1) * (1 + c ^ s)
  have hcs : 0 ≤ c ^ s := Real.rpow_nonneg hc0 _
  refine ⟨C, by positivity, fun a Ω _ P _ X D hX hC δ hδ hδ1 => ?_⟩
  -- a measurable event of full probability with `C¹` paths
  obtain ⟨G, hGsub, hGm, hG⟩ := exists_measurable_superset_of_null (ae_iff.1 hC)
  have hGC : ∀ ω ∉ G, C1Along_58g (a +ᵥ K) W (X ω) (D ω) := fun ω hω => by
    by_contra hne; exact hω (hGsub hne)
  classical
  set X' : Ω → F → ℝ := fun ω x => if ω ∈ G then 0 else X ω x
  set D' : Ω → F → W →L[ℝ] ℝ := fun ω x => if ω ∈ G then 0 else D ω x
  have hX' : ∀ x ∈ a +ᵥ K, Measurable fun ω => X' ω x := fun x hx => Measurable.ite hGm measurable_const (hX x hx)
  have hC' : ∀ ω, C1Along_58g (a +ᵥ K) W (X' ω) (D' ω) := fun ω => by
    by_cases hω : ω ∈ G
    · simp only [X', D', hω, ite_true]
      exact ⟨fun y _ => hasFDerivWithinAt_const _ _ _, continuousOn_const⟩
    · simpa only [X', D', hω, ite_false] using hGC ω hω
  have hae : ∀ᵐ ω ∂P, ∀ x, X' ω x = X ω x ∧ D' ω x = D ω x := by
    have : ∀ᵐ ω ∂P, ω ∉ G := measure_eq_zero_iff_ae_notMem.1 hG
    filter_upwards [this] with ω hω x
    simp only [X', D', hω, ite_false, and_self]
  -- the base point
  set b := a + x₀
  have hmem : ∀ w ∈ Kt, b + (w : F) ∈ a +ᵥ K := fun w hw => ⟨x₀ + w, hw, by simp [b, add_assoc]⟩
  have hsurj : ∀ x ∈ a +ᵥ K, ∃ w ∈ Kt, b + (w : F) = x := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨y -ᵥ x₀, vsub_mem_vectorSpan ℝ hy hx₀⟩, by simpa [Kt] using hy, ?_⟩
    simp [b]
  have hWa : W = vectorSpan ℝ (a +ᵥ K) := by rw [vectorSpan_vadd]
  have hconv : Convex ℝ (a +ᵥ K) := hK.vadd a
  have hcoe : Continuous fun w : W => b + (w : F) := by fun_prop
  have hD' : ∀ x ∈ a +ᵥ K, Measurable fun ω => D' ω x := fun x hx => measurable_deriv_58g hconv hWa hX' hC' hx
  -- joint measurability on `Kt × Ω`
  have hcX : ∀ ω, ContinuousOn (fun w : W => X' ω (b + w)) Kt := by
    intro ω w hw
    have h1 := (hC' ω).1 _ (hmem w hw)
    have h2 := h1.continuousWithinAt
    have h3 : Filter.Tendsto (fun v : W => v - w) (nhdsWithin w Kt) (nhdsWithin 0 {v : W | b + (w : F) + (v : F) ∈ a +ᵥ K}) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun v : W => v - w := by fun_prop
        simpa using (this.tendsto w).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv
        have := hmem v hv
        simp only [Submodule.coe_sub]
        convert this using 1; abel
    have h4 := h2.tendsto.comp h3
    refine (h4.congr fun v => ?_).trans (by simp)
    simp only [comp_apply, Submodule.coe_sub]
    congr 1; abel
  have hder : ∀ ω, ∀ w ∈ Kt, HasFDerivWithinAt (fun w : W => X' ω (b + w)) (D' ω (b + w)) Kt w := by
    intro ω w hw
    have h1 := (hC' ω).1 _ (hmem w hw)
    have h2 : HasFDerivWithinAt (fun v : W => v - w) (ContinuousLinearMap.id ℝ W) Kt w :=
      (hasFDerivWithinAt_id w Kt).sub_const w
    have h1' : HasFDerivWithinAt (fun v : W => X' ω (b + (w : F) + v)) (D' ω (b + w))
        {v : W | b + (w : F) + (v : F) ∈ a +ᵥ K} (w - w) := by rw [sub_self]; exact h1
    have h3 := HasFDerivWithinAt.comp (f := fun v : W => v - w) w h1' h2 (fun v hv => by
      have := hmem v hv
      simp only [mem_ofPred_eq, Submodule.coe_sub]
      convert this using 1; abel)
    rw [ContinuousLinearMap.comp_id] at h3
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_) ?_
    · simp only [comp_apply, Submodule.coe_sub]; congr 1; abel
    · simp
  have hcD : ∀ ω, ContinuousOn (fun w : W => D' ω (b + w)) Kt := fun ω =>
    (hC' ω).2.comp hcoe.continuousOn hmem
  have hKm := hKtc.measurableSet
  obtain ⟨hmX, hfX⟩ := fubini_58g μ P hKtc (A := a +ᵥ K) hmem X' hX' hcX (s := s)
  obtain ⟨hmD, hfD⟩ := fubini_58g μ P hKtc (A := a +ᵥ K) hmem D' hD' hcD (s := s)
  set SX := ⨆ x ∈ a +ᵥ K, ∫⁻ ω, ‖X ω x‖ₑ ^ s ∂P
  set SD := ⨆ x ∈ a +ᵥ K, ∫⁻ ω, ‖D ω x‖ₑ ^ s ∂P
  have eSX : ⨆ x ∈ a +ᵥ K, ∫⁻ ω, ‖X' ω x‖ₑ ^ s ∂P = SX :=
    iSup_congr fun x => iSup_congr fun _ => lintegral_congr_ae (hae.mono fun ω h => by simp only [(h x).1])
  have eSD : ⨆ x ∈ a +ᵥ K, ∫⁻ ω, ‖D' ω x‖ₑ ^ s ∂P = SD :=
    iSup_congr fun x => iSup_congr fun _ => lintegral_congr_ae (hae.mono fun ω h => by simp only [(h x).2])
  rw [eSX] at hfX
  rw [eSD] at hfD
  set u := ENNReal.ofReal (δ ^ (-(k : ℝ)))
  set v := ENNReal.ofReal (δ ^ (s - k))
  have hpt : ∀ᵐ ω ∂P, ⨆ x ∈ a +ᵥ K, ‖X ω x‖ₑ ^ s ≤ 2 ^ (s - 1) * (μ Kt)⁻¹ *
      (u * ∫⁻ w in Kt, ‖X' ω (b + w)‖ₑ ^ s ∂μ + v * (ENNReal.ofReal c ^ s * ∫⁻ w in Kt, ‖D' ω (b + w)‖ₑ ^ s ∂μ)) := by
    filter_upwards [hae] with ω h
    refine iSup₂_le fun x hx => ?_
    obtain ⟨w, hw, rfl⟩ := hsurj x hx
    rw [← (h _).1]
    exact morrey_delta_58g μ hKtx hKtc hμ0 (hder ω) (hcD ω) hw (by linarith) (hdd w hw) hs1 hs hδ hδ1
  have h2t : (2 : ℝ≥0∞) ^ (s - 1) = ENNReal.ofReal (2 ^ (s - 1)) := by
    rw [← ENNReal.ofReal_rpow_of_pos two_pos]; norm_num
  have hct : ENNReal.ofReal c ^ s = ENNReal.ofReal (c ^ s) := ENNReal.ofReal_rpow_of_nonneg hc0 hs0.le
  calc ∫⁻ ω, (⨆ x ∈ a +ᵥ K, ‖X ω x‖ₑ ^ s) ∂P ≤ ∫⁻ ω, 2 ^ (s - 1) * (μ Kt)⁻¹ *
        (u * ∫⁻ w in Kt, ‖X' ω (b + w)‖ₑ ^ s ∂μ + v * (ENNReal.ofReal c ^ s * ∫⁻ w in Kt, ‖D' ω (b + w)‖ₑ ^ s ∂μ)) ∂P :=
        lintegral_mono_ae hpt
    _ = 2 ^ (s - 1) * (μ Kt)⁻¹ * (u * ∫⁻ ω, ∫⁻ w in Kt, ‖X' ω (b + w)‖ₑ ^ s ∂μ ∂P +
          v * (ENNReal.ofReal c ^ s * ∫⁻ ω, ∫⁻ w in Kt, ‖D' ω (b + w)‖ₑ ^ s ∂μ ∂P)) := by
        have hms : Measurable fun ω => u * ∫⁻ w in Kt, ‖X' ω (b + w)‖ₑ ^ s ∂μ +
            v * (ENNReal.ofReal c ^ s * ∫⁻ w in Kt, ‖D' ω (b + w)‖ₑ ^ s ∂μ) :=
          (hmX.const_mul _).add ((hmD.const_mul _).const_mul _)
        rw [lintegral_const_mul _ hms,
          lintegral_add_left (hmX.const_mul _), lintegral_const_mul _ hmX, lintegral_const_mul _ (hmD.const_mul _),
          lintegral_const_mul _ hmD]
    _ ≤ 2 ^ (s - 1) * (μ Kt)⁻¹ * (u * (μ Kt * SX) + v * (ENNReal.ofReal c ^ s * (μ Kt * SD))) := by gcongr
    _ = ((μ Kt)⁻¹ * μ Kt) * (2 ^ (s - 1) * u * SX + 2 ^ (s - 1) * ENNReal.ofReal c ^ s * v * SD) := by ring
    _ = 2 ^ (s - 1) * u * SX + 2 ^ (s - 1) * ENNReal.ofReal c ^ s * v * SD := by
        rw [ENNReal.inv_mul_cancel hμ0 hμt, one_mul]
    _ ≤ _ := by
        rw [h2t, hct, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        have hp1 : 0 ≤ (2 : ℝ) ^ (s - 1) := by positivity
        have hu0 : 0 ≤ δ ^ (-(k : ℝ)) := by positivity
        have hv0 : 0 ≤ δ ^ (s - k) := by positivity
        gcongr
        · simp only [C]; nlinarith
        · simp only [C]; nlinarith

end Field

end MLEJets.LkSupR58g
