import MLEJets.Bridge.NlBetaFarMatern_53h
import MLEJets.Bridge.NlBetaAssH2_53o

/-!
# `ass:nlbeta`, `ass:F` for the Matérn family at every truth, `d ≥ 4`

`ℓ_ϑ(ω) = τ − β log(a + |ω|²)`, `ϑ = (τ, a, β)` (`a` = squared inverse range), for **every** compact box
`Θ = [θlo, θhi]` with `θlo_a > 0`, `θlo_β > d/2`, and **every** truth `ϑ₀` in its interior.

* `pkg_d4_55i`: the full package from `MaternOn_52t` on an open box `Θ' ⊇ Θ` (constants explicit in the box);
* `famD4_55i`: the family (links equal to the identity on a neighbourhood of `Θ`, `r = 0`);
* **`matern_pkg_d4_55i`**: `NlBetaAssH2_53o` and `QuNearF3w`, orders `γ_a = 2 ≤ d/2`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R55i

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1 MLEJets.NlBeta GaussianLean.Skeleton
open MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53c

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The open box. -/
def obox_55i {q : ℕ} (lo hi : Fin q → ℝ) : Set (Fin q → ℝ) := Set.pi univ fun i => Ioo (lo i) (hi i)

lemma mem_obox_55i {q : ℕ} {lo hi θ : Fin q → ℝ} : θ ∈ obox_55i lo hi ↔ ∀ i, lo i < θ i ∧ θ i < hi i := by
  simp [obox_55i, Set.mem_pi]

lemma mem_int_Icc_55i {q : ℕ} {lo hi θ : Fin q → ℝ} (h : ∀ i, lo i < θ i ∧ θ i < hi i) :
    θ ∈ interior (Icc lo hi) := by
  rw [← Set.pi_univ_Icc, mem_interior_iff_mem_nhds]
  exact set_pi_mem_nhds finite_univ fun i _ => Icc_mem_nhds (h i).1 (h i).2

lemma obox_bdd_55i {q : ℕ} (lo hi : Fin q → ℝ) : Bornology.IsBounded (obox_55i lo hi) :=
  (Metric.isBounded_Icc lo hi).subset fun θ hθ => by
    rw [mem_obox_55i] at hθ
    exact ⟨fun i => (hθ i).1.le, fun i => (hθ i).2.le⟩

lemma obox_open_55i {q : ℕ} (lo hi : Fin q → ℝ) : IsOpen (obox_55i lo hi) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

lemma obox_convex_55i {q : ℕ} (lo hi : Fin q → ℝ) : Convex ℝ (obox_55i lo hi) :=
  convex_pi fun _ _ => convex_Ioo _ _

set_option maxHeartbeats 4000000 in
/-- **`NlBetaAss_52m` for the Matérn `(τ, a, β)` family, `d ≥ 4`, any box, any truth in its interior.** -/
theorem pkg_d4_55i {P : NlBetaFamily 3 0 d} {lo hi lo' hi' : Fin 3 → ℝ} (hM : MaternOn_52t P (obox_55i lo' hi'))
    (hd4 : 4 ≤ d) (hlo : ∀ i, lo' i < lo i) (hhi : ∀ i, hi i < hi' i) (hϑ : ∀ i, lo i < P.ϑ0 i ∧ P.ϑ0 i < hi i)
    (ha : 0 < lo' 1) (hb : (d : ℝ) < 2 * lo' 2) :
    ∃ c C : ℝ, P.NlBetaAss_52m (Icc lo hi) (obox_55i lo' hi') {0} {0} (lo' 2) (hi' 2)
      (fun _ => 2) d (fun θ _ ω a => mD2ℓ θ ω a) c C := by
  have hd : 1 ≤ d := by omega
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd4' : (4 : ℝ) ≤ d := by exact_mod_cast hd4
  have hη0 : P.η0 = 0 := R53o.p2vec0_eq_53o _
  have hlohi : ∀ i, lo' i < hi' i := fun i => by linarith [hlo i, hhi i, (hϑ i).1, (hϑ i).2]
  have hbl : 0 < lo' 2 := by linarith
  have hbu : 0 < hi' 2 := hbl.trans (hlohi 2)
  have hau : 0 < hi' 1 := ha.trans (hlohi 1)
  have hβ0e : P.β0 = P.ϑ0 2 := hM.β0_eq_52t
  have hβ0 : 0 < P.β0 := by rw [hβ0e]; linarith [hlo 2, (hϑ 2).1]
  have hsub : Icc lo hi ⊆ obox_55i lo' hi' := fun θ hθ => mem_obox_55i.2 fun i =>
    ⟨(hlo i).trans_le (hθ.1 i), (hθ.2 i).trans_lt (hhi i)⟩
  have hA : ∀ θ ∈ obox_55i lo' hi', lo' 1 ≤ θ 1 ∧ θ 1 ≤ hi' 1 ∧ 0 ≤ θ 2 ∧ θ 2 ≤ hi' 2 ∧ lo' 0 ≤ θ 0 ∧ θ 0 ≤ hi' 0 ∧
      |θ 2| ≤ hi' 2 := fun θ hθ => by
    have h := mem_obox_55i.1 hθ
    have h2 : 0 ≤ θ 2 := hbl.le.trans (h 2).1.le
    exact ⟨(h 1).1.le, (h 1).2.le, h2, (h 2).2.le, (h 0).1.le, (h 0).2.le, by rw [abs_of_nonneg h2]; exact (h 2).2.le⟩
  obtain ⟨cs, hcs, hsep⟩ := hM.sep_52t (H := ({0} : Set (P2Vec 0))) (by omega) hsub (au := hi' 1)
    (B := hi' 2) (by linarith [hhi 1, (hϑ 1).2]) hβ0 (fun θ hθ => ⟨(hA θ (hsub hθ)).2.1, (hA θ (hsub hθ)).2.2.2.2.2.2⟩)
  obtain ⟨cg, hcg, hgram⟩ := hM.gram_52t hd4 hβ0
  set cT := Real.exp (lo' 0) * max (hi' 1) 1 ^ (-(hi' 2)) with hcTdef
  set cN := P.ϑ0 2 ^ 2 / max (P.ϑ0 1) 1 ^ 2 with hcNdef
  have hcT : 0 < cT := by
    have : 0 < max (hi' 1) 1 := lt_max_of_lt_right one_pos
    positivity
  have hcN : 0 < cN := by
    have h1 : 0 < max (P.ϑ0 1) 1 := lt_max_of_lt_right one_pos
    have h2 : 0 < P.ϑ0 2 := hβ0e ▸ hβ0
    positivity
  set c : ℝ := min (min cT cs) (min cg cN)
  have hc0 : 0 < c := lt_min (lt_min hcT hcs) (lt_min hcg hcN)
  have hc1 : c ≤ cT := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ cs := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ cg := (min_le_right _ _).trans (min_le_left _ _)
  have hc4 : c ≤ cN := (min_le_right _ _).trans (min_le_right _ _)
  have hmin : 0 < min 1 (lo' 1) := lt_min one_pos ha
  set C1 := Real.exp (hi' 0) * (2 / min (lo' 1) 1) ^ (hi' 2)
  set C2 := (1 + hi' 1) / min 1 (lo' 1)
  set C3 := hi' 2 * (2 * (1 + 1 / lo' 1))
  set C4 := (hi' 2 + 1) * (2 * (1 + 1 / lo' 1)) ^ 2
  set C5 := 2 * (1 + 1 / lo' 1)
  set C6 := 2 * hi' 2 * (2 + 1 / lo' 1)
  have h1 : 0 ≤ C1 := by have : 0 < min (lo' 1) 1 := lt_min ha one_pos
                         positivity
  have h2 : 0 ≤ C2 := by positivity
  have h3 : 0 ≤ C3 := by positivity
  have h4 : 0 ≤ C4 := by positivity
  have h5 : 0 ≤ C5 := by positivity
  have h6 : 0 ≤ C6 := by positivity
  refine ⟨c, C1 + C2 + C3 + C4 + C5 + C6, ?_⟩
  set C := C1 + C2 + C3 + C4 + C5 + C6 with hC
  have hC0 : 0 ≤ C := by positivity
  have hw : ∀ (g : ℝ) (ω : E), 0 ≤ GaussianLean.R1.wP g ω := fun g ω => by unfold GaussianLean.R1.wP; positivity
  exact {
    box := ⟨_, _, rfl⟩
    mem_int := mem_int_Icc_55i hϑ
    sub := hsub
    isOpen' := obox_open_55i _ _
    convex' := obox_convex_55i _ _
    bdd' := obox_bdd_55i _ _
    βrange := fun θ hθ => by
      rw [hM.iβ]; have h := mem_obox_55i.1 hθ 2; exact ⟨h.1.le, h.2.le⟩
    βlo_gt := hb
    Hcpt := isCompact_singleton
    Hconv := convex_singleton _
    η0mem := hη0
    c_pos := hc0
    twoSided := fun θ hθ η _ ω => by
      obtain ⟨ha1, ha2, hb0, hb1, ht0, ht1, -⟩ := hA θ hθ
      have h := hM.twoSided_52t ha hθ ha1 ha2 hb0 hb1 ht0 ht1 η ω
      have hm : 0 ≤ (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) := by positivity
      exact ⟨(mul_le_mul_of_nonneg_right hc1 hm).trans h.1,
        h.2.trans (mul_le_mul_of_nonneg_right (by linarith) hm)⟩
    γ_nonneg := fun _ => by norm_num
    γ_le := fun _ => by linarith
    Fβ := fun θ hθ η _ ω => by
      obtain ⟨ha1, ha2, -, -, -, -, hB⟩ := hA θ hθ
      refine ((hM.F1_52t ha hθ ha1 hB η ω).1).trans ?_
      have h1' : |1 - θ 1| ≤ 1 + hi' 1 := by rw [abs_le]; constructor <;> linarith
      have : |1 - θ 1| / min 1 (lo' 1) ≤ C2 := div_le_div_of_nonneg_right h1' hmin.le
      linarith
    Fj := fun θ hθ η _ j hj1 hj2 ω => by
      obtain ⟨ha1, ha2, -, -, -, -, hB⟩ := hA θ hθ
      exact ((hM.F1_52t ha hθ ha1 hB η ω).2 j hj1 hj2).trans (mul_le_mul_of_nonneg_right (by linarith) (hw _ _))
    D2 := fun θ hθ η _ ω a => hM.D2_52t hθ η ω a
    F2jk := fun θ hθ η _ ω j k hj1 hj2 hk1 hk2 => by
      obtain ⟨ha1, ha2, -, -, -, -, hB⟩ := hA θ hθ
      exact (((hM.F2_52t ha ha1 hB ω).1 j k hj1 hj2 hk1 hk2)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (hw _ _) (hw _ _)))
    F2jβ := fun θ hθ η _ ω j hj1 hj2 => by
      obtain ⟨ha1, ha2, -, -, -, -, hB⟩ := hA θ hθ
      obtain ⟨h1', h2'⟩ := (hM.F2_52t ha ha1 hB ω).2.1 j hj1 hj2
      have hk : C5 ≤ C := by linarith
      exact ⟨h1'.trans (mul_le_mul_of_nonneg_right hk (hw _ _)), h2'.trans (mul_le_mul_of_nonneg_right hk (hw _ _))⟩
    F2ββ := fun θ hθ η _ ω => by
      obtain ⟨ha1, ha2, -, -, -, -, hB⟩ := hA θ hθ
      rw [(hM.F2_52t ha ha1 hB ω).2.2, abs_zero]; exact hC0
    D2cont := fun η _ ω a => mD2ℓ_continuousOn_52t (fun θ hθ => hM.a_pos θ hθ) ω a
    nuis := ⟨1, 0, { gt := by linarith
                     convex := convex_singleton _
                     sub := le_rfl
                     mem := hη0
                     bd := fun η hη => by rw [R53o.p2vec0_eq_53o (η - P.η0), norm_zero]
                     deriv := fun η hη ω => ⟨0, by
                       refine (hasFDerivWithinAt_const (P.ℓ P.ϑ0 0 ω) η _).congr (fun e _ => ?_) ?_
                       · rw [R53o.p2vec0_eq_53o e]
                       · rw [R53o.p2vec0_eq_53o η], by
                       rw [norm_zero]; exact mul_nonneg zero_le_one (hw _ _)⟩ }⟩
    nuisMixed := fun η hη ω a => ⟨0, by
      refine (hasFDerivWithinAt_const (P.Dℓ P.ϑ0 0 ω (Pi.single a 1)) η _).congr (fun e _ => ?_) ?_
      · rw [R53o.p2vec0_eq_53o e]
      · rw [R53o.p2vec0_eq_53o η], by rw [norm_zero]; exact mul_nonneg hC0 (hw _ _)⟩
    gradω := fun θ hθ η _ ω => by
      obtain ⟨ha1, -, hb0, hb1, -, -, -⟩ := hA θ hθ
      obtain ⟨G, hG, hGn⟩ := hM.gradω_52t ha hθ ha1 η ω
      refine ⟨G, hG, hGn.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
      rw [abs_of_nonneg hb0]
      have : 2 * θ 2 * (2 + 1 / lo' 1) ≤ C6 := by
        have : 0 ≤ 2 + 1 / lo' 1 := by positivity
        exact mul_le_mul_of_nonneg_right (by linarith) this
      linarith
    nondeg_b := Eventually.of_forall fun K j hj1 hj2 =>
      le_trans (mul_le_mul_of_nonneg_right hc4 (integral_nonneg fun ω => sq_nonneg _)) (hM.nondeg_b_52t hβ0 K j hj1 hj2)
    gram := hgram.mono fun K hK v => by
      have e1 : ∀ a ω, P.gramSys_52m K a ω = MaternOn_52t.gs_52t P K a ω := fun a ω => rfl
      have e2 : (NlBetaFamily.bandK_52m (d := d) K) = bandK K := rfl
      simp only [e1, e2]
      refine le_trans ?_ (hK v)
      refine mul_le_mul_of_nonneg_right hc3 (Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _)
        (integral_nonneg fun ω => sq_nonneg _))
    sep := hsep.mono fun K hK θ hθ η hη hβ a => le_trans (mul_le_mul_of_nonneg_right hc2 (by positivity))
      (hK θ hθ η hη hβ a)
    nearID := fun C0 => by
      obtain ⟨c', C1', hc', hC1, hev⟩ := hM.nearID_52t hd4 hsub (al := lo' 1) (au := hi' 1) (T := hi' 0 - lo' 0)
        ha hβ0 ⟨by linarith [hlo 1, (hϑ 1).1], by linarith [hhi 1, (hϑ 1).2]⟩ (fun θ hθ => by
          have h := hA θ (hsub hθ)
          refine ⟨h.1, h.2.1, ?_⟩
          rw [abs_le]
          constructor <;> linarith [h.2.2.2.2.1, h.2.2.2.2.2.1, hlo 0, hhi 0, (hϑ 0).1, (hϑ 0).2]) C0
      refine ⟨c', C1', hc', hC1, hev.mono fun K hK θ hθ hβ => ?_⟩
      have e : P.QK_52m (fun _ => 2) K θ = QK (d := d) K P.ϑ0 θ := by
        simp only [NlBetaFamily.QK_52m, QK, NlBetaFamily.centK_52m, centK, NlBetaFamily.envK_52m, envK,
          hM.iτ, hM.iβ, hβ0e]
      rw [e]; exact hK θ hθ hβ }

/-! ### The family -/

section Fam
variable (θlo θhi ϑ : Fin 3 → ℝ)

lemma link1_55i (h1 : 0 < θlo 1) : θlo 1 / 2 < θlo 1 := by linarith
lemma link2_55i (h2 : (d : ℝ) < 2 * θlo 2) : (θlo 2 + d / 2) / 2 < θlo 2 := by linarith

/-- **The Matérn `(τ, a, β)` family with truth `ϑ`**; the links are the identity on `{a > ¾θlo_a, β > (6θlo_β + d)/8}`,
a neighbourhood of the box. -/
def famD4_55i (h1 : 0 < θlo 1) (h2 : (d : ℝ) < 2 * θlo 2) (hϑ : ∀ i, θlo i < ϑ i) : NlBetaFamily 3 0 d :=
  maternJetNlBeta_52t (d := d) (affLinkData (link1_55i θlo h1)) (affLinkData (link2_55i θlo h2))
    (by linarith : (0 : ℝ) < θlo 1 / 2) (by linarith : (d : ℝ) < 2 * ((θlo 2 + d / 2) / 2)) (ϑ 0) (ϑ 1) (ϑ 2)
    (affLink_of_le (by linarith [hϑ 1])) (affLink_of_le (by linarith [hϑ 2]))
    (affLinkD_of_le (by linarith [hϑ 2])) (by linarith [hϑ 2]) 0

/-- The open neighbourhood `Θ'` of the box. -/
def loD4_55i (d : ℕ) (θlo : Fin 3 → ℝ) : Fin 3 → ℝ := ![θlo 0 - 1, 7 / 8 * θlo 1, (7 * θlo 2 + d / 2) / 8]
def hiD_55i {q : ℕ} (ε : ℝ) (θhi : Fin q → ℝ) : Fin q → ℝ := fun i => θhi i + ε

variable {θlo θhi ϑ}

lemma famD4_ϑ0_55i (h1 : 0 < θlo 1) (h2 : (d : ℝ) < 2 * θlo 2) (hϑ : ∀ i, θlo i < ϑ i) :
    (famD4_55i θlo ϑ h1 h2 hϑ).ϑ0 = ϑ := by
  show ![ϑ 0, ϑ 1, ϑ 2] = ϑ
  ext i; fin_cases i <;> rfl

/-- On `Θ'` the family **is** the Matérn family: `ℓ_ϑ(ω) = τ − β log(a + |ω|²)`. -/
theorem famD4_maternOn_55i {ε : ℝ} (hε : 0 < ε) (h1 : 0 < θlo 1) (h2 : (d : ℝ) < 2 * θlo 2) (hϑ : ∀ i, θlo i < ϑ i ∧ ϑ i < θhi i) :
    MaternOn_52t (famD4_55i θlo ϑ h1 h2 fun i => (hϑ i).1) (obox_55i (loD4_55i d θlo) (hiD_55i ε θhi)) := by
  have h := maternJetNlBeta_maternOn_52t (d := d) (r := 0) (by linarith : (0 : ℝ) < θlo 1 / 2) (link1_55i θlo h1)
    (link2_55i θlo h2) (by linarith : (d : ℝ) < 2 * ((θlo 2 + d / 2) / 2)) (ϑ 0) (ϑ 1) (ϑ 2)
    (by linarith [(hϑ 1).1]) (by linarith [(hϑ 2).1]) 0
  have hsub : obox_55i (loD4_55i d θlo) (hiD_55i ε θhi) ⊆
      thetaStar_52t (θlo 1 / 2) (θlo 1) ((θlo 2 + d / 2) / 2) (θlo 2) := fun θ hθ => by
    have h' := mem_obox_55i.1 hθ
    have e1 : 7 / 8 * θlo 1 < θ 1 := (h' 1).1
    have e2 : (7 * θlo 2 + d / 2) / 8 < θ 2 := (h' 2).1
    exact ⟨by linarith, by linarith⟩
  exact { iτ := h.iτ, iβ := h.iβ, isOpen := obox_open_55i _ _
          mem0 := by
            rw [famD4_ϑ0_55i, mem_obox_55i]
            intro i
            refine ⟨?_, by unfold hiD_55i; linarith [(hϑ i).2]⟩
            fin_cases i
            · show θlo 0 - 1 < ϑ 0; linarith [(hϑ 0).1]
            · show 7 / 8 * θlo 1 < ϑ 1; linarith [(hϑ 1).1]
            · show (7 * θlo 2 + d / 2) / 8 < ϑ 2; linarith [(hϑ 2).1]
          a_pos := fun θ hθ => h.a_pos θ (hsub hθ), ell := fun θ hθ => h.ell θ (hsub hθ) }

/-- **`ass:nlbeta`, `ass:F` and `ass:scorebounds` for the Matérn family, `d ≥ 4`, every truth**: for every box
`Θ = [θlo, θhi]` with `θlo_a > 0`, `θlo_β > d/2` and every `ϑ` in its interior, the packages `NlBetaAssH2_53o` and
`QuNearF3w` hold on an open box `Θ' ⊇ Θ` (upper margin any `ε > 0`). -/
theorem matern_pkg_d4_55i {ε : ℝ} (hε : 0 < ε) (hd4 : 4 ≤ d) (h1 : 0 < θlo 1) (h2 : (d : ℝ) < 2 * θlo 2)
    (hϑ : ∀ i, θlo i < ϑ i ∧ ϑ i < θhi i) :
    (∃ c C : ℝ, (famD4_55i θlo ϑ h1 h2 fun i => (hϑ i).1).NlBetaAssH2_53o (Icc θlo θhi)
      (obox_55i (loD4_55i d θlo) (hiD_55i ε θhi)) {0} {0} (loD4_55i d θlo 2) (hiD_55i ε θhi 2) (fun _ => 2) d
      (fun θ _ ω a => mD2ℓ θ ω a) (fun _ _ _ => 0) c C) ∧
    ∃ CG, (famD4_55i θlo ϑ h1 h2 fun i => (hϑ i).1).QuNearF3w (obox_55i (loD4_55i d θlo) (hiD_55i ε θhi))
      (fun _ => 2) CG := by
  have hM := famD4_maternOn_55i (d := d) hε h1 h2 hϑ
  have ha : 0 < loD4_55i d θlo 1 := by show 0 < 7 / 8 * θlo 1; linarith
  have hb : (d : ℝ) < 2 * loD4_55i d θlo 2 := by show (d : ℝ) < 2 * ((7 * θlo 2 + d / 2) / 8); linarith
  constructor
  · obtain ⟨c, C, h⟩ := pkg_d4_55i (lo := θlo) (hi := θhi) hM hd4 (fun i => by
      fin_cases i
      · show θlo 0 - 1 < θlo 0; linarith
      · show 7 / 8 * θlo 1 < θlo 1; linarith
      · show (7 * θlo 2 + d / 2) / 8 < θlo 2; linarith) (fun i => by unfold hiD_55i; linarith)
      (by rw [famD4_ϑ0_55i]; exact hϑ) ha hb
    exact ⟨c, C, R53o.nlBetaAssH2_of_r0_53o h⟩
  · refine ⟨_, maternOn_quNearF3w_53c hM (al := loD4_55i d θlo 1) (B := hiD_55i ε θhi 2) ha
      (fun θ hθ => (mem_obox_55i.1 hθ 1).1.le) (fun θ hθ => ?_)⟩
    have h := mem_obox_55i.1 hθ 2
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [abs_of_nonneg (by linarith [h.1])]; exact h.2.le

end Fam

end MLEJets.Bridge.R55i
