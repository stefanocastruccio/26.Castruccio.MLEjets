import MLEJets.Bridge.SemiAugCalc_56c

/-!
# `lem:semiaug` (supp/semipar.tex), full statement

`lem_semiaug_paper_56c`: for a deviation `h_⋆` as in `sec:semipar` (`Deviation`) there is `δ > 0`, depending on the
constants of `h_⋆` only, and for all constants `c, C` there are `c', C' > 0` such that for EVERY working family `f`, every
base point and all parameter sets, with nuisance `(η,t) ∈ H × [0,1] ⊆ H' × (-δ,1+δ)`:

| clause of the paper | conjunct |
|---|---|
| `ass:ellip` and `ass:scorebounds` transfer, same jet coordinates (same `kind`, `sm`), nuisance order `γ'` | 1 (at the truth, on `U × H' × (-δ,1+δ)`), 2 (uniformly on `Θ' × H' × (-δ,1+δ)`), 3 (`ω`-gradients of the second derivatives, any `V × K`) |
| the jet score symbols do not depend on `t` | 4 (first and second jet derivatives of `log f` equal those of the working family; the mixed derivatives in `(ϑ,t)` vanish) |
| the spectral ratio of two parameters with the same `t` | 5 |
| proof: `∂_t log f`, `∂_t² log f`, mixed derivatives in `(η,t)` | 6 |
| proof: grid assumptions A-B, E-F, H(i), J(i)-(ii), K(i), nlbeta(i) (`h_⋆` of class `C¹`, as these ask for `C¹` in `ω`) | 7-12 |

The definitions are in `SemiAugDefs_56c`, the derivatives in `SemiAugCalc_56c`. No `sorry`, no `axiom`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

open Set Filter Topology

namespace MLEJets.SemiAug56c

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace Deviation
variable {γ' : ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {ch Ch : ℝ}

/-- The upper constant of the augmented family. -/
def upC (H : Deviation γ' h ch Ch) (C : ℝ) : ℝ :=
  C + (2 * Ch / H.lo + Ch / H.lo + (Ch / H.lo) ^ 2 + Ch / H.lo ^ 2 + 2 * (Ch / H.lo) * (Ch / H.lo ^ 2)) + C * H.hi +
    (C * H.hi + 2 * Ch) / H.lo + (C * H.hi + 2 * C * Ch) / H.lo

/-- The inequalities on constants used below. -/
structure Consts (H : Deviation γ' h ch Ch) (C C' : ℝ) : Prop where
  C'_pos : 0 < C'
  h0 : C ≤ C'
  h1 : C + Ch / H.lo ≤ C'
  h2 : C + (Ch / H.lo) ^ 2 ≤ C'
  h3 : C + 2 * Ch / H.lo ≤ C'
  h4 : C + Ch / H.lo ^ 2 ≤ C'
  h5 : C + 2 * (Ch / H.lo) * (Ch / H.lo ^ 2) ≤ C'
  h6 : C * H.hi ≤ C'
  h7 : C * H.hi + 2 * Ch ≤ C' * H.lo
  h8 : C * H.hi + 2 * C * Ch ≤ C' * H.lo

lemma consts (H : Deviation γ' h ch Ch) {C : ℝ} (hC : 0 < C) : H.Consts C (H.upC C) := by
  have hl := H.lo_pos
  have hh := H.hi_pos
  have hCh := H.Ch_pos
  have a1 : 0 < 2 * Ch / H.lo := by positivity
  have a2 : 0 < Ch / H.lo := by positivity
  have a3 : 0 < (Ch / H.lo) ^ 2 := by positivity
  have a4 : 0 < Ch / H.lo ^ 2 := by positivity
  have a5 : 0 < 2 * (Ch / H.lo) * (Ch / H.lo ^ 2) := by positivity
  have a6 : 0 < C * H.hi := by positivity
  have a7 : 0 < (C * H.hi + 2 * Ch) / H.lo := by positivity
  have a8 : 0 < (C * H.hi + 2 * C * Ch) / H.lo := by positivity
  constructor
  all_goals first
    | (unfold upC; linarith)
    | (rw [← div_le_iff₀ hl]; unfold upC; linarith)

end Deviation

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  {kind : ι → JetKind} {sm : (ι → ℝ) → ℝ} {γ' : ℝ}
  {f : (ι → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {ch Ch : ℝ}
  {U V : Set (ι → ℝ)} {K H' : Set N} {S : Set ℝ} {c C C' : ℝ}

/-- `|a| ≤ A‖v‖`, `|b| ≤ B|s|` give `|a + b| ≤ (A+B)‖(v,s)‖`. -/
lemma add_le_pair {a b A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (v : N × ℝ) (ha : |a| ≤ A * ‖v.1‖) (hb : |b| ≤ B * |v.2|) :
    |a + b| ≤ (A + B) * ‖v‖ := by
  have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h2 : |v.2| ≤ ‖v‖ := norm_snd_le v
  calc |a + b| ≤ |a| + |b| := abs_add_le _ _
    _ ≤ A * ‖v‖ + B * ‖v‖ := add_le_add (ha.trans (by gcongr)) (hb.trans (by gcongr))
    _ = _ := by ring

lemma pair_mul_le (v v' : N × ℝ) : ‖v.1‖ * ‖v'.1‖ ≤ ‖v‖ * ‖v'‖ ∧ |v.2 * v'.2| ≤ ‖v‖ * ‖v'‖ := by
  refine ⟨mul_le_mul (norm_fst_le v) (norm_fst_le v') (norm_nonneg _) (norm_nonneg _), ?_⟩
  rw [abs_mul]
  exact mul_le_mul (norm_snd_le v) (norm_snd_le v') (abs_nonneg _) (norm_nonneg _)

variable (H : Deviation γ' h ch Ch) (hγ : 0 ≤ γ')
include H hγ

lemma pos_T : ∀ t ∈ Ioo (-H.del) (1 + H.del), ∀ ω, 0 < 1 + t * h ω := fun _ ht ω => H.q_pos hγ ht ω

/-! ### The transfers, one per assumption -/

lemma aug_evenCont (hf : EvenCont f V K) : EvenCont (aug f h) V (K ×ˢ S) where
  even θ hθ e he ω := by unfold aug; rw [hf.even θ hθ e.1 he.1, H.even]
  cont θ hθ e he := (hf.cont θ hθ e.1 he.1).mul
    (continuous_const.add (continuous_const.mul (Differentiable.continuous (fun ω => (H.grad ω).1))))

lemma aug_twoSided (hc : 0 < c) (hC : 0 < C) (hC' : H.Consts C C') (hS : S ⊆ Ioo (-H.del) (1 + H.del))
    (hf : TwoSided sm f V K c C) : TwoSided sm (aug f h) V (K ×ˢ S) (c * H.lo) C' := by
  intro θ hθ e he ω
  obtain ⟨h1, h2⟩ := hf θ hθ e.1 he.1 ω
  obtain ⟨g1, g2⟩ := H.q_bounds hγ (hS he.2) ω
  have hw := w_pos (2 * sm θ) ω
  have hl := H.lo_pos
  have hq := H.q_pos hγ (hS he.2) ω
  unfold aug
  constructor
  · calc c * H.lo * w (2 * sm θ) ω = (c * w (2 * sm θ) ω) * H.lo := by ring
      _ ≤ _ := mul_le_mul h1 g1 hl.le ((by positivity : 0 ≤ c * w (2 * sm θ) ω).trans h1)
  · calc _ ≤ (C * w (2 * sm θ) ω) * H.hi := mul_le_mul h2 g2 hq.le (by positivity)
      _ = (C * H.hi) * w (2 * sm θ) ω := by ring
      _ ≤ _ := by have := hC'.h6; gcongr

lemma aug_scoreBounds (hC : 0 < C) (hC' : H.Consts C C') (hU : IsOpen U) (hH' : IsOpen H')
    (hf : ScoreBounds kind γ' f U H' C) :
    ScoreBounds kind γ' (aug f h) U (H' ×ˢ Ioo (-H.del) (1 + H.del)) C' where
  pos θ hθ e he ω := mul_pos (hf.pos θ hθ e.1 he.1 ω) (H.q_pos hγ he.2 ω)
  c2 ω := aug_c2 hf.pos (pos_T H hγ) (hf.c2 ω)
  jet θ hθ e he ω a := by
    rw [aug_Dj hU hf.pos (pos_T H hγ) hθ he]
    refine (hf.jet θ hθ e.1 he.1 ω a).trans ?_
    have := env_pos (kind a) ω; have := hC'.h0; gcongr
  nuis θ hθ e he ω v := by
    rw [aug_Dn hU hH' isOpen_Ioo hf.pos (pos_T H hγ) (hf.c2 ω) hθ he v]
    have hw := w_pos γ' ω
    have hl := H.lo_pos
    have hCh := H.Ch_pos
    refine (add_le_pair (A := C * w γ' ω) (B := Ch / H.lo * w γ' ω) (by positivity) (by positivity) v
      (hf.nuis θ hθ e.1 he.1 ω v.1) ?_).trans ?_
    · rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (H.ratio_le hγ he.2 ω) (abs_nonneg _)
    · rw [← add_mul]; have := hC'.h1; gcongr
  jetjet θ hθ e he ω a b := by
    rw [aug_DjDj hU hf.pos (pos_T H hγ) hθ he]
    refine (hf.jetjet θ hθ e.1 he.1 ω a b).trans ?_
    have := env_pos (kind a) ω; have := env_pos (kind b) ω; have := hC'.h0; gcongr
  nuisjet θ hθ e he ω a v := by
    rw [aug_DnDj hU hH' isOpen_Ioo hf.pos (pos_T H hγ) hθ he]
    refine (hf.nuisjet θ hθ e.1 he.1 ω a v.1).trans ?_
    have := env_pos (kind a) ω; have := w_pos γ' ω; have := hC'.h0; have := hC'.C'_pos
    have := norm_fst_le v; gcongr
  nuisnuis θ hθ e he ω v v' := by
    rw [aug_DnDn hU hH' isOpen_Ioo hf.pos (pos_T H hγ) (hf.c2 ω) hθ he v v']
    have hw := w_pos γ' ω
    have hl := H.lo_pos
    have hCh := H.Ch_pos
    obtain ⟨p1, p2⟩ := pair_mul_le v v'
    have hr := H.ratio_le hγ he.2 ω
    have hsq : (h ω / (1 + e.2 * h ω)) ^ 2 ≤ (Ch / H.lo) ^ 2 * w γ' ω := by
      rw [← sq_abs]
      calc _ ≤ (Ch / H.lo * w γ' ω) ^ 2 := by gcongr
        _ = (Ch / H.lo) ^ 2 * w γ' ω * w γ' ω := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (w_le_one hγ ω)
    calc _ ≤ C * w γ' ω * (‖v.1‖ * ‖v'.1‖) + |v.2 * v'.2| * (h ω / (1 + e.2 * h ω)) ^ 2 := by
          refine (abs_add_le _ _).trans (add_le_add (hf.nuisnuis θ hθ e.1 he.1 ω v.1 v'.1) ?_)
          rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (h ω / (1 + e.2 * h ω)))]
      _ ≤ C * w γ' ω * (‖v‖ * ‖v'‖) + (‖v‖ * ‖v'‖) * ((Ch / H.lo) ^ 2 * w γ' ω) := by gcongr
      _ = (C + (Ch / H.lo) ^ 2) * w γ' ω * (‖v‖ * ‖v'‖) := by ring
      _ ≤ _ := by have := hC'.h2; gcongr

/-- `|∇_ω log f|` for the augmented family. -/
lemma aug_gradLog (hC : 0 < C) (hC' : H.Consts C C') (hpos : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω, 0 < f θ η ω)
    {θ : ι → ℝ} (hθ : θ ∈ U) {e : N × ℝ} (he : e ∈ H' ×ˢ Ioo (-H.del) (1 + H.del))
    (hf : GradLe (fun ω => lg f ω θ e.1) (fun ω => C * w 1 ω)) :
    GradLe (fun ω => lg (aug f h) ω θ e) (fun ω => C' * w 1 ω) := by
  have heq : (fun ω => lg (aug f h) ω θ e) = fun ω => lg f ω θ e.1 + Real.log (1 + e.2 * h ω) :=
    funext fun ω => aug_lg hpos (pos_T H hγ) hθ he ω
  rw [heq]
  refine (hf.add (H.grad_log hγ he.2)).mono fun ω => ?_
  have hw := w_pos γ' ω
  have hw1 := w_pos 1 ω
  have hl := H.lo_pos
  have hCh := H.Ch_pos
  calc _ ≤ C * w 1 ω + 2 * Ch / H.lo * (1 * w 1 ω) := by have := w_le_one hγ ω; gcongr
    _ = (C + 2 * Ch / H.lo) * w 1 ω := by ring
    _ ≤ _ := by have := hC'.h3; gcongr

lemma aug_scoreGrad (hC : 0 < C) (hC' : H.Consts C C') (hU : IsOpen U) (hH' : IsOpen H') (hVU : V ⊆ U) (hKH : K ⊆ H')
    (hS : S ⊆ Ioo (-H.del) (1 + H.del)) (hb : ScoreBounds kind γ' f U H' C) (hf : ScoreGrad kind γ' f V K C) :
    ScoreGrad kind γ' (aug f h) V (K ×ˢ S) C' where
  log θ hθ e he := aug_gradLog H hγ hC hC' hb.pos (hVU hθ) ⟨hKH he.1, hS he.2⟩ (hf.log θ hθ e.1 he.1)
  jet θ hθ e he a := by
    have heq : (fun ω => Dj a (lg (aug f h) ω) θ e + (kind a).ctr ω) =
        fun ω => Dj a (lg f ω) θ e.1 + (kind a).ctr ω :=
      funext fun ω => by rw [aug_Dj hU hb.pos (pos_T H hγ) (hVU hθ) ⟨hKH he.1, hS he.2⟩]
    rw [heq]
    refine (hf.jet θ hθ e.1 he.1 a).mono fun ω => ?_
    have := env_pos (kind a) ω; have := w_pos 1 ω; have := hC'.h0; gcongr
  nuis θ hθ e he v := by
    have heq : (fun ω => Dn v (lg (aug f h) ω) θ e) =
        fun ω => Dn v.1 (lg f ω) θ e.1 + v.2 * (h ω / (1 + e.2 * h ω)) :=
      funext fun ω => aug_Dn hU hH' isOpen_Ioo hb.pos (pos_T H hγ) (hb.c2 ω) (hVU hθ) ⟨hKH he.1, hS he.2⟩ v
    rw [heq]
    refine ((hf.nuis θ hθ e.1 he.1 v.1).add ((H.grad_ratio hγ (hS he.2)).const_mul v.2)).mono fun ω => ?_
    have := w_pos γ' ω; have := w_pos 1 ω; have hl := H.lo_pos; have hCh := H.Ch_pos
    have h1 := norm_fst_le v
    have h2 : |v.2| ≤ ‖v‖ := norm_snd_le v
    calc _ ≤ C * (w γ' ω * w 1 ω) * ‖v‖ + ‖v‖ * (Ch / H.lo ^ 2 * (w γ' ω * w 1 ω)) := by gcongr
      _ = (C + Ch / H.lo ^ 2) * (w γ' ω * w 1 ω) * ‖v‖ := by ring
      _ ≤ _ := by have := hC'.h4; gcongr

lemma aug_scoreGrad2 (hC : 0 < C) (hC' : H.Consts C C') (hU : IsOpen U) (hH' : IsOpen H') (hVU : V ⊆ U)
    (hKH : K ⊆ H') (hS : S ⊆ Ioo (-H.del) (1 + H.del)) (hb : ScoreBounds kind γ' f U H' C)
    (hf : ScoreGrad2 kind γ' f V K C) : ScoreGrad2 kind γ' (aug f h) V (K ×ˢ S) C' where
  jetjet θ hθ e he a b := by
    have heq : (fun ω => Dj b (Dj a (lg (aug f h) ω)) θ e) = fun ω => Dj b (Dj a (lg f ω)) θ e.1 :=
      funext fun ω => aug_DjDj hU hb.pos (pos_T H hγ) (hVU hθ) ⟨hKH he.1, hS he.2⟩ ω a b
    rw [heq]
    refine (hf.jetjet θ hθ e.1 he.1 a b).mono fun ω => ?_
    have := env_pos (kind a) ω; have := env_pos (kind b) ω; have := w_pos 1 ω; have := hC'.h0; gcongr
  nuisjet θ hθ e he a v := by
    have heq : (fun ω => Dn v (Dj a (lg (aug f h) ω)) θ e) = fun ω => Dn v.1 (Dj a (lg f ω)) θ e.1 :=
      funext fun ω => aug_DnDj hU hH' isOpen_Ioo hb.pos (pos_T H hγ) (hVU hθ) ⟨hKH he.1, hS he.2⟩ ω a v
    rw [heq]
    refine (hf.nuisjet θ hθ e.1 he.1 a v.1).mono fun ω => ?_
    have := env_pos (kind a) ω; have := w_pos γ' ω; have := w_pos 1 ω; have := hC'.h0; have := hC'.C'_pos
    have := norm_fst_le v; gcongr
  nuisnuis θ hθ e he v v' := by
    have heq : (fun ω => Dn v' (Dn v (lg (aug f h) ω)) θ e) =
        fun ω => Dn v'.1 (Dn v.1 (lg f ω)) θ e.1 + -(v.2 * v'.2) * (h ω / (1 + e.2 * h ω)) ^ 2 :=
      funext fun ω => aug_DnDn hU hH' isOpen_Ioo hb.pos (pos_T H hγ) (hb.c2 ω) (hVU hθ) ⟨hKH he.1, hS he.2⟩ v v'
    rw [heq]
    refine ((hf.nuisnuis θ hθ e.1 he.1 v.1 v'.1).add
      ((H.grad_ratio_sq hγ (hS he.2)).const_mul (-(v.2 * v'.2)))).mono fun ω => ?_
    have := w_pos γ' ω; have := w_pos 1 ω; have hl := H.lo_pos; have hCh := H.Ch_pos
    obtain ⟨p1, p2⟩ := pair_mul_le v v'
    rw [abs_neg]
    calc _ ≤ C * (w γ' ω * w 1 ω) * (‖v‖ * ‖v'‖) +
          (‖v‖ * ‖v'‖) * (2 * (Ch / H.lo) * (Ch / H.lo ^ 2) * (w γ' ω * w 1 ω)) := by gcongr
      _ = (C + 2 * (Ch / H.lo) * (Ch / H.lo ^ 2)) * (w γ' ω * w 1 ω) * (‖v‖ * ‖v'‖) := by ring
      _ ≤ _ := by have := hC'.h5; gcongr

/-- `ass:F`. -/
lemma aug_assF (h1 : ContDiff ℝ 1 h) (hC : 0 < C) (hC' : H.Consts C C') (hU : IsOpen U) (hVU : V ⊆ U)
    (hS : S ⊆ Ioo (-H.del) (1 + H.del)) (hf : AssF kind f U V K C) : AssF kind (aug f h) U V (K ×ˢ S) C' where
  pos θ hθ e he ω := mul_pos (hf.pos θ hθ e.1 he.1 ω) (H.q_pos hγ (hS he.2) ω)
  c2 e he ω := ((hf.c2 e.1 he.1 ω).add (contDiffOn_const (c := Real.log (1 + e.2 * h ω)))).congr fun θ hθ =>
    aug_lg hf.pos (fun t ht => pos_T H hγ t (hS ht)) hθ he ω
  i θ hθ e he ω a := by
    rw [aug_Dj hU hf.pos (fun t ht => pos_T H hγ t (hS ht)) hθ he]
    refine (hf.i θ hθ e.1 he.1 ω a).trans ?_
    have := env_pos (kind a) ω; have := hC'.h0; gcongr
  ii θ hθ e he ω a b := by
    rw [aug_DjDj hU hf.pos (fun t ht => pos_T H hγ t (hS ht)) hθ he]
    refine (hf.ii θ hθ e.1 he.1 ω a b).trans ?_
    have := env_pos (kind a) ω; have := env_pos (kind b) ω; have := hC'.h0; gcongr
  iii_c1 θ hθ e he := by
    have heq : (fun ω => lg (aug f h) ω θ e) = fun ω => lg f ω θ e.1 + Real.log (1 + e.2 * h ω) :=
      funext fun ω => aug_lg hf.pos (fun t ht => pos_T H hγ t (hS ht)) (hVU hθ) he ω
    rw [heq]
    exact (hf.iii_c1 θ hθ e.1 he.1).add
      ((contDiff_const.add (contDiff_const.mul h1)).log fun ω => (H.q_pos hγ (hS he.2) ω).ne')
  iii_c1' θ hθ e he a := by
    have heq : (fun ω => Dj a (lg (aug f h) ω) θ e) = fun ω => Dj a (lg f ω) θ e.1 :=
      funext fun ω => aug_Dj hU hf.pos (fun t ht => pos_T H hγ t (hS ht)) (hVU hθ) he ω a
    rw [heq]; exact hf.iii_c1' θ hθ e.1 he.1 a
  iii θ hθ e he := aug_gradLog H hγ hC hC' hf.pos (hVU hθ) ⟨he.1, hS he.2⟩ (hf.iii θ hθ e.1 he.1)
  iii' θ hθ e he a := by
    have heq : (fun ω => Dj a (lg (aug f h) ω) θ e + (kind a).ctr ω) =
        fun ω => Dj a (lg f ω) θ e.1 + (kind a).ctr ω :=
      funext fun ω => by rw [aug_Dj hU hf.pos (fun t ht => pos_T H hγ t (hS ht)) (hVU hθ) he]
    rw [heq]
    refine (hf.iii' θ hθ e.1 he.1 a).mono fun ω => ?_
    have := env_pos (kind a) ω; have := w_pos 1 ω; have := hC'.h0; gcongr

/-- `∇_ω{G(1+th_⋆)}` for `|G| ≤ A f`, `|∇G| ≤ A w₁ f`. -/
lemma grad_mul_q {G F : EuclideanSpace ℝ (Fin d) → ℝ} {A B : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (ht : t ∈ Ioo (-H.del) (1 + H.del)) (hG : ContDiff ℝ 1 G) (ω : EuclideanSpace ℝ (Fin d)) (hF : 0 ≤ F ω)
    (hA : 0 ≤ A ω) (hB : 0 ≤ B ω) (h0 : |G ω| ≤ B ω * F ω) (h1 : ‖fderiv ℝ G ω‖ ≤ A ω * w 1 ω * F ω)
    (hAB : A ω * H.hi + 2 * B ω * Ch ≤ C' * H.lo) (hC'0 : 0 ≤ C') :
    ‖fderiv ℝ (fun ω => G ω * (1 + t * h ω)) ω‖ ≤ C' * w 1 ω * (F ω * (1 + t * h ω)) := by
  have hg := ((hG.differentiable (by norm_num)) ω).hasFDerivAt.mul (H.q_hasFDerivAt t ω)
  have h2 : fderiv ℝ (fun ω => G ω * (1 + t * h ω)) ω = _ := hg.fderiv
  obtain ⟨g1, g2⟩ := H.q_bounds hγ ht ω
  have hq := H.q_pos hγ ht ω
  have hw := w_pos γ' ω
  have hw1 := w_pos 1 ω
  have hCh := H.Ch_pos
  have hgr : ‖fderiv ℝ h ω‖ ≤ Ch * w 1 ω := (H.grad ω).2.trans (by
    have := w_le_one hγ ω
    calc Ch * (w γ' ω * w 1 ω) ≤ Ch * (1 * w 1 ω) := by gcongr
      _ = _ := by ring)
  rw [h2]
  calc _ ≤ ‖G ω • (t • fderiv ℝ h ω)‖ + ‖(1 + t * h ω) • fderiv ℝ G ω‖ := norm_add_le _ _
    _ = |G ω| * (|t| * ‖fderiv ℝ h ω‖) + (1 + t * h ω) * ‖fderiv ℝ G ω‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hq]
    _ ≤ (B ω * F ω) * (2 * (Ch * w 1 ω)) + H.hi * (A ω * w 1 ω * F ω) := by
        have := H.abs_le_two ht; have := H.hi_pos
        gcongr
    _ = (A ω * H.hi + 2 * B ω * Ch) * (w 1 ω * F ω) := by ring
    _ ≤ (C' * H.lo) * (w 1 ω * F ω) := by gcongr
    _ = C' * w 1 ω * (F ω * H.lo) := by ring
    _ ≤ _ := by gcongr

/-- `ass:B`. -/
lemma aug_assB (h1 : ContDiff ℝ 1 h) (hC : 0 < C) (hC' : H.Consts C C')
    (hpos : ∀ θ ∈ V, ∀ η ∈ K, ∀ ω, 0 < f θ η ω)
    (hS : S ⊆ Ioo (-H.del) (1 + H.del)) (hf : AssB kind f V K C) : AssB kind (aug f h) V (K ×ˢ S) C' where
  c2 e he ω := (hf.c2 e.1 he.1 ω).mul contDiffOn_const
  b1 θ hθ e he ω a := by
    have hq := H.q_pos hγ (hS he.2) ω
    have hfp := hpos θ hθ e.1 he.1 ω
    rw [aug_val_Dj, abs_mul, abs_of_pos hq]
    calc _ ≤ C * (kind a).env ω * f θ e.1 ω * (1 + e.2 * h ω) := by gcongr; exact hf.b1 θ hθ e.1 he.1 ω a
      _ = C * (kind a).env ω * aug f h θ e ω := by unfold aug; ring
      _ ≤ _ := by
        have : 0 < aug f h θ e ω := mul_pos hfp hq
        have := env_pos (kind a) ω; have := hC'.h0; gcongr
  b1' θ hθ e he ω a b := by
    have hq := H.q_pos hγ (hS he.2) ω
    have hfp := hpos θ hθ e.1 he.1 ω
    rw [aug_val_DjDj, abs_mul, abs_of_pos hq]
    calc _ ≤ C * ((kind a).env ω * (kind b).env ω) * f θ e.1 ω * (1 + e.2 * h ω) := by
          gcongr; exact hf.b1' θ hθ e.1 he.1 ω a b
      _ = C * ((kind a).env ω * (kind b).env ω) * aug f h θ e ω := by unfold aug; ring
      _ ≤ _ := by
        have : 0 < aug f h θ e ω := mul_pos hfp hq
        have := env_pos (kind a) ω; have := env_pos (kind b) ω; have := hC'.h0; gcongr
  b2c θ hθ e he := (hf.b2c θ hθ e.1 he.1).mul (contDiff_const.add (contDiff_const.mul h1))
  b2 θ hθ e he ω := by
    have hfp := hpos θ hθ e.1 he.1 ω
    refine grad_mul_q H hγ (F := f θ e.1) (A := fun _ => C) (B := fun _ => 1) (hS he.2) (hf.b2c θ hθ e.1 he.1) ω
      hfp.le hC.le zero_le_one (by rw [abs_of_pos hfp, one_mul]) (hf.b2 θ hθ e.1 he.1 ω) ?_ hC'.C'_pos.le
    have := hC'.h7; linarith
  b2c' θ hθ e he a := by
    have heq : (fun ω => Dj a (val (aug f h) ω) θ e) = fun ω => Dj a (val f ω) θ e.1 * (1 + e.2 * h ω) :=
      funext fun ω => aug_val_Dj θ e ω a
    rw [heq]; exact (hf.b2c' θ hθ e.1 he.1 a).mul (contDiff_const.add (contDiff_const.mul h1))
  b2' θ hθ e he a ω := by
    have heq : (fun ω => Dj a (val (aug f h) ω) θ e) = fun ω => Dj a (val f ω) θ e.1 * (1 + e.2 * h ω) :=
      funext fun ω => aug_val_Dj θ e ω a
    have hfp := hpos θ hθ e.1 he.1 ω
    have hen := env_pos (kind a) ω
    rw [heq]
    -- divide by the envelope: use `F = env · f`
    refine (grad_mul_q H hγ (F := fun ω => (kind a).env ω * f θ e.1 ω) (A := fun _ => C) (B := fun _ => C) (hS he.2)
      (hf.b2c' θ hθ e.1 he.1 a) ω (by positivity) hC.le hC.le ?_ ?_ hC'.h8 hC'.C'_pos.le).trans (le_of_eq ?_)
    · refine (hf.b1 θ hθ e.1 he.1 ω a).trans (le_of_eq (by ring))
    · refine (hf.b2' θ hθ e.1 he.1 a ω).trans (le_of_eq (by ring))
    · unfold aug; ring

lemma aug_assHi (hC : 0 < C) (hC' : H.Consts C C') (hU : IsOpen U) (hH' : IsOpen H') (hf : AssHi kind γ' f U H' C) :
    AssHi kind γ' (aug f h) U (H' ×ˢ Ioo (-H.del) (1 + H.del)) C' where
  γ'_gt := hf.γ'_gt
  pos θ hθ e he ω := mul_pos (hf.pos θ hθ e.1 he.1 ω) (H.q_pos hγ he.2 ω)
  c2 ω := aug_c2 hf.pos (pos_T H hγ) (hf.c2 ω)
  nuis θ hθ e he ω v := by
    rw [aug_Dn hU hH' isOpen_Ioo hf.pos (pos_T H hγ) (hf.c2 ω) hθ he v]
    have hw := w_pos γ' ω
    have hl := H.lo_pos
    have hCh := H.Ch_pos
    refine (add_le_pair (A := C * w γ' ω) (B := Ch / H.lo * w γ' ω) (by positivity) (by positivity) v
      (hf.nuis θ hθ e.1 he.1 ω v.1) ?_).trans ?_
    · rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (H.ratio_le hγ he.2 ω) (abs_nonneg _)
    · rw [← add_mul]; have := hC'.h1; gcongr
  nuisjet θ hθ e he ω a v := by
    rw [aug_DnDj hU hH' isOpen_Ioo hf.pos (pos_T H hγ) hθ he]
    refine (hf.nuisjet θ hθ e.1 he.1 ω a v.1).trans ?_
    have := env_pos (kind a) ω; have := w_pos γ' ω; have := hC'.h0; have := hC'.C'_pos
    have := norm_fst_le v; gcongr

lemma aug_nuisnuis (hC : 0 < C) (hC' : H.Consts C C') (hU : IsOpen U) (hH' : IsOpen H') (hf : AssHi kind γ' f U H' C)
    (h2 : ∀ θ ∈ U, ∀ η ∈ H', ∀ ω v v', |Dn v' (Dn v (lg f ω)) θ η| ≤ C * w γ' ω * (‖v‖ * ‖v'‖)) :
    ∀ θ ∈ U, ∀ e ∈ H' ×ˢ Ioo (-H.del) (1 + H.del), ∀ ω v v',
      |Dn v' (Dn v (lg (aug f h) ω)) θ e| ≤ C' * w γ' ω * (‖v‖ * ‖v'‖) := by
  intro θ hθ e he ω v v'
  rw [aug_DnDn hU hH' isOpen_Ioo hf.pos (pos_T H hγ) (hf.c2 ω) hθ he v v']
  have hw := w_pos γ' ω
  have hl := H.lo_pos
  have hCh := H.Ch_pos
  obtain ⟨p1, p2⟩ := pair_mul_le v v'
  have hr := H.ratio_le hγ he.2 ω
  have hsq : (h ω / (1 + e.2 * h ω)) ^ 2 ≤ (Ch / H.lo) ^ 2 * w γ' ω := by
    rw [← sq_abs]
    calc _ ≤ (Ch / H.lo * w γ' ω) ^ 2 := by gcongr
      _ = (Ch / H.lo) ^ 2 * w γ' ω * w γ' ω := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (w_le_one hγ ω)
  calc _ ≤ C * w γ' ω * (‖v.1‖ * ‖v'.1‖) + |v.2 * v'.2| * (h ω / (1 + e.2 * h ω)) ^ 2 := by
        refine (abs_add_le _ _).trans (add_le_add (h2 θ hθ e.1 he.1 ω v.1 v'.1) ?_)
        rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (h ω / (1 + e.2 * h ω)))]
    _ ≤ C * w γ' ω * (‖v‖ * ‖v'‖) + (‖v‖ * ‖v'‖) * ((Ch / H.lo) ^ 2 * w γ' ω) := by gcongr
    _ = (C + (Ch / H.lo) ^ 2) * w γ' ω * (‖v‖ * ‖v'‖) := by ring
    _ ≤ _ := by have := hC'.h2; gcongr

end

/-! ### The lemma -/

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **Lemma `lem:semiaug`** (supp/semipar.tex), with the transfers of the grid assumptions from its proof. See the
module docstring for the clause map. `δ` depends on the constants of `h_⋆` only; `c', C'` on those and on `c, C` only: they
do not depend on the family, the base point, the parameter sets, the frequency or `t`. -/
theorem lem_semiaug_paper_56c {γ' ch Ch : ℝ} (hγ : (d : ℝ) / 2 < γ') {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (H : Deviation γ' h ch Ch) :
    ∃ δ > (0 : ℝ), ∀ c C : ℝ, 0 < c → 0 < C → ∃ c' > (0 : ℝ), ∃ C' > (0 : ℝ),
      ∀ (kind : ι → JetKind) (sm : (ι → ℝ) → ℝ) (f : (ι → ℝ) → N → EuclideanSpace ℝ (Fin d) → ℝ),
      -- 1. `ass:ellip` and `ass:scorebounds` at the truth
      (∀ θ₀ U K H', AssEllipScore kind sm γ' f θ₀ U K H' c C →
        AssEllipScore kind sm γ' (aug f h) θ₀ U (K ×ˢ Icc 0 1) (H' ×ˢ Ioo (-δ) (1 + δ)) c' C') ∧
      -- 2. the same, uniformly on `Θ' × H' × (-δ,1+δ)`
      (∀ Θ' H', AssEllipScoreUnif kind sm γ' f Θ' H' c C →
        AssEllipScoreUnif kind sm γ' (aug f h) Θ' (H' ×ˢ Ioo (-δ) (1 + δ)) c' C') ∧
      -- 3. the `ω`-gradients of the second derivatives, on any `V × K` inside
      (∀ U H' V K, IsOpen U → IsOpen H' → V ⊆ U → K ⊆ H' → ScoreBounds kind γ' f U H' C →
        ScoreGrad2 kind γ' f V K C → ScoreGrad2 kind γ' (aug f h) V (K ×ˢ Ioo (-δ) (1 + δ)) C') ∧
      -- 4. the jet scores (and the second jet derivatives) do not depend on `t`; mixed derivatives in `(ϑ,t)` vanish
      (∀ U H', IsOpen U → IsOpen H' → (∀ θ ∈ U, ∀ η ∈ H', ∀ ω, 0 < f θ η ω) →
        ∀ θ ∈ U, ∀ η ∈ H', ∀ t ∈ Ioo (-δ) (1 + δ), ∀ ω a,
          Dj a (lg (aug f h) ω) θ (η, t) = Dj a (lg f ω) θ η ∧
          (∀ b, Dj b (Dj a (lg (aug f h) ω)) θ (η, t) = Dj b (Dj a (lg f ω)) θ η) ∧
          Dn ((0 : N), (1 : ℝ)) (Dj a (lg (aug f h) ω)) θ (η, t) = 0) ∧
      -- 5. the spectral ratio of two parameters with the same `t`
      (∀ θ η θ₁ η₁, ∀ t ∈ Ioo (-δ) (1 + δ), ∀ ω, aug f h θ (η, t) ω / aug f h θ₁ (η₁, t) ω = f θ η ω / f θ₁ η₁ ω) ∧
      -- 6. the `t`-derivatives, and the vanishing mixed derivatives in `(η,t)`
      (∀ U H', IsOpen U → IsOpen H' → ScoreBounds kind γ' f U H' C →
        ∀ θ ∈ U, ∀ η ∈ H', ∀ t ∈ Ioo (-δ) (1 + δ), ∀ ω,
          Dn ((0 : N), (1 : ℝ)) (lg (aug f h) ω) θ (η, t) = h ω / (1 + t * h ω) ∧
          Dn ((0 : N), (1 : ℝ)) (Dn ((0 : N), (1 : ℝ)) (lg (aug f h) ω)) θ (η, t) =
            -(h ω) ^ 2 / (1 + t * h ω) ^ 2 ∧
          ∀ v : N, Dn ((0 : N), (1 : ℝ)) (Dn (v, (0 : ℝ)) (lg (aug f h) ω)) θ (η, t) = 0) ∧
      (ContDiff ℝ 1 h →
        -- 7. `ass:A`, `ass:B`
        (∀ Θ' K, AssA sm f Θ' K c C ∧ AssB kind f Θ' K C →
          AssA sm (aug f h) Θ' (K ×ˢ Ioo (-δ) (1 + δ)) c' C' ∧ AssB kind (aug f h) Θ' (K ×ˢ Ioo (-δ) (1 + δ)) C') ∧
        -- 8. `ass:E`, `ass:F`
        (∀ θ₀ U K, IsOpen U → θ₀ ∈ U → AssE sm f θ₀ U K c C ∧ AssF kind f U {θ₀} K C →
          AssE sm (aug f h) θ₀ U (K ×ˢ Ioo (-δ) (1 + δ)) c' C' ∧
            AssF kind (aug f h) U {θ₀} (K ×ˢ Ioo (-δ) (1 + δ)) C') ∧
        -- 9. `ass:H`(i)
        (∀ U H', IsOpen U → IsOpen H' → AssHi kind γ' f U H' C →
          AssHi kind γ' (aug f h) U (H' ×ˢ Ioo (-δ) (1 + δ)) C') ∧
        -- 10. the bounds of `ass:J`
        (∀ Θ' K H', IsOpen Θ' → IsOpen H' → K ⊆ H' → AssJ12 kind sm γ' f Θ' K H' c C →
          AssJ12 kind sm γ' (aug f h) Θ' (K ×ˢ Icc 0 1) (H' ×ˢ Ioo (-δ) (1 + δ)) c' C') ∧
        -- 11. `ass:K`(i)
        (∀ Θ' K βlo βhi, IsOpen Θ' → AssKi kind sm f Θ' K βlo βhi c C →
          AssKi kind sm (aug f h) Θ' (K ×ˢ Ioo (-δ) (1 + δ)) βlo βhi c' C') ∧
        -- 12. `ass:nlbeta`(i)
        (∀ θ₀ Θ' K H' βlo βhi, IsOpen Θ' → θ₀ ∈ Θ' → IsOpen H' → K ⊆ H' →
          AssNlBetai kind sm γ' f θ₀ Θ' K H' βlo βhi c C →
          AssNlBetai kind sm γ' (aug f h) θ₀ Θ' (K ×ˢ Icc 0 1) (H' ×ˢ Ioo (-δ) (1 + δ)) βlo βhi c' C')) := by
  have hγ0 : 0 ≤ γ' := le_trans (by positivity) hγ.le
  have hT := pos_T H hγ0
  refine ⟨H.del, H.del_pos, fun c C hc hC => ⟨c * H.lo, mul_pos hc H.lo_pos, H.upC C, (H.consts hC).C'_pos, ?_⟩⟩
  have hC' := H.consts hC
  intro kind sm f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h1 => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro θ₀ U K H' hf
    exact
      { layout := hf.layout, γ'_gt := hf.γ'_gt, β₀_gt := hf.β₀_gt, U_open := hf.U_open, U_convex := hf.U_convex
        mem := hf.mem, H'_open := hf.H'_open.prod isOpen_Ioo, H'_convex := hf.H'_convex.prod (convex_Ioo _ _)
        sub := prod_mono hf.sub H.Icc_sub
        evenCont := aug_evenCont H hγ0 hf.evenCont
        ellip := aug_twoSided H hγ0 hc hC hC' H.Icc_sub hf.ellip
        bounds := aug_scoreBounds H hγ0 hC hC' hf.U_open hf.H'_open hf.bounds
        grad := aug_scoreGrad H hγ0 hC hC' hf.U_open hf.H'_open (singleton_subset_iff.2 hf.mem) hf.sub H.Icc_sub
          hf.bounds hf.grad }
  · intro Θ' H' hf
    exact
      { layout := hf.layout, γ'_gt := hf.γ'_gt, β_gt := hf.β_gt, Θ'_open := hf.Θ'_open, Θ'_convex := hf.Θ'_convex
        H'_open := hf.H'_open.prod isOpen_Ioo, H'_convex := hf.H'_convex.prod (convex_Ioo _ _)
        evenCont := aug_evenCont H hγ0 hf.evenCont
        ellip := aug_twoSided H hγ0 hc hC hC' Subset.rfl hf.ellip
        bounds := aug_scoreBounds H hγ0 hC hC' hf.Θ'_open hf.H'_open hf.bounds
        grad := aug_scoreGrad H hγ0 hC hC' hf.Θ'_open hf.H'_open Subset.rfl Subset.rfl Subset.rfl hf.bounds hf.grad }
  · intro U H' V K hU hH' hV hK hb hg
    exact aug_scoreGrad2 H hγ0 hC hC' hU hH' hV hK Subset.rfl hb hg
  · intro U H' hU hH' hpos θ hθ η hη t ht ω a
    refine ⟨aug_Dj hU hpos hT hθ ⟨hη, ht⟩ ω a, fun b => aug_DjDj hU hpos hT hθ ⟨hη, ht⟩ ω a b, ?_⟩
    rw [aug_DnDj hU hH' isOpen_Ioo hpos hT hθ ⟨hη, ht⟩]
    exact lineDeriv_zero
  · intro θ η θ₁ η₁ t ht ω
    exact mul_div_mul_right _ _ (hT t ht ω).ne'
  · intro U H' hU hH' hb θ hθ η hη t ht ω
    refine ⟨?_, ?_, fun v => ?_⟩
    · rw [aug_Dn hU hH' isOpen_Ioo hb.pos hT (hb.c2 ω) hθ ⟨hη, ht⟩]
      show lineDeriv ℝ _ _ 0 + _ = _
      rw [lineDeriv_zero]; ring
    · rw [aug_DnDn hU hH' isOpen_Ioo hb.pos hT (hb.c2 ω) hθ ⟨hη, ht⟩]
      show lineDeriv ℝ _ _ 0 + _ = _
      rw [lineDeriv_zero]; simp only [div_pow]; ring
    · rw [aug_DnDn hU hH' isOpen_Ioo hb.pos hT (hb.c2 ω) hθ ⟨hη, ht⟩]
      show lineDeriv ℝ _ _ 0 + _ = _
      rw [lineDeriv_zero]; ring
  · rintro Θ' K ⟨hA, hB⟩
    have hpos : ∀ θ ∈ Θ', ∀ η ∈ K, ∀ ω, 0 < f θ η ω := fun θ hθ η hη ω =>
      (mul_pos hc (w_pos _ ω)).trans_le (hA.ellip θ hθ η hη ω).1
    exact ⟨⟨hA.β_gt, aug_evenCont H hγ0 hA.evenCont, aug_twoSided H hγ0 hc hC hC' Subset.rfl hA.ellip⟩,
      aug_assB H hγ0 h1 hC hC' hpos Subset.rfl hB⟩
  · rintro θ₀ U K hU hθ ⟨hE, hF⟩
    exact ⟨⟨hE.β₀_gt, aug_evenCont H hγ0 hE.evenCont, aug_twoSided H hγ0 hc hC hC' Subset.rfl hE.ellip⟩,
      aug_assF H hγ0 h1 hC hC' hU (singleton_subset_iff.2 hθ) Subset.rfl hF⟩
  · intro U H' hU hH' hf
    exact aug_assHi H hγ0 hC hC' hU hH' hf
  · intro Θ' K H' hΘ hH' hK hf
    exact
      { ji := aug_twoSided H hγ0 hc hC hC' Subset.rfl hf.ji
        hi := aug_assHi H hγ0 hC hC' hΘ hH' hf.hi
        hiiA := ⟨hf.hiiA.β_gt, aug_evenCont H hγ0 hf.hiiA.evenCont,
          aug_twoSided H hγ0 hc hC hC' H.Icc_sub hf.hiiA.ellip⟩
        hiiB := aug_assB H hγ0 h1 hC hC' (fun θ hθ η hη ω => hf.hi.pos θ hθ η (hK hη) ω) H.Icc_sub hf.hiiB
        nuisnuis := aug_nuisnuis H hγ0 hC hC' hΘ hH' hf.hi hf.nuisnuis }
  · intro Θ' K βlo βhi hΘ hf
    exact ⟨hf.βlo_gt, hf.range, aug_evenCont H hγ0 hf.evenCont, aug_twoSided H hγ0 hc hC hC' Subset.rfl hf.ellip,
      aug_assF H hγ0 h1 hC hC' hΘ Subset.rfl Subset.rfl hf.F⟩
  · intro θ₀ Θ' K H' βlo βhi hΘ hθ hH' hK hf
    exact
      { βlo_gt := hf.βlo_gt, range := hf.range
        evenCont := aug_evenCont H hγ0 hf.evenCont
        ellip := aug_twoSided H hγ0 hc hC hC' Subset.rfl hf.ellip
        F := aug_assF H hγ0 h1 hC hC' hΘ Subset.rfl Subset.rfl hf.F
        nuis := aug_scoreBounds H hγ0 hC hC' hΘ hH' hf.nuis
        nuisGrad := aug_scoreGrad H hγ0 hC hC' hΘ hH' (singleton_subset_iff.2 hθ) hK H.Icc_sub hf.nuis hf.nuisGrad
        gradLog := fun θ hθ' e he => by
          have := aug_gradLog H hγ0 hC hC' hf.nuis.pos hθ' he
            ((hf.gradLog θ hθ' e.1 he.1).mono fun ω => by rw [w_one])
          exact this.mono fun ω => by rw [w_one] }

end

end MLEJets.SemiAug56c

#print axioms MLEJets.SemiAug56c.lem_semiaug_paper_56c
