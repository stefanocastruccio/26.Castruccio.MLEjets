import GaussianLean.Lattice.BandHalfSpace
import GaussianLean.Poisson.Euclidean

/-!
# The frequency set `𝒦 = sℤ^d ∩ B ∩ H` as a set of points

`bandPts d s K H = lcPt '' bandIdx`: the points of `sℤ^d` in the band `B = {K/2 ≤ |ω| ≤ K}` and the half-space `H`.
For `H` half-space-like (`H ∩ -H = ∅`):
* `bandPts_band`: every point is in the band;
* `bandPts_diff`: distinct points differ by a nonzero lattice vector `s q`;
* `bandPts_sum`: `-l = k + s q` with `q ≠ 0` for all `k, l` (`k + l ≠ 0` since `H ∩ -H = ∅`);
* `bandPts_card`, `sum_bandPts`: `#𝒦` and sums over `𝒦` agree with those over the index set.
These are the band, lattice and half-space hypotheses of `far_sparse_fold_range` / `farBlockGrid_of_class`.
-/

noncomputable section
set_option autoImplicit false

namespace GaussianLean

open Set Finset GaussianLean.Poisson
open scoped Classical

variable {d : ℕ}

/-- The points of `sℤ^d ∩ B ∩ H`. -/
def bandPts (d : ℕ) (s K : ℝ) (H : Set (EuclideanSpace ℝ (Fin d))) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (bandIdx d s K H).image (lcPt d s)

lemma lcPt_eq_smul (s : ℝ) (m : Fin d → ℤ) : lcPt d s m = s • zE m := by
  ext i; simp [lcPt, zE]

lemma lcPt_injective {s : ℝ} (hs : s ≠ 0) : Function.Injective (lcPt d s) := by
  intro m m' e
  funext i
  have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) e
  simp only [lcPt] at this
  exact_mod_cast mul_left_cancel₀ hs this

lemma bandPts_card {s K : ℝ} (hs : s ≠ 0) (H : Set (EuclideanSpace ℝ (Fin d))) :
    (bandPts d s K H).card = (bandIdx d s K H).card :=
  Finset.card_image_of_injective _ (lcPt_injective hs)

lemma sum_bandPts {s K : ℝ} (hs : s ≠ 0) (H : Set (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ k ∈ bandPts d s K H, φ k = ∑ m ∈ bandIdx d s K H, φ (lcPt d s m) :=
  Finset.sum_image fun _ _ _ _ e => lcPt_injective hs e

lemma mem_bandPts {s K : ℝ} (hs : 0 < s) {H : Set (EuclideanSpace ℝ (Fin d))} {k : EuclideanSpace ℝ (Fin d)}
    (hk : k ∈ bandPts d s K H) :
    ∃ m, k = lcPt d s m ∧ K / 2 ≤ ‖k‖ ∧ ‖k‖ ≤ K ∧ k ∈ H := by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk
  obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_bandIdx hs m).1 hm
  exact ⟨m, rfl, h1, h2, h3⟩

lemma bandPts_band {s K : ℝ} (hs : 0 < s) (H : Set (EuclideanSpace ℝ (Fin d))) :
    ∀ k ∈ bandPts d s K H, K / 2 ≤ ‖k‖ ∧ ‖k‖ ≤ K := fun k hk => by
  obtain ⟨-, -, h1, h2, -⟩ := mem_bandPts hs hk
  exact ⟨h1, h2⟩

lemma bandPts_diff {s K : ℝ} (hs : 0 < s) (H : Set (EuclideanSpace ℝ (Fin d))) :
    ∀ k ∈ bandPts d s K H, ∀ l ∈ bandPts d s K H, k ≠ l → ∃ q : Fin d → ℤ, q ≠ 0 ∧ l = k + s • zE q := by
  intro k hk l hl hkl
  obtain ⟨m, rfl, -⟩ := mem_bandPts hs hk
  obtain ⟨m', rfl, -⟩ := mem_bandPts hs hl
  refine ⟨m' - m, fun h0 => hkl ?_, ?_⟩
  · rw [sub_eq_zero.1 h0]
  · rw [lcPt_eq_smul, lcPt_eq_smul]
    ext i; simp [zE]; ring

lemma bandPts_sum {s K : ℝ} (hs : 0 < s) {H : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d)}
    (hH : HalfSpaceLike H u) :
    ∀ k ∈ bandPts d s K H, ∀ l ∈ bandPts d s K H, ∃ q : Fin d → ℤ, q ≠ 0 ∧ -l = k + s • zE q := by
  intro k hk l hl
  obtain ⟨m, rfl, -, -, hkH⟩ := mem_bandPts hs hk
  obtain ⟨m', rfl, -, -, hlH⟩ := mem_bandPts hs hl
  refine ⟨-(m + m'), fun h0 => hH.disj _ hlH ?_, ?_⟩
  · have e : m' = -m := by
      have := neg_eq_zero.1 h0
      exact (neg_eq_of_add_eq_zero_right this).symm
    have : -lcPt d s m' = lcPt d s m := by
      rw [e]; ext i; simp [lcPt]
    rw [this]; exact hkH
  · rw [lcPt_eq_smul, lcPt_eq_smul]
    ext i; simp [zE]; ring

end GaussianLean
