import MLEJets.Bridge.ThmIndepKnown_56e
import MLEJets.Bridge.ThmIndepUnknown_56e

/-!
# `thm:indep` (`supp/part3.tex`, "Asymptotic independence and the limit experiment"), the whole theorem

**`thm_indep_paper_56e`** is the conjunction of the two cases of Assumption H(ii):
* `P3FoldModelABH.thm_indep_known_56e` (smoothness known: Assumptions A-B uniformly on `U × H`, C at `η₀`);
* `thm_indep_unknown_56e` (smoothness unknown: Assumptions E-F for every `η ∈ H`, G at `η₀`; centred coordinates).
In both, `H` is compact (not assumed convex), `H ⊆ H'`, `H'` open convex, Assumption H(i) on `U × H'`; the design is
`G_h = hℤ^d ∩ D`, `D ⊆ closure(int D)` bounded with `|∂D| = 0`; `Δ_h = diag(Ĩ_h(η₀))^{-1/2}`; the limit is along the whole
sequence `h_n → 0` (arbitrary).

Clause map (`F : FieldIndep_56e D μ x Dd H id Γ`):
| paper | Lean |
|---|---|
| `P_{ϑ₀+Δ_hu,η}` = law of `(Y(t))_{t∈G_h}`, spectral density `f_{ϑ₀+Δ_hu,η}`; `ϑ₀+Δ_hu ∈ U` for small `h` | conjunct 1 (`IsFieldDataLaw_56e`) |
| (a) the laws of the field on `D` at `(ϑ₀,η)`, `(ϑ₀,η₀)` are equivalent | `F.equiv` (laws of `(Y(t))_{t∈D}` on `ℝ^D`) |
| (a) `L_h(η) → L(η)` in `P₀`-probability, `L(η) = log dP_{ϑ₀,η}\|_D/dP₀\|_D` | `F.lik` (`dataL_56e`, `law_density_56e`; `limL_56e`) |
| (a) `P_{ϑ₀,η}`, `P₀` mutually contiguous | `F.contig` |
| (b) `(Z_h(η₀), L_h(η₁), …, L_h(η_k)) ⇒ (Z, L(η₁), …, L(η_k))`, `Z ∼ N(0,Γ)` independent of the field on `D` | `F.joint` (limit law `P₀ ⊗ N(0,Γ)`), and `F.mixing` (independence of every bounded functional of the field) |
| (c) `(P_{ϑ₀+Δ_hu,η}) → (N(u,Γ⁻¹) ⊗ P_{ϑ₀,η}\|_D)`, `u ∈ ℝ^q`, `η ∈ H` | `F.expConv` (`ExperimentsConverge_56e`: every base point, every finite family, laws of the likelihood ratios), `F.expContig` |

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`thm:indep`** (known and unknown smoothness); clause map in the module docstring. -/
theorem thm_indep_paper_56e :
    (type_of% @P3FoldModelABH.thm_indep_known_56e) ∧ (type_of% @thm_indep_unknown_56e) :=
  ⟨@P3FoldModelABH.thm_indep_known_56e, @thm_indep_unknown_56e⟩

end MLEJets.Bridge

#print axioms MLEJets.Bridge.thm_indep_paper_56e
