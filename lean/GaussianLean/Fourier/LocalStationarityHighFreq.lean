import Mathlib
import GaussianLean.Fourier.LocalStationarity

/-!
# Deprecated: Lemma `lem:locstat` with the gradient bound only at high frequencies

`lem_locstat_local` and its proof (`f_shift_sub_le_local`, `locCov_shift_sub_le_of_shift`, `lem_locstat_of_shift`)
now live in `Fourier/LocalStationarity.lean`, where `lem_locstat` is derived from it (one proof instead of two).
This module is a shim (see `DEPRECATED.md`) so that existing imports resolve.
-/
