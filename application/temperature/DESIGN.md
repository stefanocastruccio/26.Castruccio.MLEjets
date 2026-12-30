# Temperature application: design (stage 1) and pilot

Part A was written after the data exploration (`code/explore.py`, `out/explore.log`, `out/explore.png`; no likelihood fit) and before
any likelihood fit. Part B reports the pilot, Part C the threats and the compute estimate. Units: km, degrees C.
Lessons taken from the two failed attempts: MODIS failed because the highest frequencies were set by sensor processing (pixel
smoothing), turbulence because the roughness depended on scale and the field was intermittent. Station data have no pixel
smoothing; the criterion stated in the turbulence design (stride contrasts and their calibration must hold before estimators are
compared) is the primary test here, and a simulation through the same code (B0) separates small-n effects from data effects.

## A. Design

### A1. Data, field, domain
- GHCN-Daily v3.35 (NOAA NCEI, public domain), by-year files 2014-2024 (`data/README.md`, `data/download.sh`).
- **Field: TMAX reported by morning observers** (observation hour 06, 07 or 08 local time; COOP stations). In this region about 70%
  of TMAX stations observe in the morning, and their TMAX is the maximum over the 24 h ending at about 07 LT (mostly the previous
  afternoon). Mixing them with midnight or evening observers would mix two different fields (time-of-observation offset of one
  day for most days, not a nugget). Using one observation class makes every station measure the same 24-h window. The date label
  is GHCN's (observation date). Sensitivity (not in the pilot): observation hour 07 only.
- **Domain D**: the rectangle [-400, 400] x [-380, 380] km in a Lambert azimuthal equal-area projection centred at (93.15 W, 41.0 N)
  (about 97.9-88.4 W, 37.6-44.4 N: Iowa, northern Missouri, Illinois west of Chicago, southern Minnesota and Wisconsin, eastern
  Nebraska and Kansas). Flat (station elevations 110-520 m), entirely in the Central time zone (one local-time window), and at
  least 40 km west of Lake Michigan. Chosen from station counts only (the IA-IL-IN box suggested in the brief crosses into the
  Eastern time zone and reaches Lake Michigan).
- **Anomalies**: per station, harmonic climatology (mean + 3 annual harmonics) fitted by least squares to the station's morning
  TMAX in 2014-2023 (at least 1500 observations), subtracted from 2024 values (out of sample). The daily spatial linear trend is
  part of the REML mean, not removed beforehand.
- **QC (fixed from the exploration, before any fit)**: GHCN Q-flag blank. (i) Station level: drop a station if, over 2024, its
  anomaly correlates with the median of its 8 nearest neighbours better on the previous or next day than on the same day, or
  less than 0.9 on the same day, or it has fewer than 60 days (14 of 349 stations dropped, 8 of them clearly one day out of
  phase: metadata observation time wrong). (ii) Day level: drop an observation whose difference from its 8-neighbour median
  exceeds 5 robust SDs of that day (about 1.5% of observations).
  After QC: 310 stations per day (median; 287-330), nearest-neighbour distance about 28 km.
- Exploration after QC (`out/explore.log`): OLS-detrended residual excess kurtosis median 0.33 (90% quantile 1.6; before QC
  1.9 and 9.8); pooled normalised semivariogram 0.27 at 0-25 km rising to 1.1 at 300-600 km (nugget about a quarter of the
  residual variance; local log-log slopes 0.2-0.7 in 12-250 km); directional semivariograms agree within about 10% (N-S slightly
  higher): **isotropic model**.

### A2. Replicates and designs
- **Replicates = days** of 2024. Pilot: 30 days, 6 January 2024 and every 12th day after it (all seasons). Full design: all 366 days.
  Each day is a separate experiment with its own parameters; every primary check uses within-day contrasts.
- **Nested designs within a day**: a random permutation of the day's stations (seed = date) defines nested subsets of fractions
  1/4, 1/2 and 1 (n about 78, 155, 310). Thinning is re-randomised every day, so a given station is not always in the small design.
  Fixed domain, increasing density: infill.

### A3. Model and estimators
- Gaussian field Y with isotropic Matérn covariance, d = 2, plus independent noise N(0, s2e) (station noise and microclimate: Part II,
  Theorems 4-5), mean linear in (x, y), handled by REML (Theorem 1(c)). phi = sigma^2 alpha^{2 nu}.
- **nu fixed** in the primary analysis, at the median over pilot days of nu-hat from the nu-free fit at full density, rounded to the
  nearest of {0.5, 1.0, 1.5} (rule fixed now; the value is reported in B). Sensitivity: nu free (the centred coordinate tau^c with
  L = log N_n, Theorem 4(c)).
- Jet coordinates (d = 2, nu known): log phi; with noise also s2e. alpha is a nuisance (d <= 3), estimated jointly.
- ML: REML over (log alpha, log g), g = s2e/sigma^2, sigma^2 profiled; L-BFGS-B, alpha in [1/5000, 1/5] per km (range 5-5000 km),
  g in [1e-6, 100]; start at the previous design's estimate, and also from 2 fixed starts at full density.
- **Information**: exact expected REML information at the full-density estimate, on each design:
  - *theory* (primary): for (log phi, s2e) with alpha fixed (Theorem 1(b), Theorem 4(b)); V_s = [I_s^{-1}]_{log phi};
  - *finite-sample* (secondary): for (log phi, log alpha, s2e).
- **Closed-form (QV) estimator, per the author's note**: the quadrature version of the closed-form estimator of Castruccio (2026),
  analysed in Corollary S-cor:quad (supplement, sec:quad), in d = 2 with J = 0 and nu fixed:
  X_k = sum_t w_t chi(t) e^{-i k.t} r(t), w_t = |D|/n (design (I), uniform density), r = OLS-detrended data (the estimator assumes a
  zero mean); chi = product plateau taper of the companion paper on D (support [1/8, 7/8] of each side, ramps 1/4), k = 2 pi (j1/Lx,
  j2/Ly), j in the half-lattice; regressors B_k = int b0 |chi-hat(omega - k)|^2 d omega with b0 the Matérn(nu, alpha_b) density at
  phi = 1 (computed as int A(u) K_b(u) cos(k.u) du, A the taper autocorrelation); log phi-hat = log mean_k |X_k|^2 / B_k.
  alpha_b = median over pilot days of the full-density alpha-hat (fixed before the QV is run).
  - **q_a** (the proved version): band 2 <= |j| <= max(3, floor(n^{a/2}/4)), a = 0.95 a_iid, a_iid = d/(2 beta + d/2)
    (the d = 1 convention of checks/irregular). For n <= 310 this is 2 <= |j| <= 3 on every design (the theory's band is empty
    at this n; the minimum 3 is the checks/irregular convention).
  - **q_full_ex** (secondary): the band of the station spacing, 2 <= |j| <= floor(0.8 Lx/(2h)), h = (|D|/n)^{1/2}
    (80% of the mean Nyquist index of the design: 7 at n = 310, 3 at n = 78), with the exact design regressors
    B_k = C_k^H K_b C_k (no nugget in K_b, as the estimator does not model noise).
  - No prewhitening (irregular design; Remark S-rem:quadopen).
  - The QV estimators ignore the noise; their exact Gaussian mean and variance under the fitted model (noise included, OLS
    projection included) are computed as quadratic forms, so their bias and SD are predicted, not only observed.

### A4. What is shown, and how
Notation: T_s = log phi-hat on the design of fraction 1/s (s = 4, 2, 1), V_s from the theory information at the full-density fit.
1. **Calibration (primary).** If T_1 is efficient and T_s regular, Cov(T_s, T_1) = Var(T_1) (the score of a sub-design is the
   conditional expectation of the full score), so Var(T_s - T_1) = V_s - V_1, whatever the day's parameter level. Report over days:
   SD(T_s - T_1) / mean (V_s - V_1)^{1/2}, the robust SD (1.4826 MAD), coverage P(|z| < 1.96) with z = (T_s - T_1)/(V_s - V_1)^{1/2},
   mean z (bias, e.g. from a misspecified nu), for s = 4 and 2. Same for s2e (log s2e, delta method).
2. **Rate.** (a) Model-based: the theory SE of log phi on each design and its log-log slope in n, against Theorem 4's
   n^{-d/(4 beta)} = n^{-1/(2+2 nu)} and against n^{-1/2}, with N_n (noise crossover: n f(N_n)/|D| = s2e/(2 pi)^2) against the design's
   sampling frequency pi (n/|D|)^{1/2}: Part II applies only if N_n is below it. (b) Empirical: fit c, r in
   Var(T_s - T_1) = c (n_s^{-r} - n_1^{-r}) to the two contrasts (n_s per day averaged), with a bootstrap over days.
3. **ML vs QV.** Var(q - T_1) = Var(q) - V_1 if ML is efficient. Report SD(q - T_1) on each design against its exact Gaussian
   prediction, the implied efficiency e = V_ML / (V_ML + Var(q - T_1)) with a bootstrap interval, and the mean of q - T_1 (bias).
4. **sigma^2 and alpha.** Across days at each density: SD of log alpha-hat and log sigma^2-hat, their correlation, fraction at a bound,
   and the nested contrasts of log alpha-hat between densities, in units of its own finite-sample SE (theory: alpha-hat tends to a
   field-level limit, so these contrasts shrink, while its spread across days does not).
5. **Diagnostics.** Kurtosis of the standardised innovations L^{-1}(y - m) at the fit; the halves test (log phi-hat on the west and
   east halves of D, contrast against its model SD); nu-hat by density (nu free sensitivity; a trend in nu-hat with density is the
   turbulence failure).
6. **Pipeline check (B0).** For each pilot day, simulate the Gaussian model at that day's fitted parameters on that day's stations
   and run the same code (5 simulations per day): the same calibration numbers under a correct model, at these n.

### A5. Decision rules (fixed before the fits)
- Calibration holds if the SD ratio is in [0.8, 1.2] and coverage in [0.92, 0.98] for both contrasts, and the simulation (B0) holds by
  the same criterion; if B0 fails, n is too small for first-order predictions and the data cannot be judged at this density.
- Rate: the empirical exponent r is judged against the model-based local slope (not against the asymptotic exponent) and
  against 1 (the noise-free rate of the variance).
- Nugget: if s2e-hat is at its lower bound on more than 20% of days at full density, Part II does not apply; report Part I.
- ML beats QV if the implied efficiency of the QV has a bootstrap interval excluding 1.
- If |mean z| > 1 for a contrast, nu is misspecified: report the nu-free sensitivity next to the primary result (fallback stated now).
- alpha-hat at a bound: kept (phi is still defined); reported.

## B. Pilot (30 days of 2024; nu = 1)

Logs: `out/pilot_nu.log` (nu free, full density), `out/pilot_nu1.0.log` (everything else), per-day tables
`out/pilot_real_nu1.0.csv`, `out/pilot_sim_nu1.0.csv`, timings `out/runtime_nu1.0.txt`. Code: `code/pilot_nu.py`, `code/pilot.py 1.0 5`,
`code/summarise.py 1.0`. Process notes (not design changes): the first run of `pilot.py` was killed because numpy was imported
before the single-thread BLAS setting (4 x 7 threads on 4 cores, 40 min without finishing); the rerun is the only result used.
The pilot_nu fits were deterministic and are unaffected.

### B1. Fixed values set by the rules of A3
- nu-hat (free, full density) median 1.09, IQR 0.83-1.56, at the upper bound 2.5 on 4 of 30 days -> **nu = 1.0** (beta = 2).
- alpha_b = 1/584 km (median full-density alpha-hat at nu = 1). |D| alpha^2 is about 1.8: the range is comparable with the domain.

### B2. Regime (real)
| design | n | theory SE log phi | finite-sample SE (alpha estimated) | (2/n)^{1/2} | N_n / pi (n/abs(D))^{1/2} | s2e |
|---|---|---|---|---|---|---|
| 1/4 | 77 | 0.415 | 0.576 | 0.161 | 0.60 | 0.46 |
| 1/2 | 155 | 0.324 | 0.424 | 0.114 | 0.51 | 0.47 |
| 1 | 309 | 0.260 | 0.324 | 0.080 | 0.43 | 0.50 |
- The noise is visible (N_n below the sampling frequency at every density; s2e-hat never at its bound): **Part II applies**.
  The local exponent of V_s is 0.62-0.65, between Theorem 4's asymptotic 2d/(4 beta) = 0.5 and the noise-free 1; the SE of log phi
  is 3 times (2/n)^{1/2}.

### B3. Calibration of nested contrasts (A4.1)
SD(T_s - T_1) / predicted SD; coverage of nominal 95%; bootstrap over days in brackets.
| | s = 4: ratio | cover | s = 2: ratio | cover |
|---|---|---|---|---|
| real, theory info (primary) | 2.30 [1.70, 2.63] | 0.60 | 2.42 [1.38, 3.09] | 0.63 |
| real, finite-sample info | 1.23 [0.96, 1.41] | 0.87 | 1.43 [0.81, 1.78] | 0.87 |
| simulation, theory info | 1.85 [1.53, 2.08] | 0.79 | 1.61 [1.15, 2.07] | 0.85 |
| simulation, finite-sample info | 0.90 [0.81, 0.96] | 0.96 | 0.87 [0.66, 1.07] | 0.98 |
- Mean z within +-0.2 everywhere (no sign of a misspecified nu in the contrasts).
- **B0 fails for the primary (alpha-fixed) prediction**: under a correct Gaussian model at these n, the alpha-fixed information
  under-predicts the contrast SD by 1.6-1.9, and the error of T_1 against the truth (SD 0.395) is 1.5 times the alpha-fixed SE (0.26),
  1.10 times the finite-sample SE (0.36). With |D| alpha^2 of about 2 the nuisance alpha has not decoupled from log phi
  (corr(log sigma^2-hat, log alpha-hat) = -0.95; alpha-hat at its bound on 21-27% of days). By the rule of A5 the data cannot be
  judged with the alpha-fixed prediction at this density.
- With the finite-sample information (declared secondary in A3; using it as the reference is a change made after seeing B0, stated
  here), the simulation is calibrated and the real data are over-dispersed by a factor of about 1.4-1.6 relative to the simulation
  (SD of z 1.34-1.35 against 0.83-0.88), coverage 0.87. Thirty days give wide intervals; the s = 2 ratio's interval contains 1.
- Contrasts of log s2e are not calibrated even in the simulation (SD ratio 5): the delta method for log s2e is not adequate at
  n <= 310 (heavy-tailed s2e-hat), or there is an error in that prediction that I have not found. Not usable as it stands.

### B4. Rate (A4.2)
Empirical exponent r of Var(T_s - T_1) = c(n_s^{-r} - n_1^{-r}): real 0.54 [0.01, 2.30], simulation 1.43 [0.31, 2.50]; model-based local
exponent 0.65. Two contrasts over a factor 4 in n and 30 days do not determine r; the full year (366 days) is needed, and even then
the n-range (77-310) is short.

### B5. ML against the quadrature (QV) estimator (A4.3)
- The proved band (q_a) is the 10 frequencies 2 <= |j| <= 3 at every density (the theory's band n^{a/d}/4 is below 1 at n = 310;
  a = 0.95 x 2/5).
- Simulation (truth known): SD of the error of log phi-hat at n = 309: ML 0.395, q_a 0.642, q_full_ex 0.542; mean error ML +0.05,
  q_a -0.61, q_full_ex -1.47 (the biases are predicted by the exact Gaussian means: -0.61 and -1.51). Efficiency of q_a relative to ML
  0.38 (SD ratio 1.6), and q_a is also biased by 1.5 ML standard deviations.
- Real data (contrasts with T_1): SD(q_a - T_1) 0.73, SD(q_full_ex - T_1) 0.64; mean q_a - T_1 = -0.96 (predicted -0.52),
  q_full_ex - T_1 = -1.57 (predicted -1.42). Implied efficiency with the finite-sample V_1: q_a 0.19, q_full_ex 0.24 (the alpha-fixed
  V_1 gives 0.12 and 0.15, intervals [0.09, 0.20], [0.10, 0.28]: all exclude 1).
- In the simulation the Hausman identity Var(q - T_1) = Var(q) - Var(T_1) does not hold at this n (0.51 against 0.26), so the implied
  efficiencies from real contrasts are lower bounds of uncertain size, not estimates. The qualitative result (ML better than QV in
  both SD and bias, on both the simulation and the real data) is clear; the number is not.

### B6. sigma^2 and alpha (A4.4)
Across days, SD of log alpha-hat 1.65, 1.41, 1.43 and of log sigma^2-hat 2.9, 2.4, 2.8 at n = 77, 155, 309 (no shrinkage), corr -0.94 to
-0.96, alpha-hat at its bound on 43%, 33%, 27% of days; the nested contrasts of log alpha-hat are 0.2 of its own SE (alpha-hat moves
little with density within a day). The simulation is the same (SD 1.4-1.5, corr -0.95, 21-28% at a bound). This is the behaviour the
theory predicts for a nuisance (estimate tends to a field-level value, not to the truth), and the standard-software intervals for
alpha (SE of log alpha 0.9-2.5) say nothing useful.

### B7. Diagnostics
- Standardised innovations: excess kurtosis median 1.37 (IQR 0.76-2.00), simulation -0.13. Heavy tails remain after QC. For a
  quadratic estimator a kurtosis kappa inflates the variance by about 1 + kappa/2 = 1.7, an SD factor of about 1.3: the size of the
  over-dispersion in B3. This is a heuristic, not a fitted sandwich.
- Halves test (W/E of x = 0, alpha-fixed SE): SD of z 1.80, 13% of days |z| > 3; uninterpretable until the halves are judged against
  the finite-sample SE and a simulation reference.
- nu-hat (free) by density: median 1.85, 1.23, 1.09 at n = 77, 155, 309 (at the bound 2.5 on 40%, 33%, 13% of days); contrast
  nu_2 - nu_1 median +0.06, mean +0.27. No simulation reference was run for nu free, so I cannot say whether this is small-n bias of
  nu-hat (likely: bounds) or scale-dependent roughness (the turbulence failure).

### B8. Timings (4 processes, 1 BLAS thread each)
One REML evaluation at n = 310, nu = 1: about 0.03 s; full-density fit (3 starts) about 2-5 s; nu-free fit 2-8 s. Per real day (nested fits,
two informations on 3 designs, halves, nu free at two densities, QV): 9 s CPU; per simulated day 6 s CPU. Pilot: 75 s wall (real) +
250 s wall (QV and 150 simulated days).

## C. Verdict, threats, decisions

**Verdict of the pilot.** The station data are much closer to the theory's setting than MODIS or turbulence: point measurements, a
noise level that is visible and stable (s2e about 0.5 C^2, never at a bound), Part II regime, mean contrasts unbiased, and ML clearly
better than the quadrature estimator. But at n <= 310 per day the first-order predictions with alpha fixed (the theorems'
information) are not yet accurate, even for exactly Gaussian data, because the range (about 600 km) is comparable with the domain
(|D| alpha^2 about 2). With the finite-sample information the simulation is calibrated and the real contrasts are over-dispersed by
about 1.4-1.6 (coverage 0.87), consistent with the remaining excess kurtosis (1.4). The rate cannot be judged from 30 days.

Threats and decisions for the author (none taken):
1. **alpha has not decoupled at this n.** Options: (a) accept the finite-sample information as the reference (Theorem 1(b)'s
   statement is asymptotic; at finite n the joint information is what a user would compute) and say so; (b) a larger domain
   (|D| alpha^2 larger, e.g. the whole central US, n about 800-1000, still exact likelihood), which also lengthens the n-range for
   the rate; (c) fix alpha at a value (the theory allows any) and report the bias, as in Section 6.2 of the paper.
2. **Non-Gaussian tails** (innovation kurtosis 1.4 after QC). Options: a stricter QC threshold (a tuning step after seeing results,
   to be declared), or a sandwich SD for the contrasts, or report the over-dispersion honestly.
3. **Few stations.** Morning observers only (about 310 per day). Adding midnight/evening observers would raise n to about 400 but
   mixes two 24-h windows (a one-day offset for most of them): I recommend against, except as a sensitivity.
4. **nu by density**: needs a nu-free simulation reference before it can be read (add to the full run: about 20 s CPU per simulated day).
5. **The QV comparison** is dominated by bias (wrong basis range and the nugget at the low frequencies the proved band allows). It is
   the estimator the corollary covers, but on 310 stations its band is 2 <= |j| <= 3, so the comparison says "ML beats a 10-frequency
   estimator", which is unsurprising. The Hausman-type efficiency from real contrasts is not reliable at this n (B5).
6. **log s2e contrasts** are miscalibrated even in simulation (B3): check the code and/or use s2e on its own scale before the full run.

### C1. Compute estimate (4 CPUs)
| block | CPU | wall |
|---|---|---|
| all 366 days of 2024, real (as in the pilot) | 366 x 9 s = 55 min | 15 min |
| simulation reference, 5 per day, with nu free added | 1,830 x 25 s = 13 h | 3.2 h |
| sensitivity: observation hour 07 only; alternative QC threshold | about 2 h | 30 min |
| option 1(b), larger domain (n about 900; cost per fit x 27) | about 30 h for 366 days + 2 sims/day | about 8 h |
| **total without 1(b)** | **about 16 h** | **about 4 h** |
More years (2014-2023, climatology left out by year) multiply the real block by 10 at small cost (about 2.5 h wall).

## D. Stage 2 design (plains domain, full year; written before any likelihood fit on the new domain)

Author-approved decisions of 2026-12-10 (larger domain, full year, wider range of densities). Code: `code/explore2.py` (exploration,
no likelihood), `code/run2.py` (pilot rule and main run), `code/summarise2.py` (tables, figure). Region switch: `TEMP_REGION=plains`
(`code/data.py`; stage 1 is the default and is unchanged, cache `data/raw/cache/`; stage 2 cache `data/raw/cache_plains/`).

### D0. The log s2e contrasts of stage 1 (B3): diagnosed, not a code bug
- The prediction is correct. On the s2e scale (no delta method), the simulated nested contrasts are calibrated with the information
  of the code: SD ratio 1.11 (s = 4) and 1.16 (s = 2) with the alpha-fixed information, 0.99 and 1.06 with the finite-sample
  information; coverage 0.90 and 0.93. On the log scale the robust SD ratio is 1.07 and 0.98.
- The ratio of 5 comes from 3 of the 300 thinned simulated fits (n = 72-156) whose s2e-hat is 1e-5 to 1e-6 C^2 (log errors -12.4,
  -9.5, -8.7; next largest -2.2). Profiling the REML likelihood over log g on a grid and refitting from 9 starts gives the same
  estimates: these are genuine boundary maxima of the likelihood (s2e = 0 with a shorter range absorbs the noise), not optimiser
  failures. Three values at -9 to -12 on the log scale dominate an SD computed over 150 replicates; the delta method is not wrong,
  the log transform is unsuitable when s2e-hat has an atom near 0 at small n.
- The boundary flag of stage 1 missed them: it flagged g = s2e/sigma^2 near 1e-6, but sigma^2 is large when alpha is small, so
  s2e-hat can be 1e-6 with g far from its bound.
- Fix (used from now on): s2e contrasts are reported on the s2e scale, with predicted variance [V_s - V_1]_{s2e}; fits with
  s2e-hat < 0.01 C^2 are counted and reported as "collapsed nugget". Real data of stage 1 on the s2e scale: ratio 1.69 / 1.56
  (alpha-fixed), 1.55 / 1.46 (finite-sample), coverage 0.77 / 0.83: over-dispersed relative to the simulation, like log phi.

### D1. Domain (`out/explore_plains.log`, `out/explore_plains.png`)
- **Rectangle D = [-470, 470] x [-870, 850] km** in the Lambert azimuthal equal-area projection centred at (94.5 W, 38.5 N):
  940 x 1720 km, |D| = 1.62 Mkm^2 (2.7 times stage 1). Corners (99.4 W, 30.6 N), (89.6 W, 30.6 N), (100.6 W, 46.0 N), (88.4 W, 46.0 N)
  (the edges are not meridians: the domain is widest in longitude in the north). Stations used span 100.1-88.6 W, 30.7-46.0 N:
  eastern Dakotas and Nebraska, Kansas, Oklahoma, central and east Texas, Minnesota, Iowa, Missouri, Arkansas, Louisiana, Wisconsin
  and Illinois west of the lakes, western Mississippi.
- Why this box (each edge is set by a constraint, not by the data):
  * west: the Mountain/Central time-zone line (about 101 W in the Dakotas, Nebraska and Kansas) and the rise towards the Rockies
    (station elevations > 800 m west of 100 W);
  * east: Lake Michigan and Green Bay (shore at about 87.9 W, 41.6-45.5 N; the east edge is 50-65 km west of it, stage 1 used
    >= 40 km) and the Eastern time zone (Indiana, 87.5 W);
  * north: Lake Superior (south shore about 46.6 N; north edge 46.0-46.15 N);
  * south: the Gulf coast (about 29.5-29.8 N in Texas and Louisiana; south edge 30.6-30.7 N, about 100 km inland).
- **The requested size and station count cannot both be met.** A 2000 x 1500 km box does not fit between these constraints:
  Central time at 45 N spans about 101-87.5 W (about 1050 km), and in the south the Gulf coast limits the N-S extent; the widest
  rectangle that satisfies all four constraints is about 940 x 1720 km. More importantly, morning observers are sparse:
  in the whole broad box 106-82 W, 27-50 N there are about 1500 morning TMAX stations with a climatology per day, and in D 693
  (all TMAX observers, any observation hour: about 1200). **Morning observers in D after QC: 587 per day (550-611)**, 1.9 times
  stage 1, not 1500-2500. Reaching 1500 would need either mixing observation windows (rejected in A1) or crossing time zones
  and lakes. I proceed with D (the largest admissible box) and flag the shortfall; the n-range per day is 37-587 (16-fold).
- Terrain: station elevation median 294 m, 5-95% 76-613 m, max 888 m; by longitude band, median 547 m (100-98 W) down to 216 m
  (92-88 W): a gentle westward rise (the plains), larger than in stage 1 (110-520 m). The station climatology absorbs the mean
  elevation effect; an elevation-dependent anomaly variance is a threat (D7).
- QC (rules of A1, unchanged): 60 of 691 stations dropped (18 out of phase), 1.2% of observations dropped at the day level.
- Gaussianity (OLS-detrended residuals): excess kurtosis median 0.21 (10-90%: -0.59 to 1.52; > 2 on 6% of days), skewness median
  -0.11: slightly lighter-tailed than stage 1 (median 0.33).
- Empirical semivariogram (normalised by the day's residual variance, pooled): 0.15 at 0-25 km (nugget about 15% of the
  residual variance), 0.29 at 75-100 km, 0.68 at 200-300 km, 1.07 at 400-600 km, plateau 1.19 at 600-1000 km; local log-log
  slopes 0.17-0.85 below 300 km. Directional semivariograms differ by up to 15-20% at 200-600 km (N-S higher than E-W, as in stage 1);
  isotropic model kept, anisotropy is a threat. Seasons agree within about 10% beyond 100 km; summer has a larger nugget fraction.
- Stationarity: the residual SD of the southern half over the northern half has median 1.10 (IQR 0.88-1.36; September 1.5). The
  southern-half semivariogram keeps rising to 1000+ km (Gulf-inland contrast), the northern half plateaus.
- |D| alpha^2 (likelihood-free): a weighted least-squares Matern(1) + nugget fit to the pooled normalised semivariogram gives range
  182 km (|D| alpha^2 = 49); the same fit to stage 1's semivariogram gives 117 km (|D| alpha^2 = 45). The normalised semivariogram
  is relative to the in-domain variance, so this does not show a gain: by this measure the fitted range grows with the domain.
  With stage 1's REML range (584 km) the new domain gives |D| alpha^2 = 4.7 (2.7 times stage 1). Whether the REML range on D
  is comparable with stage 1's or grows with the domain is decided by the pilot fit (D3), and reported as is: **the check of
  decision 2 (|D| alpha^2 several times larger) is: |D| alpha_b^2 >= 3 x 1.78 = 5.3 with alpha_b the median REML alpha-hat on
  the pilot days.** If it fails, the alpha-decoupling problem of stage 1 is not cured by the domain, and the finite-sample
  information stays the reference.

### D2. Designs and replicates
- Days: all 366 days of 2024 (no subsampling; D6). Each day is a separate experiment with its own parameters.
- Nested random thinning: a random permutation of the day's stations (seed = date) gives nested designs of fractions
  1/16, 1/8, 1/4, 1/2, 1 (n about 37, 73, 147, 294, 587). Within-day contrasts T_s - T_1, s = 16, 8, 4, 2.
- Simulation reference: for every day, 4 Gaussian simulations at that day's full-density fit on that day's stations
  (1,464 replicates), run through the same code (fits, informations, halves, QV). The nu-free fits are run on the real data at
  every density and on simulation 0 of each day (366 replicates; cost, D6).

### D3. Model, fixed values, estimators
- Model and REML as in A3 (Matern, d = 2, nugget, linear mean by REML; L-BFGS-B, same bounds; 3 starts at full density, then each
  thinner design starts from the full-density and the next-denser estimates and one fixed start).
- **nu**: the rule of A3 applied anew on the plains domain: median over the 30 pilot dates of A2 of nu-hat (nu free, full density),
  rounded to the nearest of {0.5, 1.0, 1.5}; fixed before the main run (`out/plains_pilot.log`, `out/plains_fixed.json`).
- alpha_b (QV basis): median over the pilot dates of the full-density alpha-hat at the fixed nu (as A3).
- QV estimators as in A3, with one change forced by the shape of D (aspect 1.83): the band is defined by the physical frequency,
  rho(k) = |k| Lbar / (2 pi), Lbar = |D|^{1/2} = 1272 km (lattice (2 pi/Lx) Z x (2 pi/Ly) Z, one point per unit area in rho), instead
  of the index norm |j| (which on a non-square D is an ellipse in frequency). The product taper on D is unchanged.
  * q_a (proved band): 2 <= rho <= max(3, n^{a/2}/4), a = 0.95 a_iid, a_iid = 2/(2 beta + 1), beta = nu + 1. For nu = 1:
    n^{0.19}/4 = 0.84 at n = 587, so **the proved band is still the minimum 2 <= rho <= 3 (9 frequencies) at every density**: with
    morning observers only, n does not reach the size at which the band grows (it would need n of about 1.5e6 for rho_max = 6).
    This is a property of the theorem's band at this n, not something the design can change.
  * q_full_ex (secondary): 2 <= rho <= max(3, floor(0.4 n^{1/2})) (80% of the mean Nyquist frequency), exact design
    regressors; 9, 9, 18, 51, 123 frequencies at n = 37, 73, 147, 294, 587. This is the "real band".
  * Exact Gaussian mean and SD of each QV under the fitted model (noise and OLS projection included), as in A3.

### D4. Standard errors (all at the day's full-density fit, on each design)
1. **Asymptotic (theory)**: Theorem 4(a)(i), first order: I_asym = 1/2 int min{|D|/(2 pi)^2, n f(w)/s2e} dw (score symbol of
   log phi = 1); SE_asym = I_asym^{-1/2}. Closed-form rate n^{-1/(2+2 nu)} for large n.
2. **Alpha-fixed exact** information for (log phi, s2e) (Theorem 1(b) / 4(b); "theory" in stage 1).
3. **Finite-sample exact** information for (log phi, log alpha, s2e) (range estimated).
4. **Sandwich (robust)**: with the standardised innovations w = L^{-1}(y - X b) taken i.i.d. with the excess kurtosis kappa of that
   day's full-density innovations, Cov(REML scores) = G + (kappa/4) H, G the Gaussian score covariance and H = sum_i diag(L'Q_j L)
   diag(L'Q_k L) (Q_j = P dSigma_j P), computed jointly for all five designs; V_sand = I^{-1}(G + kappa H/4) I^{-1} with the
   finite-sample I, and the contrast variance from the joint matrix (no efficiency identity used). Verified by Monte Carlo with
   t_6 innovations (ratios 0.98-1.02, `score_blocks` in `code/common.py`). It absorbs kurtosis, not misspecification of the
   covariance.
- Contrast predictions: (i) V_s - V_1 from 2 and 3 (efficiency identity), (ii) the exact linearised Gaussian contrast variance
  from G (no identity), (iii) the sandwich contrast variance.

### D5. Comparisons and their pre-specified references
| quantity | primary reference | also reported |
|---|---|---|
| calibration of T_s - T_1 (log phi), s = 16, 8, 4, 2 | finite-sample V_s - V_1, judged against the simulation's own ratio | alpha-fixed; linearised; sandwich |
| calibration of s2e_s - s2e_1 (s2e scale) | finite-sample [V_s - V_1]_{s2e}, against the simulation | alpha-fixed; collapsed-nugget count |
| SE of log phi vs n (rate) | simulation: SD of T_s - truth (empirical truth-based SE) | asymptotic, alpha-fixed, finite-sample SEs and their log-log slopes |
| empirical rate r (contrasts) | simulation r with the same code | model-based local slopes; Theorem 4: 2/(2+2 nu) for the variance |
| ML vs QV | simulation (truth known): SD and bias of errors | real: SD(q - T_1), mean(q - T_1) against the simulation's and the exact Gaussian prediction; implied efficiency (caveat) |
| nu by density | nu-free fits on simulation 0 (truth nu = fixed nu) | |
| halves (W/E, S/N) | simulation's SD of z (finite-sample SE) | alpha-fixed z |
| heavy tails | sandwich ratio on the real data | kurtosis of innovations (real vs simulation) |

### D6. Decision rules and compute (fixed now)
- Calibration (simulation): SD ratio in [0.8, 1.2] and coverage in [0.92, 0.98] with the finite-sample reference, for every s.
  Real data "show the theory" for a contrast if, in addition, the real SD ratio over the simulation's SD ratio is in [0.8, 1.25]
  with a bootstrap (over days) interval that contains 1; if not, and the sandwich ratio is in [0.8, 1.2], the excess is
  attributed to heavy tails; otherwise to misspecification.
- Rate: the real exponent r is judged against the simulation's r (same estimator, same n), with bootstrap intervals over days;
  agreement = overlapping intervals and |r_real - r_sim| < 0.2.
- ML vs QV: ML better if the simulated SD of the QV error exceeds the ML's with a bootstrap interval of the ratio excluding 1.
  Implied efficiency on real data: e = V_1 / (V_1 + Var(q - T_1)), reported only next to the same quantity in the simulation
  (where the Hausman identity Var(q - T_1) = Var(q) - Var(T_1) is checked against the truth).
- nu by density: a trend in the real nu-hat medians across densities is read as scale-dependent roughness only if it exceeds the
  simulation's trend (bootstrap over days) — otherwise small-n bias of nu-hat.
- Nugget: Part II applies if s2e-hat collapses (< 0.01 C^2) on less than 20% of days at full density.
- |D| alpha^2: D1.
- Compute (timing on a simulated field at stage-1 parameters on a real layout, `run2.py bench`): per day, nested fits 8.5 s, all
  informations and score blocks 0.3 s, halves 3.6 s, QV 0.3 s, nu free at five densities 36 s. Real: about 50 s per day; simulations
  4 x 13 s + 36 s. Total about 366 x 140 s = 14 h CPU, about 3.6 h wall on 4 processes: **the full year with exact likelihood, no
  subsample of days**. Checkpoint: one pickle per (day, replicate) in `data/raw/run_plains/` (not committed), written atomically;
  rerunning `run2.py main` skips finished tasks.

### D7. Threats known before fitting
- n is 587, not 1500-2500 (D1): the 16-fold range is 37-587, and the thinnest design (37 stations on 1.6 Mkm^2) is far from
  asymptotic; the proved QV band does not grow.
- Non-stationarity over 1720 km N-S (variance ratio S/N 1.10, Gulf-inland contrast); anisotropy of 15-20% at 200-600 km.
- One Matern parameter set per day over a domain that spans different airmasses on frontal days.

## E. Stage 2 results (plains, 366 days, nu = 1)

Run: CRC job 1929737 (`crc/run_plains.sh`, code as committed in f009ad3, 24 cores, 4594 s wall), the full year with exact likelihood,
no subsample of days; 366 real days and 1,464 simulated replicates. Outputs: `out/plains_summary.log` (all tables below),
`out/plains_real.csv.gz`, `out/plains_sim.csv.gz` (one row per day / replicate), `out/plains_figure.pdf`; job log
`crc/run_plains.1929737.log`. A partial local run of the same code (366 real days) reproduces the CRC per-day estimates to
optimiser tolerance (max |diff| 0.006 in log phi-hat, 0.08 in the nu-free nu-hat); it was stopped once the CRC run was available.

### E1. Fixed values (rule of D3; `out/plains_pilot.log`)
- nu-hat (free, full density, 30 pilot days): median 0.92 (IQR 0.70-1.22), none at a bound -> **nu = 1.0** (as stage 1).
- alpha_b = 1/336 km. **|D| alpha_b^2 = 14.3, 8 times stage 1 (1.78)**: the check of D1 (>= 5.3) passes. Over all days at full density,
  |D| alpha-hat^2 has median 16.2 (IQR 6.5-33.1); alpha-hat at its bound on 7% of days (stage 1: 27%).

### E2. Regime and standard errors of log phi-hat (medians over days; truth-based SD from the simulation)
| n | SE asymptotic (Thm 4) | SE alpha fixed | SE finite-sample | SE sandwich | simulation SD(T_s - truth) [95%] | sim bias | (2/n)^{1/2} | N_n / Nyquist |
|---|---|---|---|---|---|---|---|---|
| 37 | 0.192 | 0.432 | 0.793 | 0.829 | 0.948 [0.857, 1.064] | +0.10 | 0.234 | 0.99 |
| 73 | 0.161 | 0.324 | 0.512 | 0.539 | 0.613 [0.582, 0.643] | +0.08 | 0.165 | 0.84 |
| 147 | 0.134 | 0.251 | 0.358 | 0.382 | 0.420 [0.399, 0.443] | +0.03 | 0.117 | 0.70 |
| 293 | 0.113 | 0.200 | 0.265 | 0.285 | 0.296 [0.283, 0.309] | +0.02 | 0.083 | 0.59 |
| 586 | 0.094 | 0.164 | 0.204 | 0.224 | 0.223 [0.212, 0.234] | +0.01 | 0.058 | 0.56 |
- The finite-sample (range-estimated) SE is the one that matches the Gaussian truth: simulated SD / finite-sample SE (simulation's own)
  = 1.15, 1.15, 1.13, 1.08, 1.07 from n = 37 to 586, approaching 1. The alpha-fixed SE is 1.36 times too small at n = 586 (2.2 at
  n = 37); the asymptotic SE of Theorem 4(a) is 2.4 times too small at n = 586 (4.9 at n = 37). The noise is visible (N_n below the
  sampling frequency at every density but the thinnest) and the nugget never collapses at full density (s2e-hat < 0.01 C^2 on 0% of
  days; 17% of real and 16% of simulated fits at n = 37): **Part II applies**. Median s2e 0.39-0.56 C^2.

### E3. Calibration of nested contrasts (primary: finite-sample V_s - V_1, judged against the simulation)
SD(T_s - T_1) / predicted SD [95% bootstrap over days]; coverage of nominal 95%.
| n_s | simulation | cover | real | cover | real / simulation | real, sandwich | alpha-fixed: sim / real |
|---|---|---|---|---|---|---|---|
| 37 | 1.03 [0.93, 1.17] | 0.956 | 1.23 [0.93, 1.64] | 0.948 | 1.19 [0.87, 1.67] | 1.17 | 2.22 / 2.50 |
| 73 | 1.05 [1.00, 1.10] | 0.936 | 1.77 [1.18, 2.50] | 0.877 | 1.68 [1.11, 2.40] | 1.69 | 1.97 / 3.14 |
| 146 | 1.05 [0.99, 1.11] | 0.945 | 1.39 [1.28, 1.51] | 0.858 | 1.33 [1.20, 1.46] | 1.33 | 1.78 / 2.26 |
| 293 | 1.03 [0.98, 1.08] | 0.941 | 1.35 [1.23, 1.45] | 0.874 | 1.30 [1.19, 1.43] | 1.29 | 1.63 / 2.04 |
- **Simulation: calibrated** by the rule of D6 at every density with the finite-sample reference (ratios 1.03-1.05, coverage
  0.936-0.956; mean z +0.04 to +0.15). The linearised Gaussian contrast variance (no efficiency identity) gives the same numbers to two
  decimals, so the identity Var(T_s - T_1) = V_s - V_1 holds at these n. With the alpha-fixed information the simulation fails
  (1.6-2.2; it improves with n, from 2.22 to 1.63), as in stage 1: the range has still not decoupled from log phi at n <= 586.
- **Real data: over-dispersed** relative to the simulation by 1.3-1.7 for n_s >= 73 (intervals exclude 1; at n_s = 37 the interval
  contains 1), coverage 0.86-0.88. Mean z -0.16 to -0.26 (no sign of a misspecified nu). The robust ratios are smaller (0.96-1.23),
  so part of the excess is in the tails of the contrast distribution.
- **The sandwich does not absorb it**: with the day's innovation kurtosis (median 1.53; simulation -0.02) the sandwich lowers the
  ratios by only 4-5% (1.17-1.69). By the rule of D6 the excess is attributed to **misspecification**, not to heavy tails of an
  i.i.d.-innovation kind. The halves test points to the same cause: z of log phi-hat(W) - log phi-hat(E) has SD 1.85 (simulation 0.99),
  S - N has SD 2.45 (simulation 0.98), with |z| > 3 on 12% and 20% of days: **phi differs between parts of D on a given day**
  (non-stationarity over 940 x 1720 km). By season the s = 4 ratio is 1.35 (DJF), 1.19 (MAM), 1.55 (JJA), 1.38 (SON).
- s2e contrasts (s2e scale, fix of D0): simulation 0.87-1.04, coverage 0.94-0.98 (calibrated; the stage-1 ratio of 5 is gone); real
  0.97-1.50 (coverage 0.84-0.95), over-dispersed by 1.2-1.5 at n_s >= 73, like log phi.

### E4. Rate
- Empirical exponent r of Var(T_s - T_1) = c(n_s^{-r} - n_1^{-r}) over n = 37-586: **real 1.18 [0.75, 1.54], simulation 1.25
  [1.10, 1.40]**: agreement by the rule of D6 (difference 0.07, overlapping intervals). Truth-based in the simulation: Var(T_s - truth)
  decays with exponent 1.05 [0.98, 1.11].
- Model-based slopes over the same range: finite-sample 0.97 (local 1.26 -> 0.75 from the thinnest to the densest pair), alpha-fixed
  0.70 (0.83 -> 0.58), asymptotic 0.51 (Theorem 4: d/(2 beta) = 0.5). So **the data and the simulation agree on the rate, and both
  show the pre-asymptotic exponent of about 1 that the exact finite-sample information predicts, not Theorem 4's 0.5**: the local
  exponent of the finite-sample variance is falling (0.75 at 293-586) towards the asymptotic value, but n = 586 is not asymptotic. The
  asymptotic statement is not contradicted, but not shown either.

### E5. ML against the quadrature (QV) estimator
Simulation (truth known): SD and bias of the error of log phi-hat; SD ratio QV / ML [95% bootstrap].
| n | ML SD (bias) | q_a: #K, SD (bias) | q_a / ML | q_full_ex: #K, SD (bias) | q_full_ex / ML |
|---|---|---|---|---|---|
| 37 | 0.948 (+0.10) | 9, 0.968 (+0.85) | 1.02 [0.89, 1.14] | 9, 0.908 (-1.01) | 0.96 [0.85, 1.07] |
| 73 | 0.613 (+0.08) | 9, 0.892 (+0.50) | 1.46 [1.37, 1.55] | 9, 0.850 (-0.91) | 1.39 [1.31, 1.46] |
| 147 | 0.420 (+0.03) | 9, 0.809 (+0.29) | 1.93 [1.80, 2.04] | 18, 0.722 (-0.77) | 1.72 [1.62, 1.82] |
| 293 | 0.296 (+0.02) | 9, 0.768 (+0.13) | 2.59 [2.46, 2.76] | 51, 0.589 (-0.68) | 1.99 [1.86, 2.13] |
| 586 | 0.223 (+0.01) | 9, 0.726 (+0.04) | 3.26 [3.06, 3.49] | 123, 0.512 (-0.58) | 2.30 [2.14, 2.47] |
- **ML beats both QV estimators** from n = 73 on (intervals exclude 1), and **the gap grows with n**: the SD ratio of q_a grows like
  n^{0.39} between 73 and 586 (Corollary S-cor:quad: information loss of order n^{1-a}, an SD ratio n^{(1-a)/2} = n^{0.31} for
  a = 0.38; the band of q_a is fixed at 9 frequencies here, so its SD barely falls: 0.97 -> 0.73). q_full_ex, with a band that grows to
  123 frequencies, falls faster (0.91 -> 0.51) but carries a bias of -0.6 to -1.0 (low-frequency leakage and the ignored nugget;
  Proposition S-prop:quad(d)), predicted by the exact Gaussian mean within 0.04-0.21. In MSE the comparison is more lopsided still.
- Real data, contrasts with T_1: SD(q - T_1) is 1.03-1.15 times the simulation's; mean(q_a - T_1) -0.08 to +0.78 and
  mean(q_full_ex - T_1) -0.61 to -1.09, within 0.03-0.13 of the simulation's at every density and for both estimators:
  the real data reproduce the simulated ML-QV comparison. Implied efficiency at n = 586: real q_a 0.063 [0.056, 0.072], q_full_ex
  0.120 [0.106, 0.135]; the same computation in the simulation gives 0.082 and 0.147, against true efficiencies 0.094 and 0.189.
- Caveat (variance identity at finite n): in the simulation Var(q - T_1) = 0.538 against Var(q) - Var(T_1) = 0.478 for q_a and 0.278
  against 0.213 for q_full_ex at n = 586, so the implied efficiency understates the true one by 13-22%; with the real over-dispersion
  of ML (E3) the real implied efficiencies are lower bounds. The qualitative conclusion (ML better by a factor that grows with n) does not
  depend on it.

### E6. sigma^2 and alpha
- Across days, SD of log alpha-hat 1.32, 1.22, 1.08, 1.00, 0.93 (n = 37 to 586; simulation 1.33 to 0.95) and of log sigma^2-hat 2.15 to
  1.60; corr(log sigma^2-hat, log alpha-hat) -0.90 to -0.95 (simulation -0.92 to -0.94); alpha-hat at its bound 21% -> 7% (simulation
  15% -> 6%). The ridge along fixed phi is the theory's picture of a nuisance, and real and simulated data behave alike.
- One difference: the real median range shrinks with density (409, 399, 365, 340, 316 km) while the simulated one does not (280-295 km,
  truth = the real full-density fit). Within a day, the real data prefer a longer range on sparse designs: a mild sign of
  scale-dependent correlation (more large-scale structure than one Matern), consistent with the halves result (E3).

### E7. Smoothness by density (nu free; reference: simulation 0, truth nu = 1)
| n | real median nu-hat (IQR), at bound | simulation median (IQR), at bound |
|---|---|---|
| 37 | 2.02 (0.87-2.50), 48% | 2.50 (1.03-2.50), 56% |
| 73 | 1.06 (0.71-2.50), 27% | 1.32 (0.84-2.50), 36% |
| 147 | 0.96 (0.66-1.53), 17% | 1.12 (0.80-2.20), 23% |
| 293 | 0.92 (0.68-1.17), 6% | 1.09 (0.86-1.53), 12% |
| 586 | 0.89 (0.71-1.07), 1% | 1.06 (0.87-1.27), 3% |
- Median within-day change nu_16 - nu_1: real +0.83 [+0.61, +1.06], simulation +0.91 [+0.68, +1.13]; nu_4 - nu_1: +0.07 [+0.03, +0.13]
  in both. **The trend of nu-hat with density is the small-n bias of nu-hat (upward, towards the bound 2.5) seen equally under the
  Gaussian truth: no sign of scale-dependent roughness** (the turbulence failure). The real nu-hat is lower than the simulated one by
  about 0.17 at every density, i.e. the field is a little rougher than nu = 1 (a nu of about 0.85 would centre it); the fixed-nu
  contrasts show no bias from this (mean z -0.16 to -0.26).

### E8. Verdict
- **Calibration**: the theory's prediction for nested contrasts is exact for Gaussian data on these layouts when the range is
  estimated (finite-sample information), and fails with the range fixed (alpha has not decoupled at n <= 586 even with |D| alpha^2 of
  about 15). On the real data the contrasts are over-dispersed by 1.3-1.7; the kurtosis sandwich removes only 4-5% of it; the halves
  test shows that phi varies across D within a day. The real data therefore do **not** pass the calibration criterion; the cause
  identified is non-stationarity of the field over the larger domain (plus heavy tails, a minor part).
- **Rate**: real and simulated contrasts give the same exponent (1.18 vs 1.25), in line with the finite-sample information (about 1),
  not with the asymptotic 0.5, which needs larger n.
- **ML vs QV**: clear and reproduced by the data: ML's SD advantage grows from 1.0 to 3.3 (proved band) and 2.3 (station band) over the
  16-fold range of n, with the n^{(1-a)/2}-type growth of Corollary S-cor:quad, and the QV biases are those predicted.
- **sigma^2, alpha**: nuisance behaviour as the theory says (a ridge, spread not shrinking to zero), same as the simulation.
- **nu by density**: no scale dependence beyond the simulated small-n bias.

### E9. Remaining threats
1. Non-stationarity across the 1720 km N-S extent (halves z SD 1.85-2.45): the main cause of the real over-dispersion. Options: a
   smaller, more homogeneous box (back towards stage 1's alpha problem), a covariate in the variance (latitude), or day-wise exclusion
   of frontal days (a post hoc choice that would need declaring).
2. n = 586, not 1500-2500: morning observers are too sparse in a single-zone, lake- and mountain-free box; the asymptotic rate and
   the alpha decoupling are not reached; the proved QV band does not grow (9 frequencies at every n).
3. Heavy tails remain (innovation kurtosis 1.5) though they explain little of the over-dispersion.
4. The real nu is slightly below the fixed nu = 1 (about 0.85-0.9); a sensitivity at nu = 0.5 or nu free would close this.
5. Single year (2024); thinning randomised per day but one permutation per day.
