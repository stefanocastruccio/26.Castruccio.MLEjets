# Unknown smoothness, REML and misspecification under scattered designs (d = 1)

- `info_smoothness.py`: exact Fisher information with unknown smoothness in centered coordinates for grid, jittered grid and i.i.d.
  uniform designs, without and with noise; also the REML/ML ratio for the smoothness with an unknown constant mean. Output `out/info_smoothness.txt`.
- `misspec.py`: simulation of the exponential (OU) maximum likelihood estimate of the microergodic parameter when the truth has the same
  jet but is not exponential (prediction: standard normal after normalization), and when the truth has an extra term of relative order 1/4
  (prediction: bias growing like n^(1/4)). O(n) likelihood via the Markov property. Output `out/misspec.txt`.

Both run in a few minutes: `python3 info_smoothness.py; python3 misspec.py`.
