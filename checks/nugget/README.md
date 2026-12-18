# Measurement error on grids

`nugget_info.py` compares, in d = 1 on grids of [0,1], the exact Fisher information of data with a nugget (noise variance 0.1) with the
Whittle information of the noisy folded density g_h = f_h + s2 h/(2π) (Theorem S-nugget of the supplement). Output: `out/nugget_d1.txt`.
The information about the leading coefficient grows like n^(1/2) = n^(d/(2β)); about the boundary coefficient by about 0.057 per doubling of n
(prediction 0.055); about the noise variance like n/(2 s2^2). Exact minus Whittle is nearly constant in n.

`nugget_designs.py`: grid, jittered grid and i.i.d. uniform points against the uniform-density Whittle formula. Output: `out/nugget_designs.txt`.

`nugget_density.py`: a quantile design with density rho(x) = 0.25 + 1.5x on [0,1]. The exact information moves away from the grid value by the amount
predicted by the local-density Whittle formula J^rho (for tau at n = 2000: exact 43.56 against 44.73 on the grid; J^rho 43.13 against 44.31 for the
uniform formula; the offset exact minus formula, about 0.45, is the same as for uniform designs). Output: `out/nugget_density.txt`.

`nugget_nonoise.py`: the boundary entry without noise at mu1 = 0 on the grid (exact I_11, folded Whittle J_11, difference 0.278-0.281 at
n = 250, 1000, 4000), for comparison with the noisy case. Output: `out/nugget_nonoise.txt`.
