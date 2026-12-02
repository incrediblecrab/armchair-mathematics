REPORT:

Both mismatch queries are **infeasible** for \(B_2\otimes G_2\). All 360 generic chambers have red counts \(r=(4,4,4,4)\) over the prescribed ten sweeps. Thus the total is always \(16=h_\Gamma n\), and the stronger prediction of the two-prime unweighting step holds in this example.

I enumerated strict red/blue branch words directly from (2.2), using columns of \(\Gamma,\Delta\) and mutation order \((0,3,1,2)\) in zero-based tensor coordinates. For each of the 16 first-sweep words, the matrix of signed gap forms had absolute determinant 1, so its cone was an invertible image of the positive orthant. Splitting those cones at each subsequent gap hyperplane using exact integer rays gave **16, 68, 192, 360** feasible words after sweeps 1–4, and **360** at every later sweep through 10. For every final word, the sum of its primitive rays gave an integer labeling whose replay verified all 40 signs with absolute gaps at least 1.

For an explicit check, \(\lambda=(-3,-4,-3,0)\) gives these signed \(\Gamma-\Delta\) gaps in mutation order:
\[
(1,1,-8,8),\quad(-1,-1,5,-9),\quad(1,-16,-5,-5),\quad
(-6,1,-12,5),\quad(-1,-1,9,-6).
\]
The state first returns after sweep 5, so these rows repeat exactly. Each column has two positive entries per five sweeps, hence four per ten. The shorter return is not a mismatch under the prescribed counting convention.
