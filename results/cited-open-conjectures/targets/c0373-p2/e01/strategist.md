[
  {
    "idea": "Look for a delayed failure in the first unproved rows, n=51 through 60. Proposition 6.4 of the second paper rules out every n≤50, at every iteration.",
    "why": "For a positive iterate a, let q_k=a_{k-1}a_{k+1}/a_k². After applying L, this ratio becomes q_k²(1−q_{k-1})(1−q_{k+1})/(1−q_k)². A local peak in q can therefore grow past 1 even after several positive iterates.",
    "compute": "Enumerate partitions λ of each n and sum (f^λ)² by first part λ₁, using the hook-length formula for f^λ. Check that the row sums to n!, then apply L with integer arithmetic and zero boundary values through depth 12. Stop early if a nonnegative iterate satisfies 2a_k²≥(3+√5)a_{k-1}a_{k+1} everywhere, using exact comparisons.",
    "progress_signal": "A negative entry gives a certificate: report n, k, depth, and the three preceding integers yielding b²−ac<0. Reaching the stopping inequality instead proves that entire row infinitely log-concave; merely reaching depth 12 does not."
  },
  {
    "idea": "Test for a low-order failure in the widening Tracy–Widom window: 100≤n≤256 and −4n^(1/6)≤k−2√n≤3n^(1/6).",
    "why": "For a smooth profile f sampled at spacing h, the leading term of L is h²D(f), where D(f)=(f′)²−ff″. Log-concavity controls D(f), not D(D(f)). This suggests testing the second and later iterates across the peak and both shoulders, without treating a limiting density as a certificate.",
    "compute": "Batch all these n using Gessel's series T_j(z)=Σ_m u_j(m)z^m/(m!)². Start with T₀=1 and u₁(m)=1; use the Toeplitz determinant identity T_{j+1}T_{j−1}=T_j(zT_j′)′−z(T_j′)² through j+1=45, starting at degree 301 and dropping one degree per step. Recover P_{n,k}=u_k(n)−u_{k−1}(n) exactly. Test depths 2 through 5, retaining five extra coefficients on each side before iterating.",
    "progress_signal": "For any negative entry at depth t, return the exact 2t+1 initial counts and their shrinking L triangle. Positive triangles exclude only the tested windows and depths, not the rest of those rows."
  },
  {
    "idea": "Search the near-identity tail as an infinite family: k=n−d, 3≤d≤20, depths 1 through 3, for every integer n≥51.",
    "why": "At fixed defect d, P_{n,n−d} has leading term n^(2d)/d!, so its adjacent log-concavity ratio tends to only (d+1)/d. Finite-n corrections matter, and here they can be tested exactly rather than estimated.",
    "compute": "For 0≤j≤23 construct A_j(n)=Σ_{μ⊢j}(f^{(n−j,μ)})². For n≥2j these are all shapes with first row n−j, and the hook formula makes A_j a polynomial of degree at most 2j. Interpolate it from 2j+1 exact hook-sum values in that range. Apply L symbolically in j to obtain H(n)=(L^t P_n)_{n−d}. First test whether H(51+y) has nonnegative coefficients; if not, isolate the real roots exactly and check whether any negative interval contains an integer n≥51.",
    "progress_signal": "An integer in a negative interval gives explicit n, k=n−d, t and an exactly evaluable negative H(n). If all sign tests are nonnegative, they exclude every n≥51 for these defects and depths, not just a finite sample."
  }
]
