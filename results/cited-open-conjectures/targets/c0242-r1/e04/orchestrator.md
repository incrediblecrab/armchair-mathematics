{
  "action": "deepen",
  "reason": "Search by the gaps between five weights rather than by n. The two outer Vandermonde ratios leave at most one possible row and translation per gap pattern. This tests all n for each pattern and applies to five jumps as well as five selected weights.",
  "hypothesis": {
    "idea": "Test whether five selected weights or five jumps of span at most 256 give a counterexample at n > 8192, without restricting n to a prescribed family.",
    "why": "Write the locations as a+s_i, with 0=s_0<⋯<s_4=L, and D_i=∏_{j≠i}|s_i−s_j|. In binomial row N, cancellation requires C(N,a+s_i)D_i to be constant. Put z=N−2a, g=s_1, h=L−s_3, and R(a,z,g)=∏_{j=1}^g(1+(z−g)/(a+j)). The left endpoint requires R(a,z,g)=D_0/D_1>1, hence z>g. Reflection gives R(b,2L−z,h)=D_4/D_3>1 with b=a+z−L. As z increases, the left endpoint permits progressively larger a, while the reflected endpoint permits progressively smaller b.",
    "compute": "Enumerate gap patterns up to reflection: all gaps odd for selected weights, all even for jumps. For g<z<2L−h let A(z) be the largest integer a≥0 with R(a,z,g)≥D_0/D_1, or −1 if none. Define B(u) analogously using h and D_4/D_3. Use integer cross-products and binary search: A(z)+z−L−B(2L−z) is strictly increasing, and any solution must be its unique zero. At that zero check a=A(z)≥0, b≥0 and all five binomial products exactly; rounding alone is not a match. Recover n=N for selected weights or n=N+1 for jumps. For any hit, output the explicit profile and its four exact window sums. Report the largest fully exhausted span separately for each family."
  }
}
