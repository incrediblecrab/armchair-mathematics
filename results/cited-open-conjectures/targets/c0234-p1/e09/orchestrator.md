{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The odd-half-length bound leaves a specific gap: at even half-length, large fields have not yet been ruled out as counterexample targets. A complementary interpolation construction could close that gap for every k at once.",
  "hypothesis": {
    "idea": "For n=2m, choose m−1 points (t_i,u_i) on u(u+1)=t^(2m) with distinct nonzero t_i. Set b=∏(1−t_iY), interpolate deg D<m with D(0)=1 and D(1/t_i)=u_i/t_i^m, and put A=D+Y^m. Then c=(AD−1)/(Yb) is polynomial, so (A,Xb;Xc,D) has determinant one and the required even closure A−D=X^n. Only legality of the peel remains.",
    "why": "On the branch t_i=sx_i, u_i→0, the scaled pair (s^m A(Z/s),b(Z/s)) tends to (Z^m,∏(1−x_i Z)). Reverse in degrees m,m−1. The first d pivot rows alternate b_rev,a_rev,zb_rev,za_rev,… . For d≤2m−1, expanding along the monomial rows leaves, up to sign, det(e_{L+i−j}(x)), with L=m−1−⌊d/2⌋. Setting x_{L+1},…,x_{m−1} to zero makes this triangular with nonzero diagonal in every characteristic. The last pivot follows from A(0)=1 before degeneration.",
    "compute": "Verify the pivot criterion and clear interpolation denominators with H=∏t_i∏_{i<j}(t_i−t_j). Check the predicted pole-degree bound 2m³+2m−2 per point variable for H times the product of cleared minors. Genus ≤m−1 would then give attainment whenever q−1−2(m−1)√q exceeds that bound. At the smallest unresolved even half-length, test the remaining fields using Frobenius orbits and replay each successful word under (1); do not count interpolation failure as nonattainment."
  }
}
