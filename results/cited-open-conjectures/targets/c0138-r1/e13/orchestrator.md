{
  "action": "team",
  "reason": "The evidence favors the bound but does not prove it. With quintics now settled through c ≤ 10³², three parallel searches can establish an all-degree exclusion at that height. That is a stronger endpoint than extending the degree-9 denominator window alone.",
  "hypothesis": {
    "idea": "No admissible surd presentation in any degree has both c ≤ H = 10³² and M² > P³.",
    "why": "A winner requires D³k² < (pq)^(s−3). For quartics, pq ≤ H^(1/2)k^(−1/4), so k⁹ < H²: fewer than 13 million radicands suffice. For fixed k, a winner also satisfies |q·k^(1/s)−p| < D/p^(s−1) < q^(−1−s/3). With Q=floor(H^(1/s)) and a certified 64-bit dyadic approximation x to the root, one closest fraction to x of denominator ≤ Q suffices whenever q^(−1−s/3)+Q/2⁶⁴ < 1/(2Q), by separation of reduced fractions.",
    "compute": "1. Quartics: q ≤ 100000 is already excluded. For every remaining k with k⁹ < H², reconstruct the closest fraction; the separation test holds throughout q > 100000. 2. Sextics: enumerate q ≤ 256 directly using p³(p⁶−1) < q¹⁵. For larger q and k ≤ 16⁶ use closest-fraction reconstruction. For k > 16⁶, nearest-k necessity gives 16q < p ≤ 215443, and D < q². Sieve these pairs by distance of p⁶ mod q³ from zero modulo q³ before reconstructing k; along p = r+hq the residue is quadratic in h. 3. Septics: q ≤ 4096 is settled, so reconstruct only k ≤ floor(H/4097⁷). For degrees 8–10 enumerate 2 ≤ q < p ≤ floor(H^(1/s)) and test the nearest k; these total fewer than 58 million pairs. Apply the exact height, coprimality and M² > P³ tests to survivors and certify any hit as a convergent. Together with the logged results for s ≤ 3, s = 5 and s ≥ 11, these ranges exhaust the hypothesis."
  }
}
