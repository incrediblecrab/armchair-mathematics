{
  "action": "team",
  "reason": "No witness is known. Three complementary searches can settle every degree at c ≤ 10³² without guessing a defect family. The quartic search has an exact radicand cutoff, and the quintic search needs fewer than nine million additional rational reconstructions.",
  "hypothesis": {
    "idea": "Test whether any quartic, quintic, or degree-6–10 witness survives at C = 10³². Degrees 2–3 and ≥11 are already excluded at this height.",
    "why": "Writing D = |d|, the bound R ≤ (pq)^(s−3)/(D³k²), together with pˢ ≤ C and kqˢ ≤ C, gives the necessary inequality D^(3s) k^(3s−3) < C^(2s−6). Thus every quartic witness has k⁹ < 10⁶⁴. For each k set Q = floor((C/k)^(1/s)) and x = floor(2⁸⁰ k^(1/s))/2⁸⁰, using integer roots. Whenever Q/2⁸⁰ + 1/(k q p^(s/3)) < 1/(2Q), the logged approximation bound makes a winner the unique closest reduced fraction to x with denominator ≤ Q.",
    "compute": "1. Quartics: enumerate nonsquare k ≥ 2 with k⁹ < 10⁶⁴. Only q > 100000 is open; the reconstruction inequality holds throughout since Q ≤ 10⁸. 2. Quintics: reconstruct once per irrational radicand 10⁶ < k < 10⁷ with Q > 100000. The prior windows cover all other cases, and here Q ≤ 158489. 3. Degrees 6–10: for k ≤ 10⁶ reconstruct above q = 256, where Q ≤ 215443 makes the inequality sufficient; enumerate smaller denominators directly. For k > 10⁶, shard by p ≤ floor(C^(1/s)) and test the nearest integer to pˢ/qˢ only for 10⁶ qˢ < pˢ, necessary because D < qˢ/2. Even for sextics this gives q < p/10. In each branch enforce the height, irrationality and coprimality conditions and compare M² with P³ exactly. Return an explicit convergent certificate for any win; otherwise report completed ranges and counts."
  }
}
