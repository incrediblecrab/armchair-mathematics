{
  "reduction": "No counterexample found; the extreme profiles favor the conjecture. A failure needs three supported lengths. The first size not excluded by the paper’s cited full-row verification is n=51, not a known first failure. Theorem 1.2 and Lemma 3.5 further require n<10^(10^65) and n<k^6. Even k=2 is excluded for n≥51: P_{n,2}=Catalan(n)−1>3^n, using Catalan(n)≥4^n/((2n+1)(n+1)), whereas P_{n,3}≤9^n by tableau row encoding. For an exact three-statistic test, put B_j=binom(n,j)^2(n−j)! and let b_j be the expectation, under Plancherel measure (f^μ)^2/(n−j)! on μ⊢n−j, of 1_{μ₁≤j} times ∏_{a=1}^j(1+μ′_a/(j−a+1))^(−2). Removing the first row in the hook formula gives P_{n,j}=B_j b_j. With r=n−k, failure is exactly log(b_{k−1}b_{k+1}/b_k²)>L, where L=2log(1+1/k)+log(1+1/r). The certificate is the negative integer D=P_{n,k}²−P_{n,k−1}P_{n,k+1}, not a violation for a restricted set of shapes.",
  "extreme_profiles": "Measure closeness by C=log(P_{n,k}²/(P_{n,k−1}P_{n,k+1})). The reference margin L has its unique real minimum at k(k+1)=2r(r+1). For k/n→c in (0,1), nL→g(c)=2/c+1/(1−c). Its minimum is 3+2√2 at c=2−√2. This is also the actual leading curvature on the linear scale: writing x=r/k, log b_k=−2x+(x−x²)/k+O(n^(−2)), uniformly away from c=0,1. To obtain the expansion, divide U_r in Lemma 3.7 by B_k: its ith alternating term is (−1)^i binom(2k+2i−1,i) times the falling factorial (r)_i divided by the squared rising factorial (k+1)^(overline i). Expanding the factorials and summing the exponential series gives the displayed correction; the terms are dominated by const^i/i!. The omitted second-row weight divided by B_k is at most (const/n)^k by the two-row hook bound in Lemma 3.8. Thus nC→g(c). More explicitly, if the three b_{k+i} had relative corrections u_i/n to their respective exp(−2(n−k−i)/(k+i)) profiles, failure at leading order would require u_{−1}+u_{+1}−2u_0>g(c); equality would require the next order. The actual three correction coefficients agree in the limit. By contrast, at fixed defect r≥1, C→log(1+1/r), bounded away from zero.",
  "families": [
    {
      "idea": "Realize the minimum reference margin exactly on a Pell family: X+Y√2=(1+√2)^(2m+1), k=(X−1)/2, r=(Y−1)/2, n=k+r, m≥3.",
      "why": "X²−2Y²=−1 gives k(k+1)=2r(r+1) without rounding. Here b_k→exp(−√2), so the small margin is not caused by a vanishing correction factor.",
      "compute": "For h=r−1,r,r+1 compute U_h=Σ_{a=0}^h (−1)^(h−a) binom(n,a)^2 a! binom(2(n−a)−1,h−a). Since n<2k, Lemma 3.7 is exact at all three indices: D=U_r²−U_{r−1}U_{r+1}. This needs only three finite integer sums.",
      "progress_signal": "nD/U_r²→3+2√2 from a positive gap. This is a near-equality benchmark, not a counterexample: Lemma 3.8 already excludes failure on this family."
    },
    {
      "idea": "Test the first size where an extra row can inflate the central surrogate U_r: n=2m, k=m−1, r=m+1.",
      "why": "The first central correction occurs at n=2k+2. Exactly one extra shape appears, (m,m). Its squared dimension divided by B_k is exactly 1/(m²(m+1)!), so its ability to reverse the sign can be quantified rather than guessed.",
      "compute": "Use the same U sums. The central count is U_{m+1}−Catalan(m)²; the upper neighbor is U_m. The lower neighbor is U_{m+2} minus the sum of the four hook-dimension squares for (m+1,m−1), (m,m−1,1), (m−1,m−1,2), and (m−1,m−1,1,1), for m≥3. Substitute these three integers in D.",
      "progress_signal": "nC→6. The first contaminating shape is factorially smaller than the order-1/n relative margin; a negative surrogate comparison without the four lower-neighbor corrections would not certify anything."
    },
    {
      "idea": "Probe just outside the elementary right-tail exclusion: n=15m²+1, k=15m+1.",
      "why": "Here n exceeds (k−1)²/15 by exactly one, so the first criterion of Lemma 3.8 misses the entire family. Unlike the Pell family, U_r is not the exact count.",
      "compute": "For each j=k−1,k,k+1, bracket P_{n,j} between max(0,U_{n−j}−V_j) and U_{n−j}, where V_j sums (n!)²/((a!b!)²(n−a−b)!) over a,b≥j+1 with a+b≤n. These are exact hook bounds. If the brackets do not determine the sign, use the exact coefficient recurrence in the next family.",
      "progress_signal": "The right-tail profile gives √n C→2/√11: in (3.20)–(3.24), R_r/√n→ρ=(√15+√11)/2 and R_r−R_{r+1}→1/(1−ρ^(−2)). The geometrically decaying convolution changes curvature by O(1/n). Failure of a bracket to separate zero is inconclusive, not negative evidence."
    },
    {
      "idea": "Probe drifting right-edge masses at n=m^6, s=(3log(m)/4)^(2/3), k=2m³+floor(ms).",
      "why": "All three masses have the same leading term, 1/(8πm²s) after division by n!. Their common growth rate cannot decide the sign; the curvature is smaller still.",
      "compute": "Use F_0=1, F_1=Σ_{a=0}^{n+k} z^a/(a!)² and the radial Toda recurrence from (2.47): F_{j+1}F_{j−1}=F_j(F′_j+zF″_j)−z(F′_j)². Series division is exact since F_{j−1}(0)=1; allow one degree of precision loss per step. Recover each P_{n,j}=(n!)²[z^n](F_j−F_{j−1}) through j=k+1. For integer reconstruction, use primes greater than n+k with product greater than n!, which suffices to recover each count before forming D.",
      "progress_signal": "The Airy tail and the fixed-size curvature error bounds in §3.4 give m²√s C→1. An exact D<0 at a finite parameter would count; a rounded zero from subtracting nearly equal masses would not."
    }
  ]
}
