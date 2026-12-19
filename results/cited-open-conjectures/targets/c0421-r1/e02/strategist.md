[
  {
    "idea": "Search for primes p ≡ 5 mod 8 where both signs of several Gaussian-integer test values are killed, possibly in different rows.",
    "why": "The two square roots ±i of −1 are both nonresidues for these primes, so ±j²i must both be hit for every j not divisible by p. This gives a sieve across primes: killing one sign makes a Gaussian norm divisible by p, but killing both makes the real and imaginary parts separately divisible by p.",
    "compute": "For N = 16384 and 32768, let M be the product of primes p ≡ 5 mod 8 in (N,2N). For j = 1,…,8, compute W = ∏_{r=0}^N L_r(j²i) modulo M, where L_r = r!Q_r, L_0 = L_1 = 1, and L_{r+1} = (2r+1)X^(r mod 2)L_r − r²L_{r−1}. Replace M by gcd(M, Re W, Im W). For each remaining prime, recheck the probes at the true cutoff m = (p−1)/2, then test all nonresidues.",
    "progress_signal": "Count primes passing 1, 2, 4 and 8 pairs at the true cutoff. A prime passing all eight has 16 distinct certified hits; it is a counterexample only if the remaining nonresidues also have vanishing rows."
  },
  {
    "idea": "Look for primes p = 15k−1 where seven interior rows hit unusually many distinct nonresidues because they come from one curve.",
    "why": "For x² = c, put f(T) = 1−2xT¹⁵+T³⁰ and m = (p−1)/2. The Hasse–Witt matrix of y² = f(T) can be nonzero only on its antidiagonal. Entry i there is the coefficient of T^(pi−(15−i)) in f(T)^m, namely P_{ik−1}(x) modulo p. Reciprocal coefficients agree, leaving seven distinct tests, i = 1,…,7. Thus the hypothesis is that this curve is nonordinary for many trace-zero parameters x, not that any single row splits completely.",
    "compute": "Take the first 32 primes p > 10000 with p ≡ −1 mod 15. Compute h = deg gcd(X^m+1, ∏_{i=1}^7 Q_{ik−1}(X)). As a same-parity control, repeat with rows ik+1. For the largest h/m, test the uncovered nonresidues against all remaining rows.",
    "progress_signal": "Report h alongside the control count: an excess matters only if h is also large relative to m. Certify full coverage by final cofactor 1; a nonzero survivor product instead rules out that prime."
  },
  {
    "idea": "Test whether even and odd rows cover nearly complementary sets at a prime p ≡ 7 mod 8.",
    "why": "Consecutive rows cannot vanish at the same nonresidue: the recurrence would propagate the zero back to Q_0 = 1. This suggests testing for less overlap between parities than independent sets would have, without assuming that more distant rows are disjoint.",
    "compute": "For every p ≡ 7 mod 8 up to 4096, run the recurrence through m at every nonresidue. Store the first even and first odd vanishing row separately. Let e and o count distinct nonresidues hit by each parity, and let t count those hit by both. The exact survivor count is m−e−o+t.",
    "progress_signal": "First check whether e+o ≥ m even once; otherwise repeats within parities alone rule out this entire range. Where it holds, the overlap budget is e+o−m: equality t = e+o−m certifies a counterexample, with a stored vanishing row for every nonresidue. Any excess is exactly the number of survivors."
  }
]
