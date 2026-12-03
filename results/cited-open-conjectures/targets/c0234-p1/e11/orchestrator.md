{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. At the next half-length, n=19, two rational words could settle almost every characteristic at once: only primes bad for both words need a separate check. This is a sharper test than sweeping all q<2897.",
  "hypothesis": {
    "idea": "The repeated-root choice A=(1−Y)^9 yields complementary rational certificates for girth 38 at k=33,34, with the remaining fields covered by direct constructions.",
    "why": "Set P=bY^9−(b+1)c and F=1+YcP. At Y=1, c=1 gives F=0 and ∂F/∂c=−(b+2), so for b≠−2 the nine coefficients of c modulo (Y−1)^9 are determined exactly. A legal peel with b(b+1)≠0 gives the odd-tail parameter h=b+1.",
    "compute": "Try b=−3,1,2,3 over the rationals. For each legal peel, form the 38-letter word and replay (1) at k=34, checking nonzero increments and return to the zero edge. For each verified word take the product of its reduced letter numerators and denominators; factor the gcd of these products. Only prime divisors of that gcd remain. In characteristic two test the full word (a,a,a,1+a,1^15) repeated twice over F₂[a], for a≠0,1. For remaining primes try modular b, then mixed Frobenius nodes, checking prime fields before extensions. A failed peel is not a counterexample; only an exhaustive zero count for unrestricted legal halves would be decisive."
  }
}
