{
  "action": "deepen",
  "reason": "The existing signed layers make an all-k test possible for two shapes. The band starts are certified; the intervening degrees are the remaining large-k candidates.",
  "hypothesis": {
    "idea": "For μ=(3,3,2) and (4,3,2), the gaps between certified bands also have nonnegative Schur coefficients.",
    "why": "Let U be the maximum q-exponent in the signed layers (7 and 10, respectively). In a gap d=jk+r with U<r<k, exactly the layers with h≤j contribute. Setting r=U+1+a and k=r+1+b parametrizes the entire gap by a,b≥0, and the coefficient is a polynomial of total degree at most |μ|−1.",
    "compute": "For every λ and relevant j, compute all mixed forward differences at (a,b)=(0,0) through total order |μ|−1. Nonnegative differences certify the whole gap by Newton expansion. A negative difference is not a witness: test exact values and independently verify any negative coefficient using (2.1) and (1.1), reporting μ, λ, k, d and its value. Check 1≤k≤U separately by exact polynomial division."
  }
}
