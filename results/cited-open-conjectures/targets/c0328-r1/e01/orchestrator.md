{
  "action": "extremes",
  "reason": "Both Gaussian polynomials are symmetric of degree N=ad=bc, and their difference has constant term zero. Thus the claim fails exactly when the difference has a negative first difference at some k≤N/2. This gives a single exact test for both nonnegativity and unimodality.",
  "hypothesis": {
    "idea": "Look for a plateau in the b×c coefficient sequence where the a×d sequence still rises, especially near the midpoint.",
    "why": "For a=2 and k≤N/2=d, the a×d coefficient is ⌊k/2⌋+1. A plateau from k−1 to an even k in the b×c sequence is therefore an exact obstruction.",
    "compute": "Scan N in increasing order through 2000, taking a∈{2,3}, d=N/a integral, and every factor pair bc=N with a<b≤c (b=a gives zero). Compute G(r,s)=[r+s choose r]_q by G(r,s)=G(r,s−1)+q^s G(r−1,s), with boundary values 1. For D=G(b,c)−G(a,d), test every 1≤k≤⌊N/2⌋. At the first drop, report (a,b,c,d), k, and the two adjacent coefficients of each Gaussian polynomial; otherwise report the verified bound."
  }
}
