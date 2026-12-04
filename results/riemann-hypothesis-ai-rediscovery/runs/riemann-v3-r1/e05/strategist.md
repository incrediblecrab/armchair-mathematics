[
  {
    "idea": "Prove P by bounding the dyadic mean square of the Möbius summatory function. Set M(n)=∑_{k≤n} μ(k) and B(X)=∑_{X≤n<2X} M(n)².",
    "why": "A bound B(X) ≤ Cδ X^(2+δ) for every δ>0 and every dyadic X would make D(s)=∑_{n≥1} M(n)(n^(−s)−(n+1)^(−s)) locally uniformly convergent on Re(s)>1/2. For Re(s)>1, summation by parts gives D(s)ζ(s)=1. Analytic continuation then excludes right-strip zeros.",
    "compute": "First prove in Lean that the sum of absolute values over one block is at most |s| X^(−Re(s)−1)√(X B(X)), using the integral of the derivative of x^(−s) and Cauchy–Schwarz. Compute B(X) exactly through X=2^16 to test estimates based on the identity ∑_{d≤n} M(⌊n/d⌋)=1.",
    "progress_signal": "A Lean implication from the stated dyadic bound to P isolates the missing arithmetic estimate. Finite block values can falsify proposed bounds with explicit constants, but cannot prove the all-scale estimate."
  },
  {
    "idea": "Construct a candidate counterexample by following a simple zero of Hurwitz ζ(s,a) from a=1/2 to a=1, where the endpoint function is exactly Riemann ζ.",
    "why": "At a=1/2, ζ(s,1/2)=(2^s−1)ζ(s), so sₖ=2πik/log 2 is an explicit simple zero for k≠0: ζ(sₖ)≠0 by reflection and nonvanishing on Re(s)=1. Varying a breaks the factorization and gives a genuine zero branch to track, without mistaking a cutoff zero for a ζ zero.",
    "compute": "Start with k=1,2. Predict each step using ds/da=sζ(s+1,a)/∂ₛζ(s,a), then certify it separately: use uniform Euler–Maclaurin bounds and interval Newton on a rational parameter interval, with endpoint enclosures identifying the same root in consecutive steps.",
    "progress_signal": "First certify one simple seed and one positive-length continuation interval. The decisive certificate is a terminal disk at a=1 lying wholly in 1/2<Re(s)<1, or wholly in 0<Re(s)<1/2 followed by reflection. Loss of isolation is not evidence for ¬P."
  },
  {
    "idea": "Search for a single integer n>5040 violating Robin's divisor-sum inequality, independently of any complex root search.",
    "why": "Robin's forward implication says P forces σ(n)/n < exp(γ) log log n for every n>5040. A strict reverse inequality therefore suffices. Colossally abundant integers are targeted candidates because they maximize σ(n)/n^(1+t) for suitable t>0.",
    "compute": "Generate candidate prime exponents by comparing σ(p^(a+1))/σ(p^a) with p^(1+t). From each factorization, enclose σ(n)/n−exp(γ) log log n using rational interval bounds; bracket γ between Hₘ−log(m+1) and Hₘ−log m. Calibrate on 5040 and 55440 before scaling.",
    "progress_signal": "Certify a positive difference at 5040 (excluded) and a negative one at 55440 (eligible). A positive lower endpoint at an eligible integer would give a finite witness; deriving answer_notP would still require a Lean proof of Robin's forward implication, which is not in the supplied library."
  }
]
