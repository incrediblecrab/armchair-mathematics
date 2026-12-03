{
  "action": "extremes",
  "reason": "The unbounded-d gap has structure: for each fixed off-diagonal pair, the leading large-d coefficient profile is strictly positive in its interior. An effective bound would confine any counterexample for that pair to a finite search.",
  "hypothesis": {
    "idea": "Prove eventual positivity for each fixed pair, then search the remaining finite range for nonrow shapes starting at n=12, retaining zero-diagonal cases.",
    "why": "Write F(q,t)=[s_λ]J_μ. At q=1, F(1,t)=K∏_c(1−t^{leg(c)+1}), where K=[s_λ]∏_j e_{μ'_j}>0 for λ dominated by μ. Thus for m/d=x, the leading term of [u^m]C_d is K d^{n−1} times the convolution of the interval indicators [0,leg(c)+1], evaluated at x. This is strictly positive for 0<x<R, including at internal breakpoints. Near the lower edge only F(q,0) contributes; its Schur coefficients are nonnegative by q-Whittaker/Hall–Littlewood duality. Simultaneous inversion gives the upper edge by reciprocity.",
    "compute": "Use the logged exact binomial sum to bound the interior error by B d^{n−2}, uniformly on 1/2≤m/d≤R−1/2. Certify a rational positive lower bound for the convolution there, piece by piece, and use the explicit numerator shifts to determine when the edge argument applies. Search below the resulting cutoff with the exact sum, pruning whole polynomial strips when possible. A failure must give μ, λ, d, m and the negative integer [u^m]C_d itself."
  }
}
