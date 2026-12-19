{
  "action": "deepen",
  "reason": "A recurrence and a hook-length bound appear to prove nonnegativity for every stable deficit and every gap at once. This would replace the proposed r=17 computation and confine any counterexample to m−1<2r.",
  "hypothesis": {
    "idea": "Set v=m−1, w=n and T(v,w)=B_v B_{w+1}−B_{v+1}B_w. The stable recurrence gives T(v,w)=v²z²T(v−1,w−1)+(w−v)z B_v(2B_w−(v+w)zB_{w−1}). For v≥2r, induction on r works if G_a(w)≥w G_{a−1}(w−1) for 1≤a≤r−1.",
    "why": "Put k=w−a. The hook formula gives G_a(w)=binom(w,a)² a! E[R(k,μ)²] under Plancherel measure on μ⊢a, where R(k,μ)=∏_{j=1}^{μ₁}(k−j+1)/(k−j+1+μ′_j). Couple μ to its Plancherel predecessor ν⊢a−1. Adding a box in column j≤a changes only that column's factor, so R(k,μ)/R(k,ν)≥(k−a+1)/(k−a+2). The first row k is unchanged in G_{a−1}(w−1). Hence G_a(w)/G_{a−1}(w−1)≥(w²/a)((k−a+1)/(k−a+2))²>w whenever w≥2a+2. The induction only needs w≥2a+3.",
    "compute": "Verify the recurrence identity and hook ratio independently, then close the coefficient induction: the bracket is nonnegative through degree r−1 since v<w; B_v is nonnegative there by stability; and v−1≥2(r−2) for the recursive term when r≥2. Check r=0,1 directly and translate [z^r]T back to the full ordered convolution. Do not extrapolate to v<2r."
  }
}
