{
  "action": "team",
  "reason": "The rank-five class with V=0 and Q=-1 gives an exact boundary point. Test two ways to cross into V>0, alongside an independent search on the freely extended Fano dual where the first untested Euler correction has a simple sign criterion.",
  "hypothesis": {
    "idea": "Test three families: pencil additions to the matching class D₀ on PG(4,2); small integral perturbations of tD₀ that need not themselves be nef; and rank-three heights up to 3 on the freely extended Fano dual.",
    "why": "Pencil additions preserve nefness and make the score affine in the pencil coefficient. Other perturbations can lower exceptional heights, which adding a nef summand at fixed top height cannot do. On the Fano dual, a height-3 flat contributes negatively precisely when its interval packing has slack at least two.",
    "compute": "1. For each S₆-orbit of rank-two flats U, set P=α−Σ_{U⊆F⊊E}x_F. This pencil has P²=0, so V(tD₀+kP)=4t³k·deg(D₀³P), and Q(tD₀+kP)=A(t)+kB(t) with A,B of degree at most three. Compute the polynomials exactly and test all positive integers t,k, without a cutoff. 2. Fix a 3+3 coordinate partition and enumerate stabilizer-invariant height perturbations Δ with entries −1,0,1 and Δ(E)=0 or 1. For each direction use interval LPs to find the feasible integer tail of tD₀+Δ; check its cubic volume and score on that tail. 3. On the Fano dual keep rank-two heights zero and allow c_R≤3. Use Q=C₄(a−1)−Σ_H C₄(b_H)+Σ_{c_R=3}(1−s_R), where s_R=a−3−Σ_{H⊃R}(b_H−3). Search without fixing the gap, prioritizing simultaneous large slacks. Require exact positive volume, all-interval witnesses, and an independent Euler calculation for any negative."
  }
}
