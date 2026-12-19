[
  {
    "idea": "Audit the two boundary cases against one known polynomial. For m≥3, take A=(2m,2m−2,…,2) and ν=∅,(1),(2). Pair A/ν with νᶜ/Aᶜ, where the complement lists the missing parts in {1,…,2m}.",
    "why": "Antidiagonal reflection and label reversal preserve the filling count. The straight shape has no fixed starts, while every reflected inner partition ends in 1. This gives an independent benchmark for arbitrarily many free rows. The evidence favors positivity; no counterexample is known from these tests.",
    "compute": "Let G(t)=∏_{i=1}^{m+1}∏_{j=1}^m (t+i+j−2)/(i+j−1) and ∇G(t)=G(t)−G(t−1). The first two deleted cells are successive unique minima, so both orientations have polynomial ∇^{|ν|}G. Audit endpoint order and signed cofactors separately in each orientation, starting at m=6.",
    "progress_signal": "All six slopes must equal 1/(m·binom(2m,m)), since G has multiple roots at −1 and −2. At m=6 the target is 1/5544. On each reflected shape the one-extra term already equals the target, so the integrated two-extra correction must vanish exactly."
  },
  {
    "idea": "Test a visible fixed/free seam with a positive, zero, and negative slope change. Use λ_g=(L,9,8,6+g,5,2), μ=(9,8,5), g=0,1 and L=10,11,12.",
    "why": "Unlike the logged cutoff test, the first free row reaches the changed column 5. Six small intervals test both propagation and the cofactor sign; checking positivity alone would miss either error.",
    "compute": "For each interval compute its actual slope S_g=Σ_{j=1}^d (−1)^{j−1}C_j/j, where d is the cell count and C_j counts chains of j strict, not necessarily saturated, inclusions between the endpoints. Independently, the residual recurrence predicts S_1−S_0=3∫₀¹(1−2u)u^{L−3}(1−u)^8 du.",
    "progress_signal": "The three differences must be 1/583440, 0, and −1/2771340, respectively. A wrong difference challenges the recurrence; a negative individual S_g, with its chain sum, refutes the conjecture."
  },
  {
    "idea": "Recover the entire arm density from exact slopes on the core (10,8,6,4,2)/(8,1), rather than sampling more long-arm shapes.",
    "why": "This tests the pointwise argument independently of the cofactors. It also distinguishes a failure of the proposed bound from a failure of positivity and gives a route to an explicit witness in the latter case.",
    "compute": "Extend the first row by E=1,…,21 cells and compute each slope S_E by strict chains. Recover H(v)=Σ_{j=0}^{20}h_j v^j from the nonsingular rational moment system S_E=Σ_j h_j·j!E!/(j+E+1)!. Compare coefficient by coefficient with the predicted H(v)=(1−v)^7 v^4(1+3v+6v²+9v³−18v⁴).",
    "progress_signal": "The midpoint must give H(1/2)=1/512. Test by exact root isolation whether H lies between v²(1−v)^7 and v⁴(1−v)^5 throughout [0,1]. A bound violation alone is not a counterexample. If H(p/q)<0, translate the core by (N,N) and append E east then N north steps, with E=ℓ(q−p), N=ℓp. Increase ℓ until the resulting interval has an exact negative chain sum."
  },
  {
    "idea": "Use a last-label chain count to isolate individual omitted-base classes, testing both seam signs and exterior-algebra cancellation beyond the slope.",
    "why": "The log checked singleton signs on an unperturbed seam and vanishing linear terms for multiple omissions. A moving seam tests each sign separately; six omitted bases give a new prediction through cubic degree.",
    "compute": "With b base starts, cut off the last b labels. Enumerate b weak inclusions from each intermediate ν to λ. A diagonal cell in free row p entering at step j uses base h=p+j−b−1 if 1≤h≤b. Let W_A(ν) count tails omitting exactly A. With containment matrix Z, the exact degree-d class coefficient is (Z^(−b)(log Z)^d W_A)_μ/d!. For b=3 use (11,8,6,4+e,3,2,1)/(7,5,m), e=0,1 and m=1,2. For b=6 use (9,8,…,1)/(8,1).",
    "progress_signal": "Increasing e must change the three singleton slopes, in base order, by (−3/1361360)·(2+1_{m=1},3,1). For b=6 each class must vanish to order at least ceil((|A|+1)/2); in particular the all-omitted class must have zero cubic coefficient. A failed class identity diagnoses the proof, not the conjecture."
  },
  {
    "idea": "Use ordinary skew determinants as an independent oracle for free-start minors on P=(12,9,7,5,3,1)/(8,1).",
    "why": "The gain over the logged tied-diagonal tests is an invertible reconstruction that does not use shifted paths. It ranks lower because it tests the bijection at a fixed t rather than the slope bound.",
    "compute": "At t=4 there are 35 weak diagonal tuples d. Use probes Q=(c₁,…,c₄), with c_j=1+4(4−j)+h_j and h_j∈{0,1,2,3}. Transpose Q and translate by (2,2) to match diagonals. The ordinary skew determinant of the union gives Σ_d M_Q(d)M_P(d). Compute M_Q(d) by row enumeration and solve the 256 equations over the rationals.",
    "progress_signal": "Exhibit 35 independent probe rows by exact elimination, then compare every recovered integer M_P(d) with its free-start minor. A discrepancy identifies a specific diagonal tuple and endpoint configuration without relying on cancellation in the total."
  }
]
