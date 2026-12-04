{
  "action": "deepen",
  "reason": "The boundary-series test is exhausted. Test cyclicity instead on a vector that mixes the head and tail at every ternary cut but still permits an exact distance calculation. A positive limiting distance would rule out W as a counterexample; zero would establish cyclicity for this vector only.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Take x(a)=∑_{j≥0}(a_j−1)/(j+1), where a_j is the jth ternary digit. The centered digits are orthogonal, so the series converges in L² although its coefficients are not absolutely summable. Since 1 is cyclic for W, x is cyclic exactly when dist(1,K_W(x))=0.",
    "why": "At d=3^m, write x=h_m+t_m as its head sum plus its tail sum. For k<d, a shift by k crosses the head boundary at most once. On each head residue, W^k x is therefore a linear combination of just four tail vectors: 1, t_m, W_m 1, and W_m t_m. This retains the carry exactly, even for arbitrarily large polynomial coefficients.",
    "compute": "Derive the four-vector Gram matrix by conditioning on the first tail digit that is not 2. Use it to express ρ_m=dist(1,span{x,Wx,…,W^(3^m−1)x}) as an exact least-squares problem. Prove either a uniform positive lower bound or an explicit sequence of polynomials whose residuals tend to zero; finite-depth trends alone decide neither."
  }
}
