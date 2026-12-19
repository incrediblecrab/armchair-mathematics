{
  "action": "deepen",
  "reason": "Search every x-layer at growing rank, rather than only layers near either edge. Fixing the minority exponent v makes this practical: an exact factor reduces the interpolation degree to the sum of the v largest column indices.",
  "hypothesis": {
    "idea": "Test initial-row minors with two blocks of consecutive columns separated by a large gap. Use ranks r=8,12,16,24 and J_k=s+k+g·1_{k≥r/2}, with s=0,1 and g=0,r,2r. Target 3≤v≤min(8,r/2).",
    "why": "Set a=1 and write C_v(x)=[b^v]H. In each determinant term contributing to C_v, at most v columns receive a positive b-degree. Each untouched column k is divisible by the rising factorial (x)_{J_k}, since P_n(x;1,0)=(x)_n. Thus B_v=∏_{k=0}^{r-v-1}(x)_{J_k} divides C_v. The known vanishing for m<binom(r,2) gives deg_x C_v≤ΣJ_k, so deg(C_v/B_v)≤L_v=Σ_{k=r-v}^{r-1}J_k.",
    "compute": "At positive integers x=1,…,L_v+1, compute the determinant modulo b^{v+1}, divide its b^v coefficient by B_v(x), and interpolate exactly. Check at x=L_v+2. Multiply back by B_v before testing signs: a negative [x^t]C_v is exactly the original coefficient [x^t a^{D-t-v}b^v]H, whereas a negative quotient coefficient alone is not a counterexample."
  }
}
