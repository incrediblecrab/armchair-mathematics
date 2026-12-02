[
  {
    "idea": "Move one column to the exact point where the last two cofactors cancel at degree zero. Take I=(0,...,m) and J=(0,...,m−1,N), with N near m(m−1).",
    "why": "Write D(t)=Σ_i Q_i(t)c_{N+i}(t) by expanding the last column. The factorial–Vandermonde formula gives Q_{m−1}(0)=−m²Q_m(0), so the ratio of the subtracted term to the leading term at t=0 is m²/(N+m). At N=m(m−1) it is exactly one. The full constant term is positive, but the balance can move with monomial degree. Unlike a global shift, moving N leaves every Q_i unchanged.",
    "compute": "For m=5,...,12, cache the signed polynomial cofactors Q_i once. Sweep N=m(m−1)+δ for every integer |δ|≤m. Using the product (8.4) and integer convolution, inspect every d_k=[t^k]D through floor((m²+N)/2); reversal covers the rest.",
    "progress_signal": "Track the degrees where Q_m c_{N+m}+Q_{m−1}c_{N+m−1} changes coefficient sign as N crosses the predicted point. The decisive test is whether the remaining cofactors restore positivity: report (m,N,k,d_k) only if the full sum is negative."
  },
  {
    "idea": "Separate even and odd columns into two blocks so that evaluation at t=−1 splits one large determinant into two smaller ones. Take I=(0,...,2m−1) and J=(0,2,...,2m−2,2h+1,2h+3,...,2h+2m−1).",
    "why": "Equation (8.4) gives c_{2j+1}(−1)=0 and c_{2j}(−1)=(−1)^j((2j−1)!!)^2. Grouping rows by parity therefore splits D(−1) into blocks, while D(1) remains a full determinant. The useful test is not the sign of D(−1): it is whether |D(−1)| exceeds D(1), forcing the sum of either the even or the odd monomial coefficients to be negative.",
    "compute": "For m=4,...,10 and h=m,...,3m, compute D(1) and D(−1) by exact integer elimination, retaining the row permutation sign. For any violation, and for the three largest ratios |D(−1)|/D(1) even if none violates, compute D modulo t^4−1 and t^8−1 by a division-free determinant.",
    "progress_signal": "A negative coefficient of D mod (t^L−1) gives a negative sum in one degree class. Double L: that class splits into two, at least one still negative. Once L>ΣI+ΣJ this yields an individual negative d_k and the explicit certificate (m,h,k,d_k)."
  },
  {
    "idea": "Test two interior holes in a compact high-rank minor where a Plücker identity nearly cancels two products of single-hole minors. Set I=B=(0,...,r−1) and J=(B minus {p,q}) union {u,v}, sorted, with p<q<r≤u<v.",
    "why": "Write D(C) for the minor with columns C and H(p,w) for D(B with p replaced by w, sorted). Then D(B)D(J)=A−E, where A=H(p,v)H(q,u) and E=H(p,u)H(q,v). The factorial–Vandermonde formula gives the exact relative difference (A(0)−E(0))/A(0)=(q−p)(v−u)/((u−p)(v−q)). Nearby holes and nearby replacements make this small without a large shift or a remote column.",
    "compute": "Take r=8,12,16,20; p in {1,floor(r/4)}; q=p+2 or p+3; u=r; and v=r+1 or r+2. Cache the single-replacement minors through degree 3r. Divide A−E by D(B) as a truncated exact series, valid since D(B)(0)>0, and inspect every quotient coefficient through degree 3r.",
    "progress_signal": "Compare the predicted degree-zero cancellation with the actual coefficients at r≤k≤3r. Inspect the quotient even if A−E has positive coefficients: division need not preserve their signs. A negative quotient coefficient certifies (I,J,k,d_k); positive results would add finite evidence for the conjecture, not a proof."
  }
]
