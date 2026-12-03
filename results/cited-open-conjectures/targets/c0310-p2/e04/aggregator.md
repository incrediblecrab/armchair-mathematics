[
  {
    "idea": "Finish the three-block search, prioritizing the untested coefficients between the factorial edge and quarter degree.",
    "why": "The evidence favors the statement, but the unequal-gap family was tested at only one interior degree per order. Filling that gap is more informative than increasing the order of the already well-tested consecutive family.",
    "compute": "Write f_n(t)=∏_{h=1}^n(n+1−h+ht), F=det[f_{i+j}(t)], D=ΣI+ΣJ and c_k=[t^k]F. For N=3,6,…,30 use i_v=v and j_v=N+v+N·1_{v≥N/3}+3N·1_{v≥2N/3}. Scan 2≤k<⌊D/4⌋ first, then ⌊D/4⌋<k≤⌊D/2⌋. Next vary the block lengths: take r=3m+1, 2≤m≤8, and j_v=r+v+(r−1)·1_{v≥m}+(3r+1)·1_{v≥2m+1}.",
    "progress_signal": "A negative c_k gives the indices, degree and signed integer required. Independently verify any hit by interpolating v^D F((v−1)/v) from determinants with entries n! binom((n+1)v−1,n), n=i+j, at v=1,…,D+1."
  },
  {
    "idea": "Eliminate the linear coefficient exactly, then screen multiscale column gaps at quadratic cost in the truncation degree.",
    "why": "For consecutive rows, put p_v(u)=∏_{w≠v}(j_v+u−j_w)/(j_v−j_w). Differentiating the factorial Vandermonde using [t]f_n=(n+1)!(H_{n+1}−1) gives c_1/c_0=binom(r,2)+Σ_v(j_v+1)(H_{j_v+1}−1)p_v(1), with H_n the harmonic number. Every p_v(1)≥0 because an integer column shifted by one cannot cross its successor. Thus the consecutive-row reduction and symmetry exclude k=1,D−1 as witnesses; k=2 is the first open edge target.",
    "compute": "Use r=3d, d∈{3,5,7}, consecutive rows, and j_v=v+N·1_{v≥d}+N²·1_{v≥2d} for N∈{8,16,32}. Form A_q=([t^q]f_{i+j}) for q=0,1,2 and X_q=A_0⁻¹A_q. Compute c_2/c_0=tr(X_2)+((tr X_1)²−tr(X_1²))/2 over the rationals. A close-gap comparison is j_v=s+v+⌊v/3⌋ with s=0 or r².",
    "progress_signal": "The linear exclusion applies to all shapes, not just the samples. A negative quadratic ratio gives the exact certificate after multiplication by c_0=(∏_v j_v!)∏_{u<v}(j_v−j_u)."
  },
  {
    "idea": "Search compact column shapes in batches rather than selecting individual gap patterns.",
    "why": "Compact columns showed stronger cancellation than the separated controls in the log. Three deletions vary four run lengths, and one truncated inverse covers every placement. A fixed-degree partition sweep separately tests whether shape matters when total degree is held constant.",
    "compute": "For r∈{8,12,16}, u∈{5,7,9}, s=2^u and K=ru, form M_ij=f_{s+i+j}(t)/(s+j)! for 0≤i,j≤r+2 modulo t^(K+1). For each three-column deletion C, set R={r,r+1,r+2}; Jacobi gives the normalized target as (−1)^(ΣR+ΣC) det(M) det(M⁻¹[C,R]). The inverse exists since det M(0)=∏_{h=1}^{r+2}h!. For the fixed-degree sweep use r∈{6,8}, s∈{0,32}, j_v=s+v+λ_{r−v} for all partitions λ of 18 with at most r parts, and truncate at degree 16.",
    "progress_signal": "Scan untested k≥2. For a negative normalized coefficient in the deletion search, multiply by ∏_{j∉C}(s+j)! and recompute that coefficient directly on the retained columns."
  },
  {
    "idea": "Test the negative cubic production-matrix factor inside a full Hankel determinant.",
    "why": "The normalized auxiliary block starts E(t)=1−2t+35t²+36t³+…, so [t³]E²=−68. Separated copies put this factor in a specified Cauchy–Binet expansion. Neither its other factors nor the other summands have been accounted for by −68; the full cubic is cheap enough to test directly.",
    "compute": "Start with I=(3,4,9,10), J=(1,2,7,8) and compute det[f_{i+j}] modulo t⁴. Generalize to V=⋃_{h=0}^{m−1}{Lh,Lh+1}, I=V+3, J=1+s+V for 2≤m≤8, L∈{6,7,11}, s∈{0,1,mL}. Compare consecutive columns J=(s+1,…,s+2m). For the variant repeating the block in successive transitions rather than at separated indices, start with I=(0,1,2,3), J=(8,9,16,24).",
    "progress_signal": "Only [t³]det[f_{i+j}]<0 counts. If extending beyond the cubic, target degrees where the exact block power has a negative coefficient, not degrees selected merely because they are odd."
  },
  {
    "idea": "Test the logarithmic shoulder with one column block fixed and another moving away.",
    "why": "The previous logarithmic-degree search translated three adjacent columns together. Holding half the columns fixed changes the gap geometry without requiring a full polynomial at very large indices.",
    "compute": "Take I=(0,…,7), J=(0,1,2,3,N,N+1,N+2,N+3), N=2^m for 5≤m≤12. Form the entries from the product for f_n modulo t^(4m+1) and test 2≤k≤4m. A three-tail comparison uses 4≤r≤12, J=(0,…,r−4,N,N+1,2N), N=r·2^m for 1≤m≤8, through k=m+2.",
    "progress_signal": "Record the least exact c_k/[t^k]∏_v f_{v+j_v} and its indices. A shrinking positive ratio localizes cancellation; only a negative numerator refutes the statement."
  },
  {
    "idea": "Use weighted gamma prefixes to test the stronger edge-normalized inequality on the three-block data.",
    "why": "This reuses computed minors and can certify all degrees of one minor at once, even when individual gamma coefficients are negative. It tests a sufficient condition for positivity rather than repeating the excluded negative-gamma test.",
    "compute": "Let L=∏_v f_{v+j_v}, d=⌊D/2⌋, and expand L(0)F−F(0)L=Σ_h g_h t^h(1+t)^(D−2h) by triangular extraction. Test B_j=Σ_{h≤j}g_h binom(D−2h,d−h) for 0≤j≤d. For each k≤d the ratio binom(D−2h,k−h)/binom(D−2h,d−h) is nonincreasing in h, with out-of-range numerators zero.",
    "progress_signal": "If every B_j≥0, summation by parts proves c_k/[t^k]L≥c_0/L(0) for every degree of that minor. A negative prefix proves neither failure of the stronger inequality nor failure of Hankel positivity; inspect the actual coefficients."
  },
  {
    "idea": "Force a parity imbalance and inspect the whole middle band affected by the highest possible gamma term.",
    "why": "With 4m consecutive rows and only m odd columns, each determinant term contains at least m odd-index entries and hence at least m factors of a+b. This differs from the balanced-parity family already tested: moving the odd columns preserves degree while changing their contribution across several middle coefficients.",
    "compute": "Use m∈{2,3,4,6}, g∈{0,m,4m}, p∈{0,m,2m,3m}, and j_v=2(m+v+g·1_{v≥2m})+1_{p≤v<p+m} for 0≤v<4m. Put K=(D−m)/2. Compute γ_h=[z^h]det[T_{i+j}(z)] with T_n(z)=n!∏_{h=1}^{⌊n/2⌋}(1+(n+1−2h)²z/(h(n+1−h))). Test c_k=Σ_{h≤K}γ_h binom(D−2h,k−h) for K≤k≤⌊D/2⌋.",
    "progress_signal": "For m=2,g=0,p=2 the first targets are c_58 and c_59 at D=118. Compare the signed integers across placements; the sign of γ_58 alone is irrelevant."
  },
  {
    "idea": "Merge the negative-rational evaluation tests into one exact residue filter with optional derivative weights.",
    "why": "A negative evaluation alone says nothing about monomial positivity. Residue filtering instead gives sums of original coefficients with nonnegative weights, and any negative sum can be refined to a single witness.",
    "compute": "For B∈{2,4,8,16}, L=B+1 and 2≤m≤5, concatenate row pairs (Lh,Lh+1) and column pairs (Lh+L−2,Lh+L−1), 0≤h<m. At t=−1/B the off-parity blocks vanish. Compute B^D F(z(1+u)/B) modulo z^q−1 and u^(d+1), starting with q=2 and d∈{0,1,4,8}. Bucket [z^e u^d] equals Σ_{k≡e mod q}binom(k,d)c_k B^(D−k). For an anti-diagonal zero pattern use consecutive rows, r∈{6,9,12}, B a power of two ≥r, and j_v=(B+1)b_v−r+v with b_v=1,2,4 on successive thirds.",
    "progress_signal": "Double q after a negative bucket and retain a negative child. Once q>D, divide by the positive weight to recover the exact c_k. Positive coarse buckets do not certify their members."
  },
  {
    "idea": "Use distant adjacent column replacements as a tunable Plücker cancellation test.",
    "why": "Replacing two or four columns yields an exactly controllable cancellation at t=0. This ranks below direct shoulder searches because the small margin belongs to a determinant identity, not necessarily to a coefficient of the target minor.",
    "compute": "For r∈{12,18,24}, consecutive rows, K={r,…,2r−3}, u=2r−2 and L∈{r²,2r²}, scan columns K∪{u+L,u+L+1}; the edge ratio in the two-product Plücker identity is exactly 1/L². For four replacements start from columns s+(0,…,11), s∈{0,12,48}, and move s+4,…,s+7 together by L∈{16,32,64,128}, using rows 0,…,11. Compute the target determinant directly through ⌊D/2⌋ rather than constructing all replacement minors.",
    "progress_signal": "A sign change must occur in a monomial coefficient of the sorted-column target itself. Neither a small edge ratio nor a negative coefficient of a subtracted product is a certificate."
  }
]
