[
  {
    "idea": "A low-rank counterexample may require gaps between column indices rather than a leading or shifted principal minor.",
    "why": "Consecutive rows suffice for this search without sacrificing generality. In the Schur-alternant formula for an arbitrary minor, the Littlewood–Richardson rule expands the product of the two Schur factors as a nonnegative integer combination of single Schur factors. Thus a negative coefficient forces one in a minor of the same rank with consecutive rows.",
    "compute": "Set c_n(t)=P_{n+1,1}(1,t)=product_{h=1}^n(h+(n+1-h)t). For r=2,...,5, take I=(0,...,r-1) and every r-element J in {0,...,16}. Compute these 9,384 polynomial determinants by last-row expansion, caching each smaller column subset. For S=sum(I)+sum(J), symmetry makes it enough to inspect [t^k] through floor(S/2).",
    "progress_signal": "Report I,J,k and the exact negative integer: by homogeneity it is the coefficient of a^(S-k)b^k. A clean scan also excludes arbitrary rank-r minors with max(I)+max(J) <= 16+r-1, since no column index in their Schur expansion exceeds max(I)+max(J)-(r-1)."
  },
  {
    "idea": "A high-rank solid minor may fail within eight powers of a parameter axis.",
    "why": "At b=0 the entries c_n(0)=n! give strictly positive determinants, but that does not settle even the first mixed coefficient. Keeping only eight powers of b lets the search reach substantially higher ranks than full polynomial expansion.",
    "compute": "Write H(r,s)=det[c_{s+i+j}(t)] for 0<=i,j<r. Test r=6,...,40 and s=0,...,16 modulo t^9. Start with H(0,s)=1 and H(1,s)=c_s(t); use H(r+1,s)H(r-1,s+2)=H(r,s)H(r,s+2)-H(r,s+1)^2. Division in the truncated rational series ring is exact because H(r,s) at t=0 equals product_{j=0}^{r-1} j!(s+j)!.",
    "progress_signal": "A negative [t^k]H(r,s) gives I=(0,...,r-1), J=(s,...,s+r-1) and the monomial a^(r(s+r-1)-k)b^k. If none occurs, symmetry excludes both eight-term mixed-coefficient edges throughout this range, not the interior."
  },
  {
    "idea": "The central coefficient may fail in odd shifts of paired even/odd index sets, where one contribution to that coefficient is provably negative.",
    "why": "Take I={2di,2di+1: 0<=i<m}, J=I+s, with m and s odd. Write the minor as sum_l g_l u^(S-2l)v^l, where u=a+b, v=ab and S=sum(I)+sum(J). At formal (u,v)=(0,1), odd moments vanish. Grouping each list by parity of its offset leaves two zero diagonal blocks and identical off-diagonal blocks B_ij=((2d(i+j)+s)!!)^2. Hence g_(S/2)=-det(B)^2. This term contributes only to the central monomial; its sign alone is not a counterexample.",
    "compute": "Test m in {3,5,7}, d in {2,3}, s in {1,3}. Compute the determinant at u=1,v=z: pair h with H=n+1-h in (8.4), replacing their factors by hH+(h-H)^2 z and any unpaired middle factor by h. The coefficients of the resulting determinant are exactly the g_l.",
    "progress_signal": "Compute C=sum_l g_l binom(S-2l,S/2-l). Only C<0 certifies failure, at a^(S/2)b^(S/2). As a check against mistaking a basis change for a witness, m=s=1 gives 2u^4+4u^2v-v^2 but C=19."
  }
]
