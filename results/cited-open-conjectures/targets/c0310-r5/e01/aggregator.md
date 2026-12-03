[
  {
    "idea": "Start with arithmetic-progression minors: I=(ui), J=(s+vj) for 0<=i,j<r. Use (u,v)=(1,1) and (1,2) first; reserve (3,3) for the parity test.",
    "why": "One condensation table tests many ranks and shifts in O(r^2) truncated-series operations. For (1,2), the two terms subtracted when growing rank h to h+1 have constant-term ratio (s+1)/(s+2h+1), so large shifts target strong cancellation. For equal odd strides, odd s and r=2 mod 4 give a negative top gamma coefficient, which motivates testing the ordinary central coefficient but does not determine its sign.",
    "compute": "Throughout, set m_n(t)=P_{n+1,1}(1,t)=product_{h=1}^n(h+(n+1-h)t), with m_0=1. For a minor of degree D=sum(I)+sum(J), its t^k coefficient is exactly its a^(D-k)b^k coefficient; symmetry permits stopping at floor(D/2). Write H_h(s)=det[m_{s+ui+vj}] for 0<=i,j<h. Seed H_0(s)=1, H_1(s)=m_s. Compute H_{h+1}(s)=(H_h(s)H_h(s+u+v)-H_h(s+u)H_h(s+v))/H_{h-1}(s+u+v) modulo t^(k+1) over Q. Divisors have positive factorial-minor constant terms: for u=1 these are Vandermonde determinants after column factoring; for u=v they are Gram determinants under x^s exp(-x) dx.",
    "progress_signal": "First test k=r-1 for leading solid minors and low k for widely shifted alternate columns. For the parity test use k=D/2. Report (u,v,r,s,k) and the negative integer [t^k]H_r(s), not the gamma coefficient."
  },
  {
    "idea": "Batch the compact deletion families by complementary minors of one inverse, rather than running separate searches for each middle hole, shift, or pair of gaps.",
    "why": "One factorization tests every one-sided hole and every pair of distinct interior row and column holes. It also handles the two-adjacent-column deletion with a 2-by-2 inverse minor. This gives broad coverage per factorization without mistaking a negative continued-fraction weight or cofactor ratio for a witness.",
    "compute": "Let U={0,...,L}, A=[m_{s+i+j}] on U, and delete row positions P and column positions Q. For single deletions take L=r, P={p}, Q={q}, 1<=p<q<=r; q=r covers one-sided holes by transposition and shifting. For the double middle hole take even r, L=r+1, s=0, P={r,r+1}, Q={r/2,r/2+1}. Compute det(A) and A^(-1) modulo t^(k+1). The actual minor is M=(-1)^(sum(P)+sum(Q)) det(A) det(A^(-1)[Q,P]), with I=U minus P and J=s+(U minus Q). All leading pivots are units because the order-h leading determinant at t=0 is product_{j=0}^{h-1} j!(s+j)!.",
    "progress_signal": "Scan low degrees for all holes together. For unshifted one-sided holes also target k=r(r-1)/2-1, where the Narayana control vanishes, and k=D/2 when p=r-2, where the top gamma term is negative. A certificate is (L,s,P,Q,k,[t^k]M) with a negative final entry. The smallest one-hole control is 4+19t+19t^2+4t^3, not a witness."
  },
  {
    "idea": "Sweep a distant last column with an optional last-row gap: I=(0,...,r-2,r-1+e), J=(0,...,r-2,r-1+g), e in {0,1}, g>=2.",
    "why": "Only one column changes with g. For e=0 the Narayana control vanishes just below degree T=r(r-1)/2; for e=1 a Dyck-path contribution can have a negative coefficient even though the full minor is positive at that coefficient. Both leads can be tested without computing paths.",
    "compute": "Cache the signed last-column cofactors C_i from the fixed columns 0,...,r-2, indexed by i in I. Compute c=[t^k]sum_{i in I} C_i m_{i+r-1+g} modulo t^(k+1). For long gap sweeps share the products F_0(z)=1, F_{n+1}(z)=(n+1+z)F_n(z) truncated through z^k; then m_n(t)=(1-t)^n F_n((n+1)t/(1-t)).",
    "progress_signal": "Prioritize k=T-1 for e=0 and scan low degrees first for e=1. A negative c certifies (r,e,g,a^(D-k)b^k,c), where D=r(r-1)+e+g. A negative coefficient in only one path contribution does not count."
  },
  {
    "idea": "Sweep two displaced rows: I=(0,...,r-3,m+r-2,m+r-1), J=(2,...,r+1), with r>=3 and m>=4.",
    "why": "This has a specific low-cost target: a two-row production-matrix factor has linear coefficient divided by constant term equal to (4-m)2^(m-1)-2. Its negativity motivates starting at k=1, but other summands can offset it.",
    "compute": "Expand the full determinant along its last two rows. Cache the signed complementary cofactors for each column pair, independent of m. For each new m, only the r+1 moments m_{m+r}(t),...,m_{m+2r}(t) change. Form the moving 2-by-2 determinants and accumulate their signed cofactor sum modulo t^(k+1).",
    "progress_signal": "Test k=1 across gaps before increasing truncation depth. Report (r,m,k,c) only if the full sum has c=[t^k]<0; the certified monomial is a^(r(r+1)+2m-k)b^k."
  }
]
