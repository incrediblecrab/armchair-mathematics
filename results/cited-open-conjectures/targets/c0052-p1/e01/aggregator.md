[
  {
    "idea": "Search two independent multiplicity blocks M(p,q), with N=p+q even, N≥8, and i=N/2−4. Include odd as well as even block sizes.",
    "why": "Only two block insertions are needed. The slice fixes ee=N−7, leaving eight vertices of the other two types. Degree four is the first degree where gamma-positivity permits nonreal zeros.",
    "compute": "Track triples (ee,oe,odd), starting at (1,0,0). For a block of r new maximal labels, the vertex-weight substitution is X_j=x_j+sX_kX_l for {j,k,l}={1,2,3}, extracting [s^r]. Its exact transition from a to b, with sum(b)=sum(a)+r, uses h_j=(a_j+r−b_j)/2; reject negative or nonintegral h_j. The weight is the 3×3 determinant with diagonal P_j=binom(b_j+h_j,h_j) and off-diagonal entries −Q_j in column j, where Q_j=binom(b_j+h_j−1,h_j−1), zero for h_j=0. Keep only b_2+b_3≤8: this sum increases by 2h_1, so at most 45 states survive per block.",
    "progress_signal": "Read A,B,C at b=(N−7,2j,8−2j) for j=0,1,2. The slice is A+Bt+Ct²+Bt³+At⁴; by gamma-positivity it has a nonreal zero exactly when Δ=B²−4A(C−2A)<0. Report p,q,i,A,B,C,Δ. The benchmark M(4,4), i=0 gives (1,150,522) and Δ=20420, not a counterexample."
  },
  {
    "idea": "Insert a singleton between two long blocks: M(p,1,q), with p+q odd, N=p+q+1≥8, and i=N/2−4. Test both parity orders.",
    "why": "The middle label can attach to either level parity before the last block is inserted. This changes the coefficient distribution at the cost of just one extra transition and covers the proposed (2a,1,2b+1), (2n+1,1,4n), and (r,1,r+1) searches.",
    "compute": "Apply the bounded transfer above with block sizes p,1,q. For an all-parameter test along a proposed ray, delete all even-level leaves. The core retains at most four even-level and eight odd-level vertices: the sum of ceil(outdegree/2) over even-level vertices is four. At an odd-level parent, h retained children of a given allowed label leave h+1 gaps for leaves of that label. Projecting each parent's restored degree onto its parity gives denominator factors 1±x for each outer label, with total pole order at most 8+3=11 per label. Thus, on fixed parities, A,B,C have degree at most ten in each outer multiplicity once it exceeds the maximum core label count of eleven.",
    "progress_signal": "A negative integer Δ with p,q,A,B,C certifies failure. On a linear ray, interpolate the degree-at-most-20 coefficient polynomials from 21 exact tail values per parity, isolate the real roots of Δ by Sturm's method, and check the finite prefix separately. The same tail test covers two-block rays such as (n,n) and (2n,4n)."
  },
  {
    "idea": "Search many short blocks: r doubleton labels and 2s singleton labels, in both proposed run orders, with i=r+s−4≥0.",
    "why": "Unlike the long-block searches, this varies the number of labels without increasing the matrix dimension. Equal and distinct pairs weight attachments to different parents differently.",
    "compute": "With x,y,z marking ee,oe,odd, set D=yz∂x+xz∂y+xy∂z and H=x(y²+z²)∂x+y(x²+z²)∂y+z(x²+y²)∂z. A singleton pair acts by D²; a doubleton acts by B=(D²+H)/2, correcting the double count at distinct old parents. Write x=1+X. Both pair operators preserve the truncation to X^k y^(2u) z^(2v) with k+u+v≤4. Apply the two 35×35 matrix powers B^r and (D²)^s to 1+X in each order by repeated squaring.",
    "progress_signal": "Read A,B,C from X^0 y^(2j) z^(8−2j), j=0,1,2. A negative Δ certifies the specified run order and parameters; a nonnegative value excludes only that slice."
  },
  {
    "idea": "Exclude the all-distinct family M=(1,…,1) for every size and slice rather than searching it.",
    "why": "Unique maximal-leaf insertion gives a stability-preserving recurrence, so the exclusion does not depend on a numerical cutoff.",
    "compute": "Put (X,Y,Z)=(x²,y²,z²), L=∂X+∂Y+∂Z, and write D^(2m)x=xE_m and D^(2m+1)x=yzO_m. Then E_0=1, O_m=E_m+2XLE_m, and E_(m+1)=(Y+Z)O_m+2YZLO_m. For stable P in the upper half-planes, Im(LP/P)≤0. Dividing the two updates by XP and YZP respectively gives 2LP/P plus 1/X or 1/Y+1/Z, each with strictly negative imaginary part. Thus both updates preserve stability.",
    "progress_signal": "The requested slice is [X^i]E_m(X,t,1) or [X^i]O_m(X,t,1). Differentiation and real specialization preserve stability or give zero, proving every nonzero slice real-rooted."
  },
  {
    "idea": "Exclude the one-label family M={1^N} for every slice, including the proposed N=6k subfamily.",
    "why": "An exact plane-tree coefficient formula reduces all slices to one Chebyshev polynomial per size; separate Sturm searches in k are unnecessary.",
    "compute": "Write N=2m+e, e∈{0,1}, d=m−i. Set H(z)=Σ h_j z^j for 0≤j≤m, with h_j=N(m+j+e−1)!/((m−j)!(2j+e)!). The slice is binom(m+i,2i+1−e)[u^d]H(u)H(tu)/N. The identity (−1)^m x^e H(−x²)=2T_N(x/2) places all zeros of H on the negative real axis.",
    "progress_signal": "For Im(t)>0, the zeros of Q(w)=w^(2m)H(1/w)H(t/w) are negative real or strictly below the real axis. Their convex hull excludes zero. By Gauss–Lucas, Q^(2m−d)(0)/(2m−d)! = [u^d]H(u)H(tu) cannot vanish. Real coefficients then exclude lower-half-plane zeros as well."
  }
]
