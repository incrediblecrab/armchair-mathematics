[
  {
    "idea": "1. Test the four-shift A6 family M=p18^r p38^s p58^t p35 in the nonagon seed (a,b,c,d,e,f)=(p02,p24,p46,p06,p04,p07).",
    "why": "This has the lowest cost per coefficient: four products of six binomial coefficients, independent of all three powers. All six coordinate directions can be tested. The spokes and p35 are noncrossing, so M is a single monomial in a comparison seed.",
    "compute": "For numerator exponent z=(A,B,C,D,E,F), put m=r+s, N=m+t, h=A+B+C+E-m, L=m+C-F. Define G(z)=bin(t,h-L)bin(h,C)bin(N-F,D-N+h)bin(r,F-C-B)bin(s,L-A)bin(A+B,A), using zero for invalid coordinates or binomials. The numerator coefficient S(z) is the sum of G(z-exp(w)) for w in {ac,ce,bd,be}. The Laurent denominator is (adef)^r(bdef)^s(cdf)^t bce.",
    "progress_signal": "Report explicit powers, direction and exponents where S(z)^2<S(z-e_j)S(z+e_j), or a middle entry strictly below two flanking entries on the same slice. Subtract the denominator exponent vector and retain internal zeros. Either witness contrasts with the containing seed; no failure is asserted here."
  },
  {
    "idea": "2. Test the five-entry A7 slices of M=p14 p46 p69 p19 p16^m in the decagon seed (x,y,z,w,t,u,v)=(p03,p35,p58,p08,p05,p02,p57).",
    "why": "An entire candidate slice costs at most 144 companion-term contributions, even for large m. Five entries suffice to decide both properties, not just detect a local log-concavity defect.",
    "compute": "Put h=(1+x)/u, k=(1+z)/v, D=xz+yw and A=(y+h(x+t))(w+k(z+t))(D+t(z+yk))(D+t(x+wh)). Multiplying M by S=x^(m+2)y²z^(m+2)w²t^(m+2) gives A[xz+(w+tk)(y+th)]^m. Fix exponents (I,J,Z,W,-H,-K) on (x,y,z,w,u,v). For each term λ x^a y^b z^c w^d t^e h^f k^g of A, put i=K-g, j=H-f. If s=W-d+i=J-b+j, add λ bin(m,s)bin(s,i)bin(s,j)bin(H,I-a-m+s)bin(K,Z-c-m+s) to entry e+i+j.",
    "progress_signal": "Read entries H+K-2 through H+K+2, including zeros. A negative adjacent determinant or strict valley gives a certificate at Laurent t-exponents shifted by -(m+2). Adjoining p13,p68 to the five factors gives the comparison seed."
  },
  {
    "idea": "3. Merge the rotated-nonagon proposals into one A6 cyclic-count test. Use x=(p03,p36,p60), y=(p02,p35,p68) and M=p14^A p47^B p71^C p46^(2L-u) p70^(2L-v).",
    "why": "One double sum tests the underlying obstruction before choosing the potentially large ear powers. Any strict log-concavity defect in that count provably survives at a finite, computable L.",
    "compute": "For fixed u,v, compute S(q)=Σ_{i,j} bin(A,i)bin(B,u-i)bin(u-i,v-j)bin(C,j)bin(A-i+j,q-i), with 0≤i≤min(A,u), 0≤j≤min(C,v). Choose center h and 2L≥max(u,v). Fix x-exponents (-A+u-v,L-B+v-h,L-C+h-u) and y1,y2 exponents -2L, indexing triples from 0. The coefficient at y0 exponent -q is T(q)=S(q)bin(2L,L+q-h)^2.",
    "progress_signal": "If S(h)^2<S(h-1)S(h+1), double L until (L+1)^4 S(h)^2<L^4 S(h-1)S(h+1). That integer inequality certifies failure in the actual slice. For unimodality test T itself for a strict valley. The one-vertex rotation contains M."
  },
  {
    "idea": "4. Start with r=2 in the A6 family M=p15^m(p17 p35)^r, using (a,b,c,d,e,f)=(p02,p24,p04,p46,p68,p48).",
    "why": "The proposed d-slices have exactly three positive entries at r=2. Their coefficients can be evaluated for arbitrary m by expanding one fixed polynomial just once.",
    "compute": "Use P=afd+(b+c)d+c(b+c)(e+f), U=af(d+f)+(b+c)(d+f)+c(b+c)e, V=f(a+c)d+bd+cb(e+f). Expand (UV)^2 and convolve with coefficients of P^m. At exponent (A,B,C,D,E,F), set k=A+B+C-m, j=m-A-k. The P^m coefficient is Mult(m;A,j,k)bin(m-A,B)bin(k,E) if D=m-k and F=A+k-E, and zero otherwise. For any w in the support of P^m, read H_i at w+(0,2,2,2+i,0,2) for i=0,1,2.",
    "progress_signal": "H_1²<H_0H_2 disproves log-concavity; H_1<min(H_0,H_2) disproves unimodality. Divide the numerator by (acdf)^m(acef)^2(bcdf)^2 to report Laurent exponents. The three target diagonals extend to a comparison triangulation."
  },
  {
    "idea": "5. Merge the A5 alternating-path interval and mutation proposals. In Q: 1→2←3→4←5 use the compatible intervals [1,4], [2,5], [1,5] with powers a,b,c, allowing c=0.",
    "why": "One four-marker polynomial covers both the two-interval and three-interval searches. Reflection reduces the work to direction 2, and fixed small sink counts allow exact tests along unbounded multiplicity rays.",
    "compute": "For endpoint indicators (λ,ρ)=(1,0),(0,1),(1,1), form Pλρ=(1+s(1+z)^λ)(1+t(1+w)^ρ)+stzw(1+z)^λ(1+w)^ρ. With N=a+b+c, [s^i t^j w^k z^q]P10^a P01^b P11^c is the Laurent coefficient at (b-i,q-N,N-i-j,k-N,a-j). Expand in powers of Pλρ-1: only terms of combined order ≤i+j contribute, regardless of a,b,c.",
    "progress_signal": "At fixed i,j,k, compute the whole q-row or its exact polynomial determinants on an integer ray. A negative determinant or strict valley at an explicit parameter suffices. For c=0, i=j=k=1 gives the check row (b(a+b),ab+a+b,a), not a violation."
  },
  {
    "idea": "6. Merge the two rotated A5 octagon triangle searches. Use M=p13^r p16^s p36^t and (a,b,c,d,e)=(p02,p24,p25,p05,p57).",
    "why": "Rotation by six vertices gives the other proposed octagon seed and target triangle. Only two directions can have nonsingleton slices, making this a low-cost complete scan for each power triple.",
    "compute": "The numerator is [a(1+c)+b(c+d)]^r [ae+(c+d)(1+d)]^s [bde+(1+c)(ae+c(1+d))]^t. Fix a,b,e exponents A,B,E; require E=A+B-r. Choose i copies of a(1+c) and j copies of ae in the first two powers. In the last power the three block counts must be k=B-r+i, l=A-i-j, m=t-k-l. Add bin(r,i)bin(s,j)Mult(t;k,l,m) times c^m d^k(1+c)^(i+t-k)(c+d)^(r-i+s-j)(1+d)^(s-j+m) to the bivariate row table.",
    "progress_signal": "Test every row and column of the table, retaining gaps. Translate a witness by subtracting (r+s,r+t,r+t,s+t,s+t). The target triangle is in the comparison seed, so no second polynomial expansion is needed."
  },
  {
    "idea": "7. Merge the A7 decagon searches in the seed (a,b,c,z,d,e,f)=(p02,p24,p04,p05,p57,p79,p59). Use powers of the sides 13,36,68,18 of the quadrilateral (1,3,6,8), plus either diagonal 16 or 38, never both.",
    "why": "This includes the two-arc, three-arc and five-factor proposals without repeating their searches. The only possible failing direction is z. Fixing the six other exponents determines the number K of second Ptolemy terms, not their allocation among powered arcs.",
    "compute": "Put U1=1, U3=(a+c)/b, V1=(a+z(b+c))/(ac), V3=(a+c+bz)/(bc). Obtain U6,U8,V6,V8 by replacing (a,b,c) with (d,e,f) in the corresponding expressions. For i in {1,3}, j in {6,8}, use z p_ij=Ui Uj+Vi Vj; also p13=(1+U3)/a and p68=(1+U8)/d. If p13 has power l and the fixed left exponent sum is T, then K=-T-l. Enumerate only allocations of K second terms, multiplying the separately extracted left and right polynomials in z.",
    "progress_signal": "Start with K=1,2 and unequal powers. If D is the total power of cross-arcs, the entire Laurent slice lies at exponents -D through 2K-D. Test the summed entries, not the conditional products, against the quadrilateral's containing triangulation."
  },
  {
    "idea": "8. Keep the other A7 decagon seed for the same three arcs: M=p16^r p36^m p18^l in (a,b,c,d,x,s,t)=(p02,p25,p57,p07,p05,p24,p79).",
    "why": "Unlike the preceding seed, this one gives a bounded-degree polynomial test in r after fixing how many factors do not supply ac. The two proposals for this seed are one search; retaining arbitrary s,t exponents covers the restricted slice as well.",
    "compute": "The numerator is [ac+(b+x)(d+x)]^r [(1+b)(ac+b(d+x))+csx]^m [(1+d)(ac+d(b+x))+atx]^l. Fix s,t exponents S,T, select those exceptional terms, and set m'=m-S, l'=l-T. Fix a,c exponents A,C with g=A-T=C-S. Exactly h=r+m'+l'-g remaining factors choose the alternative to ac. Enumerate allocations i+j+k=h among the three powers with weights bin(r,i)bin(m',j)bin(l',k); extract the fixed b,d exponents while retaining x.",
    "progress_signal": "Hold h,m,l,S,T and the b,d exponents fixed, setting g=r+m'+l'-h. Each slice entry is then an explicit polynomial in r with bounded x-range. Report an integer r giving a strict defect, translating by the denominator (acx)^r(bcsx)^m(adtx)^l."
  },
  {
    "idea": "9. Combine the A7 alternating-path character searches by conditioning on sink 4. Use [1,7] together with either pair ([1,5],[3,7]) or ([2,5],[3,6]); allow zero full-interval power to include the two-variable mutation search.",
    "why": "Each listed triple is compatible. The same extraction handles both, but their different endpoints change which outer sink constraints apply. Small occupancy at sink 4 keeps the central slice short even when interval powers are large.",
    "compute": "For each interval enumerate successor-closed subsets with indicator vector e. Mark e2,e4,e6 and K=e1+e3, q=e3+e5, R=e5+e7. Raise each marker polynomial to its interval power and extract at fixed e2,e4,e6,K,R. For e4=H, first distribute H selected copies among interval types with binomial weights, then multiply their separate left- and right-arm counts. Read q=0,…,2H. For total dimension vector d, the varying Laurent exponent is q-d4; all exponents follow from α_i=-d_i+Σ_{i→j}(d_j-e_j)+Σ_{j→i}e_j.",
    "progress_signal": "Test the exact mixture at H=1,2 before increasing H. A negative determinant or strict valley contrasts with the common cluster. The same table tests directions 2 and 6 by varying K or R instead."
  },
  {
    "idea": "10. Test the A9 rotated dodecagon triangle M=∏p(4i+1,4i+5)^m_i, with vertices modulo 12 and i modulo 3.",
    "why": "It shares the A6 cyclic polynomial but is not a duplicate: here a whole common shift of its three degrees can contribute to one Laurent coefficient. It costs an additional fiber sum, and only the three v-directions need testing.",
    "compute": "Use x_i=p(4i,4i+4), u_i=p(4i,4i+2), v_i=p(4i,4i+3). Precompute H(d)=[z^d]∏(1+z_i+z_i z_(i+1))^m_i. At x,u,v exponents a_i,-s_i,b_i, the coefficient is Σ_d H(d)∏bin(d_i,s_i)bin(s_i,b_i+d_i), over 0≤d_i≤m_i+m_(i-1) with d_(i-2)-d_(i-1)=a_i+m_i-s_i. Choosing d0 determines the other two degrees.",
    "progress_signal": "Vary one b_i after summing the fiber. The unit-power case with all a_i=0, s_i=1 and b1=b2=-1 gives (8,12,4), a check on the collision count, not a counterexample. A strict defect for unequal powers compares directly with the rotated seed."
  },
  {
    "idea": "11. Use the odd-rank zigzag strip pair to vary rank rather than only powers. Take n=2m+1≥7 in the polygon L,U0,…,Um,R,Vm,…,V0 and M=p(L,Vm)^r p(U0,R)^s.",
    "why": "The strips occupy tiles [1,n-1] and [2,n]. Their opposite endpoint restrictions give a genuine matching obstruction, and repeated interior blocks can be tested cheaply at large rank. The rank-five specialization is already covered by the interval search.",
    "compute": "Use x_(2i+1)=p(Ui,Vi), x_(2i+2)=p(U_(i+1),Vi) where defined. Put D=(r,r+s,…,r+s,s). For a candidate exponent vector α, try h1=0,…,r with h0=0 and recover h_(i+1)=α_i+D_i-h_(i-1); require 0≤h_i≤D_i and h_(n+1)=0. Given heights h, propagate counts of first-strip selections v→u at tile i with weight bin(r-v,u)bin(s-h_(i-1)+v,h_i-u), requiring u=h1 at tile 1 and u=0 at tile n. Sum over admissible heights.",
    "progress_signal": "Start with r=1 and an even varying coordinate so the transfer matrices have size at most two. The endpoint obstruction alone does not count: report actual Laurent coefficients on both sides of a strict defect. The two target diagonals are noncrossing."
  },
  {
    "idea": "12. Test the A7 central-triangle fiber for M=p26^r p29^s p69^t p25^d in x=(p13,p03,p04,p48,p58,p57,p08).",
    "why": "Four independent powers offer a different way to vary the weights of colliding terms. This ranks later because it requires both constrained path counts and a kernel sum, although only directions 2 and 5 can fail.",
    "compute": "Use arrows 1→2,3→2,3→4,4→7,7→3,5→4,5→6 and B_ij=1 on arrows. On paths (1,2,3,4,5,6), (1,2,3,7), (6,5,4,7), (1,2,3,4), enumerate binary vectors ε zero off-path with ε_i≥ε_j on path arrows i→j. Let K(v) be [y^v] of the product of their enumerators to powers r,s,t,d. Set g=(-r-s-d,r+s+d,-r-d,r,-r-t,0,-s), w=(-1,0,1,1,0,-1,1). At g+Bv0+q e_j the coefficient is Σ_h K(v0+h w+q u_j), with u2=-e1, u5=e6; the path support bounds the sum.",
    "progress_signal": "Compare consecutive fiber sums, retaining zero entries; a defect in K before summing is insufficient. Report v0, the powers and the resulting Laurent exponents and coefficients. All four arcs lie in a common triangulation for the monomial comparison."
  }
]
