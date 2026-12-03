[
  {
    "idea": "A6 nonagon: search the cyclic triangle p14^r p47^s p17^t first, using p46 and p70 to lift a defect. This merges the rotated-triangle, matching, and Ptolemy proposals.",
    "why": "One cheap integer test can produce an explicit witness without searching over seeds, Laurent exponents, or padding powers. All five diagonals belong to one triangulation, where the monomial has both properties.",
    "compute": "In seed (A,B,C,X,Y,Z)=(03,36,06,02,35,68), fix j,k and compute D_i=[u^i v^j w^k](1+u+uv)^r(1+v+vw)^s(1+w+wu)^t. Explicitly, D_i=Σ_{m,l} bin(s,m)bin(r,j-m)bin(m,k-l)bin(t,l)bin(r-j+m+l,i-j+m), at most (j+1)(k+1) terms. Throughout, bin(n,k)=0 unless 0≤k≤n. For center h, multiply the monomial by p46^(2L-j)p70^(2L-k), with 2L≥max(j,k). At fixed (A,B,C,Y,Z) exponents (j-k-r,k-h-s+L,h-j-t+L,-2L,-2L), the coefficient at X exponent -i is exactly a_i=D_i bin(2L,L+i-h)^2.",
    "progress_signal": "If D_h²<D_(h-1)D_(h+1), double L until (L+1)^4 D_h²<L^4 D_(h-1)D_(h+1); that L and those exponents certify seed-dependent log-concavity. A strict valley in D also survives sufficiently large L, since the binomial weights divided by their central value tend to 1 at each fixed index. Here and below, a unimodality certificate requires a valley a_v<min(a_u,a_w), u<v<w, retaining missing entries as zeros; a negative log-concavity determinant alone is not that certificate."
  },
  {
    "idea": "A7 decagon: test p16^N p13 p36 p68 p18 against the one-vertex rotation of T=(a,b,c,d,h,e,f)=(02,25,57,07,05,24,79).",
    "why": "Every slice has at most five consecutive positions to inspect, independently of N. The rotated seed contains all five factors. The two fixed-side-factor proposals are the same experiment.",
    "compute": "Put K=ac+bd, F=(h+b)(h+d)+ac, U=e(h+b)+a(1+b), V=(1+b)(bh+K)+ceh. Let W=UVU'V', where prime exchanges a↔c, b↔d, e↔f. Clearing the monomial denominator (abcdhef)^2(ach)^N gives WF^N. In F^N the coefficient at a^k c^k b^i d^j h^(2N-2k-i-j) is bin(N,k)bin(N-k,i)bin(N-k,j), and all other coefficients vanish. Convolve with W once per requested exponent. Only b,d,h directions need testing.",
    "progress_signal": "If the fixed exponents in the cleared polynomial sum to S, inspect exactly q=2N+6-S through 2N+10-S, including zeros. A negative determinant or strict valley gives a certificate after subtracting the clearing exponents. Bounded binomial-index shifts also permit exact sign tests along large-N rays."
  },
  {
    "idea": "A7 mutation family: start with the directed path, obtain x by mutations (3,5), then obtain y from x by (2,6,3,5,4,1,7). Test M=∏y_i^r_i, starting with r7=1.",
    "why": "With r7=1 each Laurent coefficient is a sum of only two binomial products, while the other six multiplicities remain free. Only directions 2,4,6 can have nonsingleton slices.",
    "compute": "For x-exponent α put A=-α2, B=-α6, U=α3+r3, V=α5+r5, I=A+B-U-V-r4-α4, K=α1+r1-U, L=A-r2-r4-I+K, H=B-r6-K. The coefficient is zero unless α7=r4-r7-α1+U+V. Otherwise it is bin(A,U)bin(B,V) times Σ_{t=0}^{r7} bin(r7,t)bin(r1+t,I)bin(r4+I,K+t)bin(r3,L+t)bin(r5,H-t).",
    "progress_signal": "Evaluate three neighboring coefficients in a permitted direction, prioritizing centers where both t terms contribute but in different proportions at the neighbors. A failing inequality contrasts with the singleton expansion in y; increasing r7 extends the same exact test."
  },
  {
    "idea": "A7 separator: test p18^r p16^s p36^t in (a,b,c,d,e,f,h)=(02,24,04,57,79,59,05). Include s=0 to absorb the two-diagonal proposal.",
    "why": "Only h can have nonsingleton slices. Fixing the six other exponents reduces arbitrary powers to a bounded calculation at fixed crossing count K, without enumerating the full Laurent expansion.",
    "compute": "For off-h exponents (A,B,C,D,E,F), require K=-(A+B+C)=-(D+E+F) in [0,N], N=r+s+t. Set P=(1,(1+a)/b), P'=(1+h(1+b)/a,(1+a)/b+h), indexed by 1,3. Define R,R' by replacing a,b with d,e and indexing by 6,8. The slice entry at h exponent q is [z^K a^A b^B d^D e^E h^(q+N)] ∏(P_i R_j+z P'_i R'_j)^n, for (i,j,n)=(1,8,r),(1,6,s),(3,6,t). The marker z retains exactly the information needed to set c=f=1. Expand first in z: only splits of K are needed, and remaining powers of 1+a or 1+d require single binomial lookups.",
    "progress_signal": "Test -N≤q≤2K-N. Start with small K and unequal powers; at fixed K and offsets the coefficients at fixed q+N are eventually polynomial in the powers. A failing slice contrasts with any triangulation containing the three noncrossing diagonals."
  },
  {
    "idea": "A7 nested pair: test p17^a p35^b in (u1,u2,u3,u4,x,y,z)=(02,24,46,68,29,49,69), starting at the penultimate y-slice index.",
    "why": "One boundary determinant costs only six summands across all three coefficients, even when both powers are large. The two arcs are compatible, and homogeneity rules out all four u directions.",
    "compute": "Clear (u1u4)^a(u2u3)^b and fix nonnegative u exponents k1+k2+k3+k4=a+b. Put m=a-k1-k4; discard m<0. At (x,y,z) exponents (P,-m-s,R), divide out the common positive factor a!/(k1!k4!m!). The remaining coefficient is bin(b,s) Σ_{j=0}^{b-s} bin(b-s,j)bin(m+s,k2-j)bin(a-k1,P+k1+k2-s-j)bin(a-k4,R+k4+m-k2+j).",
    "progress_signal": "For b≥2 test s=b-1 first: the entries at b-2,b-1,b have at most 3,2,1 summands. If this boundary test passes, the same formula covers every x,y,z slice by varying P,s,R separately."
  },
  {
    "idea": "A5 octagon: test the triangle p14^r p47^s p17^t in (A,B,C,X,Y)=(03,36,06,02,35). Merge the three snake, numerator, and Ptolemy versions.",
    "why": "This is the lowest-rank cyclic-overlap candidate. Fixing the X,Y exponents forces the C exponent, so a bivariate coefficient table covers every potentially failing slice.",
    "compute": "At X^-h Y^-k the C exponent must be h-k-t. The exact remaining Laurent polynomial in A,B is A^(-r-t)B^(-s)(1+A)^h(1+B)^k times Σ_{i,j} bin(r,i)bin(i,j)bin(s,k-j)bin(t,h-i) A^j B^(-i)(A+B)^(k-j+t-h+i). Sum only valid choices, so i≤h and j≤k. This follows by counting which p14 factors supply (1+A)/X and which of those also supply (1+B)/Y.",
    "progress_signal": "Test rows and columns, not diagonals, of the resulting table. Small fixed h,k permit large unequal r,s,t without expanding the original powers. A failure contrasts with the seed (14,47,17,13,46)."
  },
  {
    "idea": "A9 dodecagon: reuse the cyclic counts from the A6 search, but test diagonal fibers rather than coordinate fibers. Take M=p15^m0 p59^m1 p91^m2.",
    "why": "The longer arms change which entries of the same three-variable table are compared. A passing A6 coordinate test does not exclude a defect along (1,1,1), and an arm exponent can isolate that diagonal without averaging.",
    "compute": "Use C_i=(4i,4i+4), D_i=(4i,4i+3), L_i=(4i,4i+2), cyclically modulo 12. Let W(u)=[z^u]∏(1+z_i+z_i z_(i+1))^m_i. Set d0=0, u_i=t+d_i, and choose v_i≥0. Fix C_i exponents -m_i+v_i+d_(i+1)-d_(i-1), L_i exponents -v_i, and D1,D2 exponents s1,s2. At D0 exponent s0=q the coefficient is Σ_t W(u)∏bin(u_i,v_i)bin(v_i,u_i+s_i), with 0≤u_i≤m_i+m_(i-1).",
    "progress_signal": "Start with v0=0, which forces t=-q: each entry then needs just one W lookup and binomial weights. Test the weighted entries themselves against the monomial in a seed containing triangle (1,5,9). Only if the isolated tests pass is it worth scanning the more expensive mixed fibers."
  },
  {
    "idea": "A6 shared-coordinate mutation test: from the directed path obtain x=(a,b,c,d,e,f) by (2,4) and y by (1,2,3,4,5,6,2,4,3). Test y2^r y3^s y6^t, starting with t=2.",
    "why": "The targeted c-slice then has only three possible entries. A single exceptional numerator term distinguishes them, making this cheaper than a general six-dimensional expansion.",
    "compute": "Clear a^t b^(r+s)c^(r+s+t)d^r e^(s+t)f^t to get P^r Q^s R^t, where P=b(c+e)+d(a+c), Q=bef+(a+c)(c+df), R=ef(b+c)+a(c+df+ce). Only ace has degree three in a,b,c,d,e; every other term has degree two. Fix cleared exponents (A,B,D,E,F) off c. For L=0,…,t take c exponent 2(r+s+t)+L-A-B-D-E. Its entry is bin(t,L)[a^(A-L)b^B d^D e^(E-L)f^F]P^r Q^s(R-ace)^(t-L) evaluated with c=1 before extraction.",
    "progress_signal": "For t=2 compare the middle entry squared with the product of the endpoints, and separately with their minimum for a strict valley. Subtract the clearing exponents to report the witness in x; the same monomial is a singleton in y."
  },
  {
    "idea": "A7 flipped central diagonal: in the same T=(02,25,57,07,05,24,79) as the five-entry search, test p36^r p18^s p38^t. This is a different monomial family, not another expansion of p16^N.",
    "why": "A paired choice in p38 competes with separate choices in p36 and p18. At fixed allocation total m the h-slice has degree at most m, independent of all three powers.",
    "compute": "Write T=(a,b,c,d,h,e,f) and clear (bc)^r(ad)^s(bd)^t. Fix exponents (a,b,c,d,e,f)=(s+I-m,B,r+J-m,D,-I,-J). The entry at h exponent t-I-J+k is [b^B d^D y^k](1+b)^I(1+d)^J Σ_{i+j+l=m} W b^(i+l)d^(j+l)(y+d)^i(y+b)^j, where W=bin(r,i)bin(s,j)bin(t,l)bin(r+t-i-l,I-i-l)bin(s+t-j-l,J-j-l). Sum over nonnegative indices.",
    "progress_signal": "Begin at m=2, the first degree that permits an interior dip, and increase m only as needed. For fixed I,J,m,B,D the tests are eventually polynomial in r,s,t. Compare any failure with a triangulation containing 36,18,38."
  },
  {
    "idea": "A6 full-rank string test: take p18^a p38^b p35^c in x=(02,24,04,46,06,68) and target x6.",
    "why": "One Laurent step changes five submodule dimensions together. The exchange matrix is unimodular, so the competing terms come from allocations within one dimension vector, not from an ambiguous Laurent-index projection.",
    "compute": "Use B_ij=1 on arrows 1→2→3→1, 3→4→5→3, 5→6, with skew symmetry. Put g=-a e1-b e3-c e4, h=(h1,h2,h3,h4,0,0), d=h+q(1,1,1,1,1,0). At g-Bh+q e6 the coefficient is bin(a,d1)bin(c,d4) Σ_{u,w≥0} bin(d1,u)bin(d4,w)bin(b,d3-u-w)bin(d3-u,d2)bin(d3-w,q). Only 0≤q≤a+b, u≤h3-h2 and w≤h3 can contribute.",
    "progress_signal": "Small offsets bound the work per entry even for large powers. A failed determinant or valley on this five-dimension step contrasts with the backward rotation of x, which contains all three factors."
  },
  {
    "idea": "Alternating A5 path: test X_[1,4]^r X_[2,5]^s. The commuting-block mutation and interval-character proposals describe the same pair.",
    "why": "The two intervals are compatible. Fixed small sink dimensions give polynomial tests in r,s, although genuine coefficient collisions already occur in slices that pass.",
    "compute": "For 1→2←3→4←5 put N=r+s, F=(1+v)(1+u(1+z))+uvzw(1+z), G=(1+u)(1+v(1+w))+uvzw(1+w). The entry at (s-b,k-N,N-b-d,l-N,r-d) is [u^b v^d z^k w^l]F^r G^s. For fixed b,d, expand around F=G=1: only (F-1)^i(G-1)^j with i+j≤b+d contribute, with weights bin(r,i)bin(s,j). Reflection covers x4; odd directions are singletons or empty.",
    "progress_signal": "Skip b=d=l=1: its slice (sN,rs+r+s,r) passes for all positive r,s. Try larger fixed b,d,l and decide determinant signs exactly as polynomials before expanding the search."
  },
  {
    "idea": "Alternating A7 path: use one interval-counting routine for the zigzag family [1,7]^m[2,5][3,6] and the nested family [1,7]^a[2,5][3,4]^b, where intervals denote cluster variables.",
    "why": "Both have a full-length block and compatible short blocks, but the overlap patterns differ. The first is cheaper; the second introduces an independent multiplicity. Neither needs separate T-path and Grassmannian implementations.",
    "compute": "Orient odd vertices toward even vertices. For interval I form P_I(z)=Σ z^s over binary vectors supported on I with s_source≤s_target on each internal arrow. Multiply these polynomials with the stated powers. For total dimension vector d, a term z^e contributes its coefficient at Laurent exponents α_i=e_(i-1)+e_(i+1)-d_i for even i and α_j=-d_j+Σ_{i adjacent to j}(d_i-e_i) for odd j. Sum all terms at the same α. For a long block of multiplicity m and prescribed counts k, its weight is bin(m,k1) times the product of bin(m-k_i,k_(i+1)-k_i) on odd steps and bin(k_i,k_(i+1)) on even steps.",
    "progress_signal": "Test only directions 2,4,6. The zigzag case costs at most 64(m+1) summands per entry; try it before the extra powered short block. Record exact neighboring entries or a strict valley against the common-cluster monomial. Colliding paths alone are not a counterexample."
  }
]
