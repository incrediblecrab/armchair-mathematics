Verdict: R≥rad for every nonexcepted graph, at every order. The only strict violations of the unrestricted inequality are even paths Pₙ with n≥4: writing h=n−1≥2, a path has R=(h−2)/2+√2 and r=rad=⌈h/2⌉, so its deficit for odd h is 3/2−√2. P₂ has R=r=1. No report contains a candidate counterexample to the stated inequality.

Minimality. Choose a nonexcepted violator of least cycle rank, then least order. Attaching a leaf at degree d increases R by at least √(d+1)−√d. A nonpath tree grows from its diameter path without changing radius; its first attachment is at degree two, giving R−r≥√3−3/2>0.

No bridge ab can separate two cyclic sides A,B. Label K=ecc_A(a)≥H=ecc_B(b) and replace B by a path of length H starting at b. Eccentricities in A are unchanged; on either b-side every eccentricity is at least K+1, while ecc(a)≤K+1. Thus radius is preserved. With a temporary leaf at b, the Yang–Lu diameter bound gives R≥(H+1)/2+√2−1 on the old side, attained by the replacement with its temporary leaf. Using the actual bridge instead subtracts (1−1/√d_a)/√d_b on the old side and (1−1/√d_a)/√2 on the replacement. Since d_b≥2, replacement cannot increase R; it lowers rank and retains a cycle.

There is consequently one bridgeless cyclic core. Shortening two terminal arms of length ≥2 by one each, or one arm of length ≥3 by two, saves ≥1 in R and costs ≤1 in radius. For the latter, move a shortened-graph center one step toward the retained tip if necessary. A deepest off-core branching vertex now has a leaf child removable without lowering radius: another child and the parent provide witnesses in different directions. Likewise a redundant arm at a core vertex is removable. Thus each support has one arm, all single leaves except possibly one two-edge arm.

Deleting any core edge must strictly increase R: rank falls and radius cannot fall. If deletion gives an even path, the original is a cycle of length J with arms only at the endpoints of the closing edge. For J≥4 a longest arm's root has eccentricity ≤⌊J/2⌋, and growing the arms gives R≥J/2. For a triangle r≤2; with at least two appended vertices the first two attachments give R≥3/2+2(√3−√2)>2, and otherwise r=1. All core vertices have total degree ≥3: at a degree-two vertex delete the edge to its smaller-degree neighbor, of degree d. Put g_d=√(d/(d−1))−1. Relative to the deleted weight, surviving weights gain at most 2g₂<1 for d=2, and at most g₂+g_d(d−2+√2) otherwise. This is <1 at d=3 and ≤1/2+7(√2−1)/6<1 for d≥4.

Deletion and stripping. At each core vertex let k be core degree, d total degree, b=d−k, C incident core weight, and P_v incident arm weight. Set ℓ_d=1/2−(d−1)g_d=(√d−√(d−1))²/2, A=Σℓ_d C, M=Σb g_d C, P=ΣP_v. Summing core-edge deletion increments gives 0<Σ[((k−1)g_d−1/2)C+k g_d P_v]≤−A−M+P/2, so a support exists. Stripping all outer leaves saves <1 by minimality since radius falls by at most one. It saves ≥P−3M/2: linear increases on core edges total ≤M, product terms are ≤half the linear terms, and the long arm saves P_v+1/√2−1/√d≥P_v. Hence A+M/4<1/2. At nonsupports dℓ_d>1/8; at supports (d−1)(ℓ_d+g_d/4)=1/8+(d−5/4)ℓ_d>1/8. Thus W=ΣC/k<4.

Packing. Let N be core order, D maximum total degree, and m_v maximum neighbor degree. Over core vertices W≥Σ1/√(d m_v) and 2R≥Σ√(d/m_v), so Cauchy gives (Σ1/√m_v)²<8r. Take L=1+diam(core) BFS layers from a peripheral core vertex. Then r≤L, using the long arm's root if present. For one representative per layer, Σm_v≤B=3L+5(N−L): a maximizing neighbor is in the core, its degree is bounded by the population of three consecutive layers, and each extra vertex enters at most five representatives' bounds. Jensen gives ((N−L)/√D+L√(L/B))²<8r. Since D≤N, N<8L; using B≤5N gives √(L/5)<1+√(8N/L)−N/L≤3, hence L≤44.

Let u=min(number of supports,3) and s indicate the long arm. Then 2r≤q=min(2L,N−D+2+u+s). For at most three supports retain all D edges at a maximum-degree vertex in a spanning tree, yielding ≥D leaves. Otherwise retain ≥D−1 there in a core spanning tree; appending arms increases its diameter by ≤2+s. A core edge with degrees i,j contributes at least α(1/i+1/j), α=√(3D)/(D+3). Each support adds ≥2/(3√D) after subtracting its missing α/d incidence; a long arm adds ≥1/2 more. Using √3>12/7 gives R≥[12DN/(7(D+3))+2u/3]/√D+s/2.

Exact exclusion. In the integer certificate below, T>0 and T²>4EH together are equivalent to √E+√H<√(4qDB), the relaxed packing condition. The index bound requires X²<DY² for a violation.

hits = top = 0
for L in range(2,45):
 for N in range(max(3,L),8*L):
  B=5*N-2*L; E=(N-L)**2*B
  for D in range(3,N+1):
   H=D*L**3
   for u in (1,2,3):
    for s in (0,1):
     q=min(2*L,N-D+2+u+s); T=4*q*D*B-E-H
     if T<=0 or T*T<=4*E*H: continue
     X=72*D*N+28*u*(D+3); Y=21*(D+3)*(q-s)
     assert 17787*X*X >= 17956*D*Y*Y
     hits+=1; top=max(top,N)
assert (hits,top)==(19718,58)

The relaxed minimum X²/(DY²)=17956/17787>1 is attained at (L,N,D,u,s,q)=(11,20,3,3,0,22): T=10281, T²−4EH=4787865, X/Y=134/77. This tuple is not a graph certificate. Independently, every core edge weighs ≥1/D, so W≥N/D; the tuple would require W≥20/3 despite W<4. The enumeration deliberately permits such unrealizable tuples. Its finite range follows from minimality and packing, not a graph-search cutoff.

Retired leads: the rank-107 corner was only a necessary tuple, equal-index lifts did not cross the radius, and the nine-support shared witness had positive R−r. Further audit should target the simultaneous stripping inequality and replay the integer certificate rather than search larger orders.