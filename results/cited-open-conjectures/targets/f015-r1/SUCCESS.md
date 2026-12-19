Verifier confirmed a counterexample.

CONSTRUCTION:
In the affine lattice {(u,x,y) in Z^33 : sum_i u_i=1}, with u,x,y each of length 11, take the convex hull of the 44 vertices (e_i,a e_i,b e_i), i=1,...,11 and a,b in {0,1}. Omit u_11 to identify the affine lattice with Z^32. Index the first nine blocks (u_i,x_i,y_i) by K=(Z/3)^2 in lexicographic order. Let G=K x (Z/2)^2 act as follows: k translates the nine block indices by k, and the two involutions send x_i to u_i-x_i on i=10 and i=11 respectively. All unmentioned coordinates are unchanged.

VERIFIER:
VERDICT:
{
  "refutes": true,
  "reason": "The construction satisfies the finite-group criterion: its equivariant H*-series is polynomial, but the character (k,p,q) ↦ (-1)^(p+q) has multiplicity -1 in degree 3. The group has order 36, not two. This does not refute the ordinary quotient assertion: h*_P(t)=(1+t)^11, so h*_P(t)/(1+t)=(1+t)^10.",
  "certificate": "The 44 vertices (e_i,a e_i,b e_i), for 1≤i≤11 and a,b∈{0,1}, have affine dimension 32. Their degree-m slice is given by sum_i u_i=m and 0≤x_i,y_i≤u_i. For each integral point, take u_i vertices of type i, setting a=1 on the first x_i and b=1 on the first y_i. Their sum is the given point, proving IDP in every degree. For (1.1), an unflipped cycle of length L contributes (1-t^L)^3 sum_{s≥0}(s+1)^2 t^(Ls)=1+t^L; a reflected block contributes (1-t)^2(1+t) sum_{s≥0}(2s+1)t^(2s)=(1+t^2)/(1+t). Thus with r=p+q the character value is A_k(1+t)^(2-2r)(1+t^2)^r, where A_0=(1+t)^9 and A_k=(1+t^3)^3 for k≠0. Both A_k are divisible by (1+t)^2, so every value is polynomial, hence so is the character series. For r=0,1,2 respectively, the degree-3 traces are (165,93,49) at k=0 and (3,3,-5) at each of the eight nonzero k. The signed character inner product is therefore (165-2·93+49+8·(3-2·3-5))/36=-1."
}

