```python
from collections import Counter
from functools import lru_cache
from math import comb
from fractions import Fraction as F
import networkx as nx

# Sharpen the finite bound for the SAME minimal witness obstruction.
# Let B be its residual 2-connected block. Root B at the attachment
# of a longest arm. Since all other arms have length <=1, for r>=3
# some base vertex is at distance >=r-1 from this root. Otherwise
# the root itself would have eccentricity <r. Group ALL vertices
# by the base distance of their attachment (base vertices included).
# Edges change level by at most one. Every level 1,...,r-2 has at
# least two base vertices: a singleton interior level would be a cut
# in B. Each such level therefore has full-graph degree volume >=4.
#
# Take p disjoint slabs, each made of q consecutive central levels
# with h padding levels on either side. Compress normalized adjacency
# N to each slab (principal submatrix); let rho be its spectral radius.
# For g the degree-square-root vector on the central levels, normalized
# to unit norm, and f the full degree-square-root vector, N f = f.
# For any polynomial P of degree <=h,
# <g,P(N)f> = <P(N_slab)g, f_slab>: no walk from g escapes by time h.
# Take P(x)=Chebyshev_h(x/rho). Its slab operator norm is <=1.
# Thus volume(slab) >= 4q Chebyshev_h(1/rho)^2.
#
# Also sum rho^2 <= tr(N^2) < 21/4. The volume bound can be summed
# BEFORE replacing individual volumes by 2m. For x=rho^2 in (0,1],
# Chebyshev_h(1/sqrt(x))^2 is decreasing and convex: with y=1/x-1
# its coefficients as a polynomial in y are all nonnegative, from
# cosh(2h t)=sum_j binom(2h,2j) cosh(t)^(2h-2j) sinh(t)^(2j).
# Jensen now gives an entirely rational feasibility test.
K=F(21,4)

@lru_cache(None)
def cheb_sq(h,z):
    # T_h(sqrt(z))^2=(1+T_h(2z-1))/2, no algebraic approximations.
    x=2*z-1
    a,b=F(1),x
    for _ in range(h):
        a,b=b,2*x*b-a
    return (1+a)/2

for h in range(1,12):
    for z in (F(1), F(5,4), F(19,7)):
        alt=(1+sum(comb(2*h,2*j)*z**(h-j)*(z-1)**j for j in range(h+1)))/2
        assert alt==cheb_sq(h,z)

# An additional improvement uses the full walk polynomial, not just
# its Perron projection. If a slab has Frobenius norm squared t<1,
# its spectral radius is <=sqrt(t). In addition, delete the k
# largest-magnitude eigenvalues from the polynomial error by putting
# roots at them. Their absolute values, in sorted order, are at most
# sqrt(t/j). The remaining spectrum is in [-sqrt(t/(k+1)),+sqrt(...)];
# normalized Chebyshev on that interval pays for h-k remaining steps.
# Below use only the unconditional Jensen certificate first.
def certificate(r):
    # Put consecutive disjoint slabs in levels 0,...,r-1. With h>=1
    # their central levels are always within 1,...,r-2.
    for h in range(1,r//2+1):
        for q in range(1,r-2*h+1):
            p=r//(q+2*h)
            if p<=K:
                break
            volume_lower=4*q*p*cheb_sq(h,F(p)/K)
            if volume_lower>=4*r*r:
                return p,q,h,volume_lower
    return None

residual=[]
for r in range(3,363):  # Larger radii already excluded in turn 13.
    if not certificate(r):
        residual.append(r)
mx=max(residual)
print("Largest radius not excluded by collective Chebyshev volume:",
      mx,"n <=",mx*mx,"m <=",2*mx*mx-1)
print("Surviving ranges:",[(v[0],v[-1]) for v in
      [[r for r in residual if a<=r<=b] for a,b in
       zip([x for x in residual if x-1 not in residual],
           [x for x in residual if x+1 not in residual])]])
for r in sorted(set((mx+1,mx+2,200,362))):
    cert=certificate(r)
    if cert:
        p,q,h,vol=cert
        print("r",r,"p,q,h",(p,q,h),"exact necessary volume lower bound",
              vol,"vs strict upper",4*r*r)

# Check the underlying walk identity and norm bound without computing
# floating eigenvalues. On a concrete slab, ||N_slab||^2 <=
# max row sum of the square of the substochastic walk matrix, since
# it is diagonally similar to N_slab. Use the best rational bound
# obtained from up to 8 even walk lengths, rounded OUTWARDS by exact
# integer comparisons. Check actual volumes, stronger than using 4q.
def slab_audit(G,levels,slabs):
    deg=dict(G.degree())
    hist=Counter()
    for lo,q,h in slabs:
        W={u for u in G if lo<=levels[u]<lo+q+2*h}
        Z={u for u in W if lo+h<=levels[u]<lo+h+q}
        if not Z:
            continue
        mu=sum(deg[u] for u in Z)
        V=sum(deg[u] for u in W)
        assert all(v in W for u in Z for v,t in
                   nx.single_source_shortest_path_length(G,u,cutoff=h).items())
        x={u:F(1) for u in W}
        rho2_upper=F(1)
        for t in range(1,17):
            x={u:sum((x[v] for v in G[u] if v in W),F(0))/deg[u] for u in W}
            if t%2:
                continue
            b=max(x.values())
            # Smallest k/1024 whose (t/2)-th power is >= b.
            a,c=0,1024
            while c-a>1:
                k=(a+c)//2
                if F(k,1024)**(t//2)>=b:
                    c=k
                else:
                    a=k
            rho2_upper=min(rho2_upper,F(c,1024))
        assert mu*cheb_sq(h,1/rho2_upper)<=V
        hist["checked slabs"]+=1
        hist["nontrivial polynomial bound"]+=int(rho2_upper<1)
    return hist

audit=Counter()
for n in (16,26,40):
    B=nx.cycle_graph(n)
    G=B.copy()
    for u in B:
        if u%3==0:
            G.add_edge(u,n+u)
    G.add_edge(n,2*n)
    d=nx.single_source_shortest_path_length(B,0)
    levels={**d,**{n+u:d[u] for u in B if u%3==0},2*n:0}
    assert all(abs(levels[u]-levels[v])<=1 for u,v in G.edges())
    slabs=[(i,q,h) for h in (1,2,3) for q in (1,3)
           for i in range(0,n//2+2-q-2*h, max(1,q+2*h-1))]
    audit.update(slab_audit(G,levels,slabs))
print("Rational local walk audit:",dict(audit))
```
