```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb
from sympy import symbols, expand

# J = complement(G). Take the least strict s at a fixed odd m=n-s.
# J has no isolated vertex, by universal-vertex reduction and the s=3 theorem.
# Anchor at a maximum-degree vertex v. A=N_J(v), |A|=d; the remaining
# W has size s+t, t=m-1-d. Write F=G[A], f=e(J[W]), h=e_J(A,W).
#
# Each missing G-edge needs an s-clique in its common G-neighborhood.
# Applied to va, each a's W-neighbors in J lie in some t-cover of J[W].
# Fix ONE such cover C. A vertex of W of W-degree p>t is mandatory in
# EVERY t-cover. Let L of the t vertices of C have p<=t, and let P be
# the sum of the degrees of the other t-L. Then
#   f <= P+Lt,   h <= td-P,   2e(F) >= h.
# The strict edge budget gives R <= f+h-e(F), where
#   R = threshold_for_e(J) - binom(d+1,2) = td+(t^2-d-2)/2.
#
# For a W-vertex i with p>t put r=p+1-t >= 2. At any J-edge ij
# inside W, when i is an endpoint, at most s-r vertices of W can be in
# a common independent s-set in J. It cannot use v together with A.
# Thus F contains an r-clique avoiding all A-neighbors of i in J.
# At every J-spoke ai, an independent s-set likewise forces at least
# r F-edges from a to A-vertices NOT attached to i. Hence
#   e(F) >= binom(r,2) + r * number_of_A_neighbors_of_i_in_J.
def sieve(M):
    counts = Counter()
    residual = []
    for m in range(5,M+1,2):
        need = comb(m,2)-(m+3)//2+1
        q = m-4
        # A repair retains s+4 vertices supporting at most four original
        # J-edges, so q*d+4 >= need. t<0 is impossible by common cliques;
        # t=0 makes all W isolated in J.
        for d in range((need-4+q-1)//q,m-1):
            t = m-1-d
            R = need-comb(d+1,2)
            assert 2*R == 2*t*d+t*t-d-2
            if t==1:
                # A nonempty one-cover graph is a star. For f=1 every W
                # vertex off the single edge is isolated even in J. For f>=2
                # only the hub can meet A, and nonisolation gives f=s>=4.
                # Then e(F)>=binom(f,2)+fh > f+h-R.
                # If W is edgeless, each attached a has a single label in W.
                # Vertices of different labels are adjacent or have distance
                # two in F by the common-clique test. All h labeled vertices
                # are in one F-component, h>=s+1, and e(F)>=h-1.
                assert R>=1 and (d<5 or R>1)
                counts["t=1 eliminated"] += 1
                continue
            assert t>=2 and d>=t+4 and (d-t)%2==0
            for L in range(t+1):
                counts["cover degree strata"] += 1
                H = t-L
                lowP = max(0,2*R-t*d-2*L*t)
                if lowP > H*d:
                    counts["spoke/degree capacity obstruction"] += 1
                    continue
                if H:
                    p = max(t+1,(lowP+H-1)//H)
                    if comb(p+1-t,2) > t*d+L*t-R:
                        counts["required exterior clique too expensive"] += 1
                        continue
                residual.append((m,d,t,L))
    return counts,residual

counts,residual = sieve(501)
print("All odd m=5..501, s unrestricted:",dict(counts))
print("Residual (m,d,t,L):",residual)
assert residual == [(9,6,2,1),(9,6,2,2)]

# Verify the unbounded parameter reduction symbolically. For t>=2 the
# repair degree bound implies (d-3)^2 >= t^2-1, hence d>=t+4 by parity.
D,T,U = symbols("D T U")
def identity(a,b):
    assert expand(a-b)==0
R = T*D+(T*T-D-2)/2
identity(2*D*(D+T-3)+8-((D+T)**2-2),(D-3)**2-T**2+1)
# L=0: p>= (2R-td)/t, so r>=d/2 and 2e(F)<=d+2-t^2<=d-2.
identity(2*(2*R-T*D+T*(1-T))-T*D,(T-2)*(D+2))
identity(D*(D-2)-4*(D-2),(D-2)*(D-4))
# L>=1: capacity requires L(d-2t)<=d+2-t^2.
# If t>=3 and d>=2t even L=1 fails. If d<2t even L=t fails.
identity((D-2*T)-(D+2-T*T),(T-3)*(T+1)+1)
identity(T*(D-2*T)-(D+2-T*T),(T-1)*(D-T)-T-2)
identity((T-1)*4-T-2,3*(T-2))
# t=2,L=2 requires d<=6. t=2,L=1 forces p>=d-2 and
# 2e(F)<=d+2; already (d-3)(d-4)>d+2 for d=8+U, U>=0.
identity(((D-3)*(D-4)-D-2).subs(D,8+U),U*U+8*U+10)
print("Symbolic exclusions checked: for all odd m, only d=6,t=2 needs refinement.")

# Exact residual check, allowing arbitrary exterior graphs, not just joined
# clusters. Here f>=4 from 2f+h>=20. If J[W] is a star its hub is
# mandatory and h<=2d-f, whence 2f+h<=3d=18. Thus tau(J[W])=2.
# An isolated W vertex is in no 2-cover, so would be isolated in J.
d,t,R = 6,2,10
def bitids(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask ^= b
stats = Counter()
for cross in (0,1):
    for both in range(d-cross+1):
        for a in range(d-cross-both+1):
            for b in range(a,d-cross-both+1):
                w=2+a+b+both
                if w<6:
                    continue
                E=([(0,1)] if cross else []) + [
                    (i,j) for i in range(2) for j in range(2,w)
                    if (i==0 and (j<2+a or j>=2+a+b)) or (i==1 and j>=2+a)]
                deg=[sum(i in e for e in E) for i in range(w)]
                f=len(E)
                if f<4 or not min(deg) or max(deg)==f:
                    continue
                L=sum(p<=t for p in deg[:2])
                if L not in (1,2):
                    continue
                covers=[(1<<i)|(1<<j) for i,j in combinations(range(w),2)
                        if all(i in e or j in e for e in E)]
                opts=sorted({0,*covers,*[1<<x for z in covers for x in bitids(z)]})
                for seq in combinations_with_replacement(opts,d):
                    h=sum(x.bit_count() for x in seq)
                    cap=f+h-R
                    if 2*cap<h:
                        continue
                    occ=[sum((z>>i)&1 for z in seq) for i in range(w)]
                    if any(p+x>d for p,x in zip(deg,occ)):
                        continue
                    stats["spoke multisets within capacity"]+=1
                    if any(comb(p+1-t,2)+(p+1-t)*x>cap
                           for p,x in zip(deg,occ) if p>t):
                        stats["excluded by clique and attachment edges"]+=1
                    else:
                        stats["unresolved"]+=1
print("Residual exact cover/attachment enumeration:",dict(stats))
assert not stats["unresolved"]
```
