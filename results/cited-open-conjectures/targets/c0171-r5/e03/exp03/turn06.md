```python
from math import isqrt
from functools import lru_cache

Q = 10**12

@lru_cache(None)
def inv(p):
    z = isqrt(Q*Q//p)
    return z, z + (p*z*z != Q*Q)

@lru_cache(None)
def diff(d,e):
    if d == e:
        return 0
    return (Q*(d+e)+d*e-1)//(d*e) - 2*inv(d*e)[0]

def ceildiv(x,y):
    return -((-x)//y)

def charge(M):
    # Work in the bare connected signed lift (rungs allowed), 2h vertices,
    # min degree >=2, maximum M. Take an induced path P of exactly 2r-1
    # vertices (paper, proof of Theorem 9); let O be its complement.
    # F=2h-2R sums squared inverse-root degree differences over edges.
    #
    # For P-P edges, diff_exact(d,e) <= z_d^2+z_e^2,
    # z_d=1/sqrt(2)-1/sqrt(d). A degree-d path vertex, d>=3, distributes
    # at most 2*z_d^2 across its >=d-2 edges to O. Degree-2 vertices
    # incur zero P-P charge. Their edges to O can only occur at the
    # two endpoints, since P is induced and all internal degrees in P are 2.
    extra = {d:ceildiv(2*diff(2,d),d-2) for d in range(3,M+1)}
    C,E = 0,0
    witness = None
    for e in range(2,M+1):
        across,dmax = max((diff(d,e)+extra[d],d) for d in extra)
        within = max(ceildiv(diff(e,f),2) for f in range(2,M+1))
        cap = max(across,within)
        if e*cap > C:
            C = e*cap
            witness = (e, dmax if across>=within else "outside edge")
        E = max(E,2*max(0,diff(2,e)-cap))
    # Each O-O edge charges half to each endpoint. Each P-O edge charges
    # only its O endpoint. Hence Q*F <= C*|O|+E, exceptional endpoints
    # included. The r=1 case can be discarded separately by R>=sqrt(n-1);
    # these connected even-order min-degree-2 lifts cannot have n<4.
    return C,E,witness

def layer_bounds(M,C,E):
    # s=h-r>=M-2: a spanning tree extending a base M-star has >=M
    # leaves; its two copies can be joined losing at most two leaves.
    # If M occurs at a runged (M-1)-star, instead join the copies at its
    # center without losing a leaf. |O|=2s+1 and 2(R-r)=|O|-1-F.
    def bare2(s):
        return (Q-C)*(2*s+1)-Q-E

    # A private leaf at a fresh support of degree d<=M raises R by
    # >=(1-1/sqrt(8))/sqrt(M+1), since its old neighbors have degree>=2.
    lam = inv(M+1)[0]-inv(8*(M+1))[1]

    # A singleton cannot raise r when s=M-2. If the base has an M-star,
    # its diameter is <=h-M+1<r; one copy of any center reaches the
    # support in base distance. Otherwise a runged (M-1)-star exists.
    # Choose the copy of that star center nearer the support: it reaches
    # both sheets plus the leaf in <=ecc_base(center)+1<=h-M+2.
    # For s>M-2, use only that the new radius rises by at most 1.
    s0 = M-2
    return (bare2(s0),
            min(bare2(s0)+2*lam,bare2(s0+1)-2*Q+2*lam),
            bare2(s0)-2*Q+4*lam)

print("Rank-independent induced-path charge certificate for the signed-cover hypothesis.")
print("M = max bare degree; C,E scaled by Q; final three gap bounds scaled by 2Q =",2*Q)
for M in range(3,17):
    C,E,w = charge(M)
    if C<Q:
        g = layer_bounds(M,C,E)
        print("M",M,"C,E",C,E,"saturating degree pair",w,"bare/one/many",g,
              "all excluded" if min(g)>=0 else "inconclusive for some layer")
    else:
        print("M",M,"C,E",C,E,"saturating degree pair",w,
              "charge slope >=1: no exclusion, not a hit")
```
