```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb
import sympy as sp

# Combine the charts into a certificate for whole exponent families, not
# just particular rows: G=E+F<=2 (arbitrary D), or G=3 and D<=4.
# A,B,C are unrestricted in both families.
g, delta, m, G, j = sp.symbols("g delta m G j")
gap = (g-delta)*(m-g+1)*(g+1) - g*(g+1-delta)*(m-g)
assert sp.expand(gap - (g*(g+1)-delta*(m+1))) == 0
assert sp.expand(gap.subs({m:delta+G, g:delta+1+j})
                 - (2+(2-G)*delta+j*(2*delta+3+j))) == 0
# For m>G this proves LC of (g-delta)!/[g!(m-g)!] throughout its
# support if G<=2, or if G=3 and delta<=2. A positive right endpoint
# forces k+1<=D+G-m and k>=1, hence delta<=D-2.
# In the t-first chart all other factors of K/r! are log-concave
# functions of translated node differences, provided h-r<=A+m.

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def sparse(case,r):
    words = (("", "a", "u", "au", "ut"), ("", "c", "s", "su"),
             ("", "a", "t", "c", "ca", "ct", "st"),
             ("", "a", "t", "st"), ("", "u", "ut"))
    W = {(0,)*5:1}
    for terms,e in zip(words,(*case,r)):
        shifts = [tuple(w.count(v) for v in "acust") for w in terms]
        for _ in range(e):
            V = defaultdict(int)
            for key,coef in W.items():
                for step in shifts:
                    V[tuple(i+j for i,j in zip(key,step))] += coef
            W = V
    return W

def sat(case,k):
    # m=i=1 and h+i=A+r+G: each A,E,F,r copy supplies either a or t.
    # q=l-r-A can only be -1,0,1; a positive endpoint join centers q=0.
    A,D,E,F = case
    G,N = E+F,D+E
    def gam(k):
        return D*C(N-1,k)
    def theta(k):
        return E*C(N-1,k)+F*C(N,k)
    left = (G+A)*gam(k-1)
    mid = (G+2*A)*gam(k)+(G-1+A)*theta(k)
    right = A*(gam(k+1)+theta(k+1))
    # C(N-1,k-1) C(N,k+1) <= C(N-1,k) C(N,k): ratio k/(k+1).
    # Together with ordinary binomial LC this bounds LR by
    # (G+A)*gam(k) * A*(gam(k)+theta(k)), both factors <= mid.
    assert left*right <= (G+A)*gam(k)*A*(gam(k)+theta(k)) <= mid**2
    return left,mid,right

def chart(case,r,load):
    A,D,E,F = case
    i,k,l,m,h = load
    G = E+F
    assert h+i <= A+r+G and m <= D+G-k-1
    if h-r <= A+m:
        if m>G:
            delta = m-G
            assert 2+(2-G)*delta>=0
        return "t-first"
    # h-r>A+m implies i+m<G. At G<=3 at most one case has i,m>0.
    assert i+m < G
    if m==0:
        assert G+l>=i
        return "m=0 u-first"
    if i==0:
        assert G+l>=m
        return "i=0 c-first"
    assert (G,i,m)==(3,1,1) and h+i==A+r+G
    return "saturated mixed"

cases = [((3,4,0,3),4),((1,4,1,2),6),((3,4,2,1),4),((1,4,3,0),5),
         ((3,2,1,2),4),((2,12,1,1),4),((1,15,2,0),3),((2,12,0,2),4),
         ((2,8,1,0),4),((2,8,0,0),4)]
total = Counter()
witness = None
for case,stop in cases:
    A,D,E,F = case
    G=E+F
    assert G<=2 or (G==3 and D<=4)
    left,mid=sparse(case,0),sparse(case,1)
    counts=Counter()
    for r in range(1,stop+1):
        right=sparse(case,r+1)
        for (i,k0,l,m,h0),L in left.items():
            R=right.get((i,k0+2,l,m,h0+2),0)
            if not R:
                continue
            k,h=k0+1,h0+1
            load=(i,k,l,m,h)
            M=mid.get(load,0)
            tag=chart(case,r,load)
            counts[tag]+=1
            assert (r+1)*M*M>=r*L*R
            if tag=="saturated mixed":
                assert l==A+r and (L,M,R)==sat(case,k)
                if witness is None:
                    witness=(case,r,load,(L,M,R))
        left,mid=mid,right
    total.update(counts)
    print("A,D,E,F",case,"r=1..",stop,"positive endpoint joins",dict(counts),flush=True)
print("totals",dict(total),"saturated mixed witness",witness)
```
