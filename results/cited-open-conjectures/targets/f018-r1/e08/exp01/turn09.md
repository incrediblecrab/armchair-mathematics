```python
from collections import defaultdict
from functools import cache
from itertools import product
from math import comb, factorial
from fractions import Fraction

# Allocate c BEFORE s. If d of the k c's come from D, exactly k-d
# come from E. There are G-k+d remaining E/F slots for the m-g marks.
# This Vandermonde move removes the previous restriction m <= D+E.
@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def weights(case,r,i,k,l,m,h):
    A,D,E,F = case
    G = E+F
    out = {}
    for d in range(max(0,k-E), min(k,D)+1):
        for g in range(max(0,m-G+k-d), min(D-d,m)+1):
            cmark = C(D,d)*C(E,k-d)*C(D-d,g)*C(G-k+d,m-g)
            for v in range(max(0,h-G), min(A+r,l,h-m+g)+1):
                rest = C(A+r+g-v,l-v)*C(G-m+g,h-m+g-v)
                if not rest:
                    continue
                for p in range(max(0,v-A),min(r,v)+1):
                    w = cmark*rest*C(A,v-p)*C(r,p)*C(A+G-h+p,i)
                    if w:
                        out[d,-g,r-p,r-v] = w
    return out

def factorization(case,r,i,k,l,m,h,key):
    A,D,E,F = case
    G,H = E+F,h-r
    d,ng,pi,nu = key
    g = -ng
    num = factorial(A)*factorial(D)*factorial(E)*C(A+G-H-pi,i)
    # First ratio has nonnegative offset F for EVERY load.
    for j in (G-k+d,G-m+g,A+nu+g):
        num *= factorial(j)
    den = 1
    for j in (E-k+d,g,H-m+nu+g, d,k-d,D-d-g,m-g,G-k+d-m+g,
              r-pi,pi,pi-nu,A-pi+nu,l-r+nu,A-l+r+g,G-H-nu):
        den *= factorial(j)
    return Fraction(num,den)

# The middle ratio can be used together with 1/(m-g)! instead of
# separately. Its midpoint curvature has sign g(g+1)-(m-G)(m+1).
# Positive endpoints force g >= max(0,m-G), and possibly larger:
# D-g >= 0 and k-d <= E, k-d nonnegative. Use the universal lower
# bound only, so the certificate is uniform in both k and r.
def chart(case,r,m,h):
    A,D,E,F = case
    G,H = E+F,h-r
    delta = m-G
    gmin,gmax = max(0,delta),min(D,m)
    curved = (gmax-gmin<=1 or delta<=0 or
              (gmin+1)*(gmin+2)>=delta*(m+1))
    return H<=A+m and curved

def direct(case,r):
    words = (("", "a", "u", "au", "ut"),("", "c", "s", "su"),
             ("", "a", "t", "c", "ca", "ct", "st"),("", "a", "t", "st"),
             ("", "u", "ut"))
    W = {(0,)*5:1}
    for words1,p in zip(words,(*case,r)):
        shifts = [tuple(w.count(v) for v in "acust") for w in words1]
        for _ in range(p):
            V = defaultdict(int)
            for pt,val in W.items():
                for step in shifts:
                    V[tuple(x+y for x,y in zip(pt,step))] += val
            W = V
    return W

def check(case,stop):
    A,D,E,F = case
    stat = defaultdict(lambda:[0,0,0,0])
    tables = []
    nweights=0
    first=None
    for rr in range(stop+2):
        actual = direct(case,rr)
        tab = {}
        for load in product(range(A+E+F+1),range(D+E+1),range(A+rr+D+1),
                            range(D+E+F+1),range(A+rr+E+F+1)):
            ts = weights(case,rr,*load)
            assert sum(ts.values())==actual.get(load,0),(case,rr,load)
            for key,val in ts.items():
                assert factorization(case,rr,*load,key)*factorial(rr)==val
            nweights+=len(ts)
            if ts:
                tab[load]=ts
        tables.append(tab)
        if rr<2:
            continue
        left,mid,right=tables[-3:]
        r=rr-1
        for (i,k0,l,m,h0),L in left.items():
            R=right.get((i,k0+2,l,m,h0+2))
            if not R:
                continue
            k,h=k0+1,h0+1
            M=mid.get((i,k,l,m,h),{})
            certified=chart(case,r,m,h)
            old=(m<=D+E and m<=E+F and h-r<=A+m)
            label=("old" if old else
                   "new: both m bounds exceeded" if certified and m>max(D+E,E+F) else
                   "new: m>D+E" if certified and m>D+E else
                   "new: m>E+F" if certified else "not certified")
            st=stat[label]
            st[0]+=1
            st[3]+=(r+1)*sum(M.values())**2<r*sum(L.values())*sum(R.values())
            for q,v in L.items():
                for z,w in R.items():
                    lo=tuple((a+b)//2 for a,b in zip(q,z))
                    hi=tuple(a+b-d for a,b,d in zip(q,z,lo))
                    lhs=(r+1)*M.get(lo,0)*M.get(hi,0)
                    rhs=r*v*w
                    st[1]+=1
                    st[2]+=lhs<rhs
                    if certified:
                        assert lhs>=rhs,(case,r,(i,k,l,m,h),q,z,lhs,rhs)
                    elif lhs<rhs and first is None:
                        first=(r,(i,k,l,m,h),q,z,lhs,rhs)
        del tables[:-2]
    print("A,D,E,F",case,"verified weights",nweights,
          "classes: [joins,pairs,bad pairs,bad joined triples]",
          dict(stat),"first inconclusive pair failure",first,flush=True)

for case in [(3,1,2,4),(1,4,1,2),(2,2,0,4),(1,6,1,1),
             (1,5,0,2),(1,2,1,5),(0,5,2,2),(2,3,1,3)]:
    check(case,3)
```
