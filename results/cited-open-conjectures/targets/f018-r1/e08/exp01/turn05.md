```python
from collections import defaultdict
from functools import cache
from itertools import product
from math import comb, factorial
from fractions import Fraction

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

# Fix the underlying walks BEFORE assigning a or c. Let g D-copies choose
# s, f F-copies choose st, v copies from the A/r pool choose ut, and p
# of these last v come from r. There are exactly A+G-h+p eligible a slots
# and N-m+f eligible c slots; assigning one mark does not consume the other.
# Nodes for the factorial factorization: (0,r,-g,f,pi=r-p,nu=r-v).
def weights(case,r,i,k,l,m,h):
    A,D,E,F = case
    N,G = D+E,E+F
    out = {}
    for g in range(max(0,m-G),min(D,m)+1):
        for f in range(max(0,m-g-E),min(F,m-g)+1):
            w = C(D,g)*C(F,f)*C(E,m-g-f)*C(N-m+f,k)
            if not w:
                continue
            for v in range(max(0,h-G),min(l,h-m+g,A+r)+1):
                uways = C(A+r+g-v,l-v)
                tways = C(G-m+g,h-m+g-v)
                for p in range(max(0,v-A),min(r,v)+1):
                    val = w*uways*tways*C(A,v-p)*C(r,p)*C(A+G-h+p,i)
                    if val:
                        out[-g,f,r-p,r-v] = val
    return out

def factorization(case,r,i,k,l,m,h,key):
    A,D,E,F = case
    N,G = D+E,E+F
    ng,f,pi,nu = key
    g,hs = -ng,h-r
    num = (factorial(D)*factorial(E)*factorial(F)*factorial(A)*
           C(A+G-hs-pi,i))
    # Three factorial ratios whose offsets can have either sign.
    for top,bot in ((N-m+f,f),(G-m+g,g),(A+nu+g,hs-m+nu+g)):
        num *= factorial(top)
    den = 1
    for j in (f,g,hs-m+nu+g,F-f,D-g,m-g-f,E-m+g+f,k,N-m+f-k,
              r-pi,pi,pi-nu,A-pi+nu,G-hs-nu,l-r+nu,A-l+r+g):
        den *= factorial(j)
    return Fraction(num,den)

@cache
def direct(case,r):
    A,D,E,F = case
    words = (("", "a", "u", "au", "ut"),("", "c", "s", "su"),
             ("", "a", "t", "c", "ca", "ct", "st"),("", "a", "t", "st"),
             ("", "u", "ut"))
    W = {(0,)*5:1}
    for ts,powr in zip(words,(A,D,E,F,r)):
        steps = [tuple(w.count(v) for v in "acust") for w in ts]
        for _ in range(powr):
            V = defaultdict(int)
            for key,coef in W.items():
                for step in steps:
                    V[tuple(x+y for x,y in zip(key,step))] += coef
            W = V
    return W

def test(case,stop):
    A,D,E,F = case
    N,G = D+E,E+F
    tables = []
    verified = paths = 0
    stats = defaultdict(lambda:[0,0,0,0])
    first = {}
    for r in range(stop+2):
        actual = direct(case,r)
        tab = {}
        for load in product(range(A+G+1),range(N+1),range(A+r+D+1),
                            range(D+G+1),range(A+r+G+1)):
            ts = weights(case,r,*load)
            assert sum(ts.values()) == actual.get(load,0), (case,r,load)
            for key,val in ts.items():
                assert factorization(case,r,*load,key)*factorial(r) == val
            if ts:
                tab[load] = ts
            verified += 1
            paths += len(ts)
        tables.append(tab)
        if r < 2:
            continue
        L,M,R = tables[-3:]
        for (i,k0,l,m,h0),left in L.items():
            right = R.get((i,k0+2,l,m,h0+2))
            if not right:
                continue
            k,h,rc = k0+1,h0+1,r-1
            mid = M.get((i,k,l,m,h),{})
            # If no deficits, all factors are log-concave functions of a
            # translated node difference: paired floor/ceil never increases
            # its spread, and all midpoint arguments remain in support.
            deficits = (int(m>N),int(m>G),int(h-rc>A+m))
            st = stats[deficits]
            st[0] += 1
            st[3] += (rc+1)*sum(mid.values())**2 < rc*sum(left.values())*sum(right.values())
            for q,v in left.items():
                for z,w in right.items():
                    lo = tuple((a+b)//2 for a,b in zip(q,z))
                    hi = tuple(a+b-d for a,b,d in zip(q,z,lo))
                    lhs = (rc+1)*mid.get(lo,0)*mid.get(hi,0)
                    rhs = rc*v*w
                    st[1] += 1
                    if lhs < rhs:
                        st[2] += 1
                        first.setdefault(deficits,(rc,(i,k,l,m,h),q,z,lhs,rhs))
        del tables[:-2]
    print("A,D,E,F",case,"verified coefficients, latent weights",verified,paths)
    for mask,st in sorted(stats.items()):
        print(" deficit mask",mask,"joins,pairs,bad pairs,bad joined triples",st,
              "first pair failure",first.get(mask))
    assert stats[(0,0,0)][2:] == [0,0]
    direct.cache_clear()

for case in [(2,2,2,2),(1,3,2,1),(3,1,2,4),(1,4,1,2),(2,2,0,4),(0,2,4,2)]:
    test(case,4)
```
