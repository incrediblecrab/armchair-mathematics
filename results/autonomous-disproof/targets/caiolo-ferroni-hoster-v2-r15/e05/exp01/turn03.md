```python
from functools import cache
from fractions import Fraction
from math import comb

def rank(a, b):
    return min(3, min(a, 2) + b)

@cache
def cyclic(a, b):
    k = rank(a, b)
    return (not a or rank(a-1, b) == k) and (not b or rank(a, b-1) == k)

@cache
def H(a, b):
    if not cyclic(a, b):
        if a and rank(a-1, b) < rank(a, b):
            return H(a-1, b)
        return H(a, b-1)
    if a+b == 0:
        return (1,)
    k = a+b-rank(a, b)
    diff = [0]*(k+2)
    for i in range(a+1):
        for j in range(b+1):
            if (i,j) == (a,b) or not cyclic(i,j):
                continue
            d = k-i-j+rank(i,j)
            mult = (-1)**(d+1)*comb(a,i)*comb(b,j)
            for e,h in enumerate(H(i,j)):
                z = mult*h
                diff[e] += z
                diff[e+d+1] -= z
    p, v = [], 0
    for z in diff[:k+1]:
        v += z
        p.append(v)
    assert p.pop() == -(-1)**k and p == p[::-1]
    return tuple(p)

def gamma(p):
    D = len(p)-1
    g = []
    for i in range(D//2+1):
        g.append(p[i]-sum(v*comb(D-2*j,i-j) for j,v in enumerate(g)))
    return tuple(g)

def ev(g, c):
    if c is None:
        return (-1)**(len(g)-1)*g[-1]
    h, power = g[-1], 1
    for v in g[-2::-1]:
        power *= c.denominator
        h = h*c.numerator + v*power
    return h

# Test the whole fractional pair-budget simplex, without fixing any longest line.
grid = [-Fraction(m,16)*Fraction(2)**e for e in range(-80,13) for m in range(16,32)]
passed, missed = [], []
nvertices = nsigns = 0
for n in range(12,51):
    B = comb(n,2)
    g0 = gamma(H(0,n))
    d = len(g0)-1
    W = [(0,1,g0)]
    for s in range(3,n):
        c = comb(s,2)
        gs = gamma(H(s,n-s))
        # Integer polynomial c * G at the vertex h_s = B/c.
        W.append((s,c,tuple(c*u+B*(v-u) for u,v in zip(g0,gs))))

    def agrees(cut, i):
        return all((-1)**i*ev(w,cut) > 0 for _,_,w in W)

    endpoint_misses = [(s,w[0],w[-1]) for s,c,w in W if min(w[0],w[-1]) <= 0]
    if endpoint_misses:
        missed.append((n,"endpoint",endpoint_misses[:2]))
        continue

    cuts = [Fraction(0)]
    for cut in grid:
        if agrees(cut,len(cuts)):
            cuts.append(cut)
            if len(cuts) == d:
                break
    if len(cuts) != d:
        missed.append((n,"grid",len(cuts),d))
        continue
    cuts.append(None)
    assert all(agrees(c,i) for i,c in enumerate(cuts))
    passed.append(n)
    nvertices += len(W)
    nsigns += len(W)*len(cuts)
    if n in (12,30,50):
        print("n",n,"simplex-wide cuts:",list(map(str,cuts)),flush=True)
    if n == 12:
        simple = [Fraction(0),Fraction(-1,64),Fraction(-1,8),Fraction(-1),None]
        margins = []
        for i,t in enumerate(simple):
            den = 1 if t is None else t.denominator**d
            margins.append(min((Fraction((-1)**i*ev(w,t),c*den),s) for s,c,w in W))
        print("n=12 minimum signed vertex values (margin, attaining line size),",
              "using 0,-1/64,-1/8,-1,-inf:",margins,flush=True)

print("whole fractional simplex certified:",passed)
print("simplex certificates: vertices",nvertices,"strict sign tests",nsigns)
print("whole-simplex screen unresolved (not matroid failures):",missed)
```
