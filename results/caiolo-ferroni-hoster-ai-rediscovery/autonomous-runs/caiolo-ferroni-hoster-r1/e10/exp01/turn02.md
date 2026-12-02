```python
from math import comb, factorial, floor
from fractions import Fraction
from time import monotonic
import numpy as np

# On row monomials p_lambda, the one-slot Z(y) substitutes
# p_a -> sum_b binom(a-1,b-1)y^(a-b)p_b + y*[a=1].
# Thus K^-1 = Z(-1)^-1 Z(-x) substitutes p_a -> F_(1-x)(p_a)+1-x,
# with F the binomial shift. Iterating and taking the constant term gives
# H_lambda=(1-x) sum_{j>=0} x^j prod_a [(1-x)sum_{i=0}^j(1+i(1-x))^(a-1)].
# This is H=(1-x) sum_j x^j K^(-j-1), from the reduced-kernel inverse.
def rank_data(n):
    s, d = n-1, (n-1)//2
    bits = (factorial(n) << n).bit_length()+2
    B = 1 << bits
    masks = [(1 << (bits*(d+1-j)))-1 for j in range(d+1)]
    f = [None]
    for a in range(1,n+1):
        acc, row = 0, []
        for j,m in enumerate(masks):
            acc = (acc + (1-B)*pow(1+j*(1-B),a-1,m+1)) & m
            row.append(acc)
        f.append(row)
    choose = [[comb(s-2*i,j-i) for i in range(j)] for j in range(d+1)]

    def extend(values,a):
        return [(v*w)&m for v,w,m in zip(values,f[a],masks)]
    def g_of(values):
        v = ((1-B)*sum(w << (bits*j) for j,w in enumerate(values))) & masks[0]
        g = []
        for row in choose:
            c = (v & (B-1))-sum(a*b for a,b in zip(row,g))
            assert 0 < c < factorial(n) + 1
            g.append(c)
            v >>= bits
        return tuple(g)
    def walk(left,low,p,values):
        yield p+(left,),g_of(extend(values,left))
        for a in range(low,left//2+1):
            yield from walk(left-a,a,p+(a,),extend(values,a))
    return dict(walk(n,1,(),[1]*(d+1)))

def sign_at(g,z):
    a,b = -z.numerator,z.denominator
    v, scale = g[-1],1
    for c in reversed(g[:-1]):
        scale *= b
        v = a*v+c*scale
    return (v>0)-(v<0)

def magroots(g):
    r = np.roots(tuple(map(float,reversed(g))))
    if any(v.real >= 0 or abs(v.imag)>1.e-9*abs(v.real) for v in r):
        return None
    return sorted(-v.real for v in r)

def separators(samples):
    roots = [(p,magroots(g)) for p,g in samples.items()]
    for p,r in roots:
        if r is None:
            return None,('isolate',p,samples[p])
    d = len(roots[0][1])
    cuts = []
    for j in range(1,d):
        lo,p = max((r[j-1],p) for p,r in roots)
        hi,q = min((r[j],p) for p,r in roots)
        if lo >= hi:
            return None,('compare roots',j,p,samples[p],q,samples[q])
        for k in range(180):
            den = 1 << k
            a = floor(lo*den)+1
            if a/den<hi:
                cuts.append(Fraction(a,den))
                break
        else:
            return None,('need finer isolation',j,p,q)
    return cuts,None

start = monotonic()
for n in [9]+list(range(21,46)):
    G = rank_data(n)
    if n == 9:
        assert G[(2,3,4)] == (1,123,1391,2422,366)
        assert G[(9,)] == (1,247,3771,7954,1385)
        assert G[(1,)*9] == (1,494,11616,34304,7936)
    samples = {p:g for p,g in G.items() if len(set(p))==1 or
               (len(set(p))==2 and (p[0]==1 or p[-1]-p[0]==1))}
    while True:
        cuts,problem = separators(samples)
        if problem:
            print("needs exact resolution",n,problem,flush=True)
            break
        failed = {p:g for p,g in G.items() if any(
            sign_at(g,z) != (-1)**j for j,z in enumerate(cuts,1))}
        if not failed:
            print(n,len(G),"strict common cuts",','.join(map(str,cuts)),
                  "elapsed",round(monotonic()-start,1),flush=True)
            break
        if failed.keys() <= samples.keys():
            print("numerical proposal failed exact test",n,next(iter(failed)),flush=True)
            problem = True
            break
        samples.update(failed)
    if problem or monotonic()-start>190:
        break
```
