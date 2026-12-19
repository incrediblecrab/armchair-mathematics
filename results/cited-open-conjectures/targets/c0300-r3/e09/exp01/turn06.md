```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import lcm
import numpy as np
from scipy.optimize import linprog

# Does an arbitrary (8:3)-coloring survive the mirror join? Test the stronger
# requirement that a fixed-point-free involution relabels the second copy.
def matchings(V):
    if not V:
        yield ()
    else:
        x = V[0]
        for j in range(1,len(V)):
            for rest in matchings(V[1:j]+V[j+1:]):
                yield ((1<<x)|(1<<V[j]),)+rest

M = list(matchings(tuple(range(8))))
C = [sum(1<<v for v in S) for S in combinations(range(8),3)]
safe = {c:sum(1<<i for i,m in enumerate(M) if all(e&c != e for e in m))
        for c in C}
hist = Counter()
least = len(M)
for A,B,C1 in combinations_with_replacement(C,3):
    number = (safe[A]&safe[B]&safe[C1]).bit_count()
    least = min(least,number)
    hist[(A^B^C1).bit_count()] += 1
    assert number > 0
print("8:3 palette triples with repetition, by odd colors:",dict(sorted(hist.items())),
      "perfect matchings tested",len(M),"minimum number that work",least,flush=True)

# Test the same parity hypothesis on entire classes of nontight pieces:
# graphs equipped with an (a:b)-coloring.  A port gets a b-subset of [a].
# c[h] counts palette colors occurring at exactly the ports encoded by h.
def types(a,b):
    for t in range(b+1):
        for ab,ac,bc in combinations_with_replacement(range(b-t+1),3):
            c = [0,b-t-ab-ac,b-t-ab-bc,ab,b-t-ac-bc,ac,bc,t]
            c[0] = a-sum(c[1:])
            if min(c)>=0:
                yield tuple(c)

def profiles(c,b):
    z = [0]*8
    suffix = [sum(c[i:]) for i in range(9)]
    def gen(i,left):
        if i==8:
            yield tuple(z)
            return
        for s in range(max(0,left-suffix[i+1]),min(c[i],left)+1):
            z[i] = s
            yield from gen(i+1,left-s)
    yield from gen(0,b)

def ivec(values):
    q = [F(float(x)).limit_denominator(10**7) for x in values]
    d = lcm(*(x.denominator for x in q))
    return d,np.array([int(x*d) for x in q],dtype=object)

def template(a,b,c):
    # A column chooses a port trace T and a uniform palette color of type h.
    # Take the indicated ports, plus all nonports containing the sampled color
    # whose palette meets the palette of EACH indicated port. This is always
    # independent: the nonports share a color, and adjacent palettes are disjoint.
    pairwise = [not (T&i==i) or any(c[h] and h&i==i for h in range(8))
                for T in [] for i in (3,5,6)]
    traces = [T for T in range(8) if all(
        T&i!=i or any(c[h] and h&i==i for h in range(8)) for i in (3,5,6))]
    J = [(T,h) for T in traces for h in range(8) if c[h]]
    den = lcm(*(s for s in c if s))
    eq = np.array([[1]*len(J)]+[[(T>>v)&1 for T,h in J] for v in range(3)],
                  dtype=np.int64)
    rows = []
    for z in profiles(c,b):
        met = 0
        for i,k in enumerate(z):
            if k:
                met |= i
        rows.append([z[h]*(den//c[h]) if T&~met==0 else 0 for T,h in J])
    B = np.array(rows,dtype=np.int64)
    obj = np.array([T.bit_count()%2 for T,h in J],dtype=np.int64)
    r = linprog(-obj,A_eq=eq,b_eq=[1,3/8,3/8,3/8],
                A_ub=-B,b_ub=np.full(len(B),-3*den/8),method="highs-ds")
    assert r.success,r.message
    sel = np.flatnonzero(r.x>0)
    d,x = ivec(r.x[sel])
    assert min(x)>=0 and list(8*(eq[:,sel]@x))==[8*d,3*d,3*d,3*d]
    assert all(v>=3*den*d for v in 8*(B[:,sel]@x))
    val = F(int(obj[sel]@x),d)
    e,y = ivec(np.r_[-r.eqlin.marginals,-r.ineqlin.marginals])
    assert min(y[4:])>=0
    assert np.all(y[:4]@eq-y[4:]@B >= e*obj.astype(object))
    assert F(int(8*y[0]+3*sum(y[1:4])-3*den*sum(y[4:])),8*e)==val
    return val,(d,[(J[j],int(k)) for j,k in zip(sel,x)])

for a,b in [(5,2),(8,3),(13,5),(21,8)]:
    hist = Counter()
    best = None
    for c in types(a,b):
        val,cert = template(a,b,c)
        hist[val] += 1
        if best is None or val<best:
            best,example = val,(c,cert)
    print("palette",a,b,"port types",sum(hist.values()),
          "exact template optima",{str(k):v for k,v in sorted(hist.items())},
          "minimum",best,"example (type counts, denominator, ((trace,color type),mass))",
          example,flush=True)
```
