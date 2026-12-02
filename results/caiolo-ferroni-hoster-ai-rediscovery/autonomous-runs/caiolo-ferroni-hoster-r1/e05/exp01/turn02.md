```python
from itertools import product
from functools import cache
from collections import Counter
from fractions import Fraction
from math import comb, prod

# Four fixed blocks (size, capacity), then two blocks (b,1),(c,1).
# The fixed slacks 1,2,4,5 realize every k=1,...,9 as a proper subset sum.
fixed = ((2,1),(4,2),(5,1),(7,2))
caps = (1,2,1,2,1,1)
B = 1 << 192
A = [(-1)**d * sum(B**h for h in range(d+1)) for d in range(18)]
rhs = [(-B)**d for d in range(18)]
F = [1]
for d in range(1,18):
    F.append(-sum(comb(d,j)*F[j]*A[d-j] for j in range(d)))
FA = [[F[j]*A[d-j] for j in range(d+1)] for d in range(18)]

def canonical(blocks):
    return tuple(sorted((1 if a == 1 else n,a) for n,a in blocks if a))

@cache
def upper(blocks):
    if not blocks:
        return 1
    r = sum(a for n,a in blocks)
    choices = [[(j,comb(n,j),(n-j,a-j)) for j in range(a)] + [(a,1,(0,0))]
               for n,a in blocks]
    z = rhs[r]
    for v in product(*choices):
        d = sum(j for j,w,b in v)
        if d:
            z -= A[d]*prod(w for j,w,b in v)*upper(canonical(b for j,w,b in v))
    return z

def decode(z,r):
    h = []
    for _ in range(r):
        z,v = divmod(z,B)
        h.append(v)
    assert z == 0 and h == h[::-1] and h[0] > 0
    g = []
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

def mask_terms(k):
    # For each possible first high flat, retain the binomial-basis indices
    # p,q of low-subflat choices in the two variable blocks.
    r = 8+k
    terms = []
    for mask in range(1,64):
        inside = [i for i in range(4) if mask >> i & 1]
        outside = [i for i in range(4) if not (mask >> i & 1)]
        ib,ic = mask >> 4 & 1,mask >> 5 & 1
        slack = sum(fixed[i][0]-fixed[i][1] for i in inside)
        if not (ib or ic) and slack < k:
            continue
        fixedrank = sum(caps[i] for i in inside)+ib+ic
        low = Counter()
        for v in product(*(range(fixed[i][0]+1) for i in inside)):
            e = sum(max(0,s-caps[i]) for i,s in zip(inside,v))
            if e < k:
                low[sum(v),e] += prod(comb(fixed[i][0],s) for i,s in zip(inside,v))
        weights = Counter()
        for v in product(*(range(caps[i]) for i in outside)):
            residual = [(fixed[i][0]-s,caps[i]-s) for i,s in zip(outside,v)]
            residual += [(1,1)]*(2-ib-ic)
            weights[sum(v)] += (prod(comb(fixed[i][0],s) for i,s in zip(outside,v))
                                * upper(canonical(residual)))
        C = {}
        for p,q in product(range(k*ib+1),range(k*ic+1)):
            e0 = max(0,p-1)+max(0,q-1)
            if e0 >= k:
                continue
            counts = Counter()
            for (j,e),cnt in low.items():
                if e+e0 < k:
                    counts[j+p+q] += cnt
            z = (sum(cnt*F[j]*rhs[r-j] for j,cnt in counts.items())
                 if mask == 63 else 0)
            for u,w in weights.items():
                d = k+fixedrank+u
                z -= w*sum(cnt*sum(comb(u,h)*FA[d][j+h] for h in range(u+1))
                           for j,cnt in counts.items())
            C[p,q] = z
        terms.append((slack,ib,ic,C))
    return terms

def samples(k):
    # For b>=k+1 each mask containing b is high regardless of b.
    # Its polynomial degree in b is at most k, since p<=k above.
    # The same holds independently for c.
    r = 8+k
    sizes = range(2,2*k+2)
    assert (2**(r-1))*(sum(n for n,a in fixed)+2*max(sizes))**r < B
    choose = {b:[comb(b,p) for p in range(k+1)] for b in sizes}
    vals = {(b,c):0 for b in sizes for c in sizes}
    for slack,ib,ic,C in mask_terms(k):
        for b in sizes:
            row = [0]*(k*ic+1)
            for (p,q),v in C.items():
                row[q] += choose[b][p]*v
            for c in sizes:
                if slack+ib*(b-1)+ic*(c-1) >= k:
                    vals[b,c] += sum(w*v for w,v in zip(choose[c],row))
    assert all(v == vals[c,b] for (b,c),v in vals.items())
    return {key:decode(v,r) for key,v in vals.items()}

def direct(b,c,k):
    ns = tuple(n for n,a in fixed)+(b,c)
    fs = {}
    for s in product(*(range(n+1) for n in ns)):
        e = sum(max(0,j-a) for j,a in zip(s,caps))
        if e < k or all(j<a or j==n for j,a,n in zip(s,caps,ns)):
            fs[s] = sum(s)-max(0,e-k)
    P = {}
    for s in sorted(fs,key=fs.get,reverse=True):
        P[s] = rhs[fs[ns]-fs[s]]-sum(
            A[fs[t]-fs[s]]*z*prod(comb(n-i,j-i) for n,i,j in zip(ns,s,t))
            for t,z in P.items() if all(i<=j for i,j in zip(s,t)))
    return decode(P[(0,)*6],fs[ns])

def newton(k,V):
    # Replace each large-coordinate ray by its forward differences at k+1.
    # The basis functions on that ray are binom(b-k-1,i), all nonnegative.
    def transform(v):
        head = v[:k-1]
        tail = v[k-1:]
        while tail:
            head.append(tail[0])
            tail = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(tail,tail[1:])]
        return head
    S = range(2,2*k+2)
    rows = [transform([V[b,c] for c in S]) for b in S]
    cols = [transform(list(col)) for col in zip(*rows)]
    allpolys = {v for col in cols for v in col if any(v)}
    base = {V[b,c] for b in range(2,k+2) for c in range(2,k+2)}
    return allpolys,base

def value(g,q):
    if q is None:
        return (-1)**(len(g)-1)*g[-1]
    a,b = -q.numerator,q.denominator
    z,bp = g[-1],1
    for v in reversed(g[:-1]):
        bp *= b
        z = z*a+v*bp
    return z

def certify(polys,base):
    d = len(next(iter(base)))-1
    def orientation(q):
        vals = [value(g,q) for g in polys]
        if min(vals)>=0 and all(value(g,q)>0 for g in base):
            return 1
        if max(vals)<=0 and all(value(g,q)<0 for g in base):
            return -1
        return 0
    grid = sorted({Fraction(j,8)*Fraction(2)**i for i in range(-23,9)
                   for j in range(8,16)})
    runs = []
    for q in grid:
        s = orientation(q)
        if s:
            if not runs or runs[-1][0]!=s:
                runs.append((s,[]))
            runs[-1][1].append(q)
    if (orientation(Fraction(0))!=1 or orientation(None)!=(-1)**d
        or [s for s,qs in runs]!=[(-1)**i for i in range(d+1)]):
        return None,[(s,str(qs[0]),str(qs[-1])) for s,qs in runs]
    points = [Fraction(0)]+[min(qs,key=lambda q:(q.denominator,q.numerator))
                             for s,qs in runs[1:-1]]+[None]
    margins = [min((-1)**i*value(g,q) for g in base) for i,q in enumerate(points)]
    return [str(q) if q is not None else "inf" for q in points],margins

for k in range(1,10):
    V = samples(k)
    if k==1:
        assert V[2,3] == direct(2,3,1)
    polys,base = newton(k,V)
    points,details = certify(polys,base)
    print("k",k,"rank",8+k,"distinct nonzero Newton polynomials",len(polys),
          "separators",points,"base margins" if points else "sign runs",details,flush=True)
    if k in (5,6,7):
        print("  b=8,c=11 gamma",V[8,11],flush=True)
```
