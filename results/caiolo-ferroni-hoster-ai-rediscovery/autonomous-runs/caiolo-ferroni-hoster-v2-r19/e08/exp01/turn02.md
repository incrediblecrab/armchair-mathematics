```python
from functools import cache
from fractions import Fraction
from math import comb, factorial
from collections import defaultdict

# Split the pair-budget relaxation at its unrealizable long-line vertices.
# With a distinguished l-line and m=n-l outside points, every other k-line
# uses at least choose(k-1,2) pairs of outside points. These pairs are disjoint.
N = 72
bits = N + factorial(N).bit_length() + 2
X = 1 << bits
mask = X - 1

def rk(a,b):
    return min(3, min(a,2)+b)

@cache
def cyclic(a,b):
    s = rk(a,b)
    return (a == 0 or rk(a-1,b) == s) and (b == 0 or rk(a,b-1) == s)

@cache
def H(a,b):
    s = rk(a,b)
    if a and rk(a-1,b) < s:
        return H(a-1,b)
    if b and rk(a,b-1) < s:
        return H(a,b-1)
    r = a+b-s
    if not r:
        return 1
    buckets = [0]*(r+1)
    for u in range(a+1):
        ca = comb(a,u)
        for v in range(b+1):
            if (u != a or v != b) and cyclic(u,v):
                j = r-(u+v-rk(u,v))
                buckets[j] += ca*comb(b,v)*H(u,v)
    # (X-1) times QH=R, evaluated exactly with no coefficient overlap.
    t = ((X-1) << (bits*r)) * (-1)**r
    for j,w in enumerate(buckets):
        if w:
            t += (-1)**(j+1)*((w << (bits*(j+1)))-w)
    q, rem = divmod(t,X-1)
    assert rem == 0
    return q

@cache
def gamma(a,b):
    h = H(a,b)
    r = a+b-rk(a,b)
    D = max(r-1,0)
    p = [(h >> (bits*i)) & mask for i in range(D+1)]
    # By Thm 4.9 H(1) <= 2^N N!: chains inject into ordered label sequences.
    assert h >> (bits*(D+1)) == 0 and p == p[::-1]
    out = []
    for i in range(D//2+1):
        c = p[i]
        out.append(c)
        for j in range(D-2*i+1):
            p[i+j] -= c*comb(D-2*i,j)
    assert not any(p)
    return tuple(out)

def evalneg(p,t):
    a,b = -t.numerator,t.denominator
    v,B = p[-1],1
    for c in p[-2::-1]:
        B *= b
        v = a*v+B*c
    return v

def refgaps(U,n):
    d = len(U)-1
    ts = sorted({Fraction(j,16)*Fraction(2)**e
                 for e in range(-n-4,2*n.bit_length()+3) for j in range(16,32)})
    gaps, last = [], 0
    for t in ts:
        v = evalneg(U,t)
        sign = (v>0)-(v<0)
        if not sign:
            continue
        if sign != last:
            gaps.append([])
            last = sign
        gaps[-1].append(t)
    assert len(gaps) == d+1, (n,d,len(gaps))
    return [sorted(g,key=lambda t:abs(g.index(t)-(len(g)-1)/2))
            for g in gaps[1:-1]]

def solve(n):
    U = gamma(0,n)
    dl = {l:tuple(v-u for u,v in zip(U,gamma(l,n-l))) for l in range(3,n)}
    d = len(U)-1
    gaps = refgaps(U,n)
    zero = (1,0,0,0)   # (denominator, distinguished line or 0, second size, numerator)
    B = comb(n,2)
    L = (n+1)//2
    groups = {0:[zero]+[(comb(k,2),0,k,B) for k in range(3,L+1)]}
    for l in range(L+1,n):
        m = n-l
        groups[l] = [(1,l,0,0)]+[(comb(k-1,2),l,k,comb(m,2))
                                  for k in range(3,m+2)]

    @cache
    def vec(row):
        den,l,k,num = row
        return tuple(den*(u+(dl[l][i] if l else 0))+(num*dl[k][i] if k else 0)
                     for i,u in enumerate(U))

    @cache
    def values(t):
        return evalneg(U,t),{l:evalneg(v,t) for l,v in dl.items()}

    def value(t,row):
        u,vs = values(t)
        den,l,k,num = row
        return den*(u+vs.get(l,0))+num*vs.get(k,0)

    def certify(rows):
        if any(min(vec(row)[0],vec(row)[-1]) <= 0 for row in rows):
            return None
        cs = []
        for i,g in enumerate(gaps,1):
            sign = (-1)**i
            for t in g:
                if all(sign*value(t,row)>0 for row in rows):
                    cs.append(t)
                    break
            else:
                return None
        return cs

    rows = sum(groups.values(),[])
    cs = certify(rows)
    bad = [] if cs is not None else [l for l,rr in groups.items() if certify(rr) is None]
    if n in (8,13,N) and cs is not None:
        print("n",n,"common cuts (magnitudes)",*[str(t) for t in cs],flush=True)
        if n <= 13:
            mins = [min(vec(row)[0] for row in rows)]
            mins += [min((-1)**i*value(t,row) for row in rows) for i,t in enumerate(cs,1)]
            mins.append(min(vec(row)[-1] for row in rows))
            print("minimum signed denominator-cleared evaluations",mins)
    values.cache_clear()
    vec.cache_clear()
    return cs is not None, tuple(bad), len(rows)

assert gamma(0,7) == gamma(2,5)
assert tuple(u+7*(v-u) for u,v in zip(gamma(0,7),gamma(3,4))) == (13,58)
summary = defaultdict(list)
total = 0
for n in range(6,N+1):
    joint,bad,rows = solve(n)
    summary["joint" if joint else "separate" if not bad else "unresolved"].append(n)
    total += rows
    if bad:
        print("no certificate yet n, largest-line strata:",n,bad,flush=True)
    if n % 12 == 0:
        print("through",n,"vertex rows",total,flush=True)
print("classification",dict(summary),"total vertex rows",total)
```
