```python
from functools import cache
from math import lcm, prod
from fractions import Fraction

# Bit i represents proper rank i+1. W is Theorem 4.9 composed with
# inclusion-exclusion from flag f to flag h.
W = [[0]*64 for _ in range(4)]
for s in range(32):
    if s & (s << 1):
        continue
    d = 63 ^ s
    for t in range(64):
        if (t & d) == t:
            W[s.bit_count()][t] += (-1)**(d.bit_count()-t.bit_count())

@cache
def gb(q, n, k):
    if n < k:
        return 0
    return prod(q**n-q**i for i in range(k)) // prod(q**k-q**i for i in range(k))

def gamma(q,n,c):
    f = [1]*64
    for t in range(1,64):
        b = t.bit_length()
        u = t ^ (1 << (b-1))
        a = u.bit_length()
        f[t] = (f[u]*gb(q,n-a,b-a) if u else gb(q,n,b)-gb(q,n-c,b))
    return [sum(x*y for x,y in zip(row,f)) for row in W]

def mul(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j] += x*y
    return v

def disc(a,b,c,d):
    terms = [(1,[b,b,c,c]),(-4,[a,c,c,c]),(-4,[b,b,b,d]),
             (-27,[a,a,d,d]),(18,[a,b,c,d])]
    out = [0]*25
    for k,ps in terms:
        p = [k]
        for h in ps:
            p = mul(p,h)
        for i,v in enumerate(p):
            out[i] += v
    return out

@cache
def lagrange(q):
    nodes = [q**i-1 for i in range(7)]
    den = [prod(x-y for y in nodes if y!=x) for x in nodes]
    L = lcm(*den)
    rows = []
    for x,k in zip(nodes,den):
        p = [L//k]
        for y in nodes:
            if y!=x:
                p = mul(p,[-y,1])
        rows.append(p)
    return rows

def evalp(p,x):
    v = 0
    for a in reversed(p):
        v = v*x+a
    return v

qs = [2,3,4,5,7,8,9,11,13,16,19,23,25,32,49,64,101,256]
for q in qs:
    unresolved = []
    certified = 0
    # Look for common rational sign separators in the scaled variable y/q.
    probes = range(1,129)
    neg, pos = set(probes), set(probes)
    L = lagrange(q)
    for c in range(1,17):
        n0 = max(7,c+1)
        vals = [gamma(q,n0+i,c) for i in range(7)]
        polys = [[sum(L[i][j]*vals[i][k] for i in range(7))
                  for j in range(7)] for k in range(4)]
        D = disc(*polys)  # positive common scaling of the discriminant
        if D[0] > 0 and min(D) >= 0:
            certified += 1     # all s=q^(n-n0)-1 >= 0
        else:
            unresolved.append(c)
        for i,g in enumerate(vals + [gamma(q,n0+48,c)]):
            dd = disc(*([a] for a in g))[0]
            if dd < 0:
                print("COUNTEREXAMPLE q,n,c,gamma,disc:",q,n0+(i if i<7 else 48),c,g,dd)
                raise SystemExit
            if (q,n0+i,c)==(2,7,1):
                print("Example q,n,c,gamma,disc:",q,n0+i,c,g,dd)
            signs = {j:sum(g[k]*(-q*j)**k*32**(3-k) for k in range(4))
                     for j in probes}
            neg.intersection_update(j for j in probes if signs[j]<0)
            pos.intersection_update(j for j in probes if signs[j]>0)
    # Choose the first negative band and the following positive band.
    firstneg = min(neg,default=129)
    rightpos = sorted(j for j in pos if j>firstneg)
    mids = sorted(j for j in neg if j<min(rightpos,default=130))
    bounds = lambda a: (str(Fraction(a[0],32)), str(Fraction(a[-1],32))) if a else None
    print("q",q,"all-n slices certified",certified,"unresolved c",unresolved,
          "sampled -y/q negative,positive bands",bounds(mids),bounds(rightpos))
```
