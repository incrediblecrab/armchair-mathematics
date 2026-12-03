```python
from collections import Counter, defaultdict
from itertools import product
from math import comb

zero = (0,)*9
def add(a,b):
    return tuple(x+y for x,y in zip(a,b))

# Coordinates (C0,C1,C2,L0,L1,L2,D0,D1,D2). Ptolemy gives
# r_i=p_(4i+1,4i+4)=(1+C_i(1+D_i)/L_i)/D_i,
# z_i=C_(i-1)r_i/C_(i+1), p_(4i+1,4i+5)=(1+z_i+z_i*z_(i+1))/C_i.
z = []
for i in range(3):
    terms = []
    for c,l,e in [(0,0,-1),(1,-1,-1),(1,-1,0)]:
        a = [0]*9
        a[(i-1)%3] += 1
        a[(i+1)%3] -= 1
        a[i], a[3+i], a[6+i] = c,l,e
        terms.append(tuple(a))
    z.append(terms)
factors = []
for i in range(3):
    shift = tuple(-int(j==i) for j in range(9))
    terms = [zero]+z[i]+[add(a,b) for a in z[i] for b in z[(i+1)%3]]
    factors.append(Counter(add(shift,a) for a in terms))

def expand(m):
    p = {zero:1}
    for i in range(3):
        for _ in range(m[i]):
            h = defaultdict(int)
            for a,x in p.items():
                for b,y in factors[i].items():
                    h[add(a,b)] += x*y
            p = h
    assert sum(p.values()) == 13**sum(m)
    return p

def table(m):
    w = {(0,0,0):1}
    for i in range(3):
        for _ in range(m[i]):
            h = Counter(w)
            for u,a in w.items():
                v = list(u)
                v[i] += 1
                h[tuple(v)] += a
                v[(i+1)%3] += 1
                h[tuple(v)] += a
            w = h
    return w

def choose(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def mixed(m,w,d,v,s1,s2):
    B, seq = {}, Counter()
    for t in range(m[0]+m[2]+1):
        u = (t,t+d[1],t+d[2])
        b = w.get(u,0)
        if not b:
            continue
        for n,k in zip(u,v):
            b *= choose(n,k)
        b *= choose(v[1],u[1]+s1)*choose(v[2],u[2]+s2)
        if b:
            B[t] = b
            for k in range(v[0]+1):
                seq[k-t] += b*comb(v[0],k)
    return B,seq

stats = Counter()
for m in product(range(3),repeat=3):
    w = table(m)
    groups = defaultdict(dict)
    for a,h in expand(m).items():
        groups[a[:6]+a[7:]][a[6]] = h
    stats["monomials"] += 1
    for key,actual in groups.items():
        v = tuple(-x for x in key[3:6])
        k = tuple(key[i]+m[i]-v[i] for i in range(3))
        assert sum(k)==0
        d = (0,-k[2],k[1])
        B,seq = mixed(m,w,d,v,*key[6:])
        assert dict(seq)==actual, (m,key,B,seq,actual)
        lo,hi = min(actual),max(actual)
        a = [actual.get(q,0) for q in range(lo,hi+1)]
        stats["isolated_slices" if v[0]==0 else "mixed_slices"] += 1
        if v[0]>0 and len(B)>1:
            stats["mixed_with_overlapping_contributions"] += 1
        stats["tested_interior_inequalities"] += max(0,len(a)-2)
        if 0 in a or any(y*y<x*z for x,y,z in zip(a,a[1:],a[2:])):
            print("FAIL",m,key,d,v,sorted(actual.items()))
            raise SystemExit
print("Direct Ptolemy expansion vs fiber formula, m in {0,1,2}^3:",dict(stats))

m,d,v,s1,s2 = (6,6,6),(0,0,0),(2,4,4),-4,-4
B,seq = mixed(m,table(m),d,v,s1,s2)
print("Mixed example:",m,d,v,s1,s2,"B(t):",sorted(B.items()),
      "actual (D0 exponent, coefficient):",sorted(seq.items()))
```
