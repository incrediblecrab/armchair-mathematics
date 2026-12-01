```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb
import sympy as sp

z = sp.symbols("z")
fac = sp.Poly(z**11-1, z, modulus=3).factor_list()[1]
g = next(p for p,e in fac if p.degree()==5)
gen = [int(g.nth(i)) for i in range(6)]
hexads = set()
for msg in product(range(3), repeat=6):
    v = [0]*11
    for i,a in enumerate(msg):
        for j,b in enumerate(gen):
            v[i+j] += a*b
    v.append(-sum(v))
    mask = sum(1<<i for i,a in enumerate(v) if a%3)
    if mask.bit_count()==6:
        hexads.add(mask)
fives = Counter(h^(1<<i) for h in hexads for i in range(12) if h>>i&1)
assert len(hexads)==132 and len(fives)==comb(12,5) and set(fives.values())=={1}

tag = [(m.bit_count(),m in hexads) for m in range(4096)]
def rw(T):
    n,h = T
    return 5 if h else min(n,6)

profiles = {}
for m,T in enumerate(tag):
    flat = all(rw(tag[m|1<<i])>rw(T) for i in range(12) if not m>>i&1)
    assert flat == (T[0]<=4 or T[1] or T[0]==12)
    sub = Counter()
    b = m
    while True:
        sub[tag[b]] += 1
        if not b: break
        b = (b-1)&m
    assert profiles.setdefault(T,sub)==sub

states = []
for d in range(7):
    for p in ([0] if d<=1 else [0,1] if d<6 else [1]):
        for T in profiles:
            n,h = T
            if (n-rw(T)<6-d if d<6 else n<=4 or h or n==12):
                states.append((d+n if d<6 else 6+rw(T),d,p,T))
states.sort()
assert states[-1][0]==12

def flag_gamma(Q):
    @cache
    def gauss(d,k):
        if not 0<=k<=d: return 0
        if k==0 or k==d: return 1
        return gauss(d-1,k-1)+Q**k*gauss(d-1,k)
    flags = []
    for r,d,p,T in states:
        f = [0]*(1<<max(0,r-1))
        f[0] = 1
        for (s,k,c,U),v in zip(states,flags):
            if s==0 or s>=r or k>d: continue
            num_y = profiles[T][U]
            if not num_y: continue
            through = gauss(d-1,k-1) if p else 0
            mult = num_y*(through if c else gauss(d,k)-through)
            if not mult: continue
            offset = 1<<(s-1)
            for i,a in enumerate(v):
                f[offset+i] += mult*a
        flags.append(f)
    h = flags[-1][:]
    for j in range(11):
        b = 1<<j
        for i in range(2048):
            if i&b: h[i] -= h[i^b]
    out = [0]*6
    for S in range(1<<10):
        if not S & (S<<1):
            out[S.bit_count()] += h[2047^S]
    return out

# Independent Theorem 4.9 reconstruction; interpolate directly in z=q-2.
rows = [flag_gamma(q) for q in range(2,18)]
C = sp.Matrix([[i**j for j in range(16)] for i in range(16)]).inv()*sp.Matrix(rows)
assert all(a.is_Integer for a in C)
C = [[int(a) for a in C.row(j)] for j in range(16)]
assert [sum(row[k]*62**j for j,row in enumerate(C)) for k in range(6)] == flag_gamma(64)
print("generator ascending",gen,"flat types",len(states),"gamma(q=2)",C[0],
      "gamma leading in q",C[-1],flush=True)

# Look for a single set of rational root separators for the entire parameter ray.
def signed_min(num,den,sign):
    v = [sign*sum(a*num**k*den**(5-k) for k,a in enumerate(row)) for row in C]
    return min(v), v.index(min(v))
print("minimum shifted coefficients after sign and denominator clearing:")
for n,d,s in [(0,1,1),(-1,128,-1),(-1,16,1),(-1,3,-1),(-1,1,1)]:
    print((n,d,s),signed_min(n,d,s))
print("leading t coefficient min",min(row[5] for row in C))
```
