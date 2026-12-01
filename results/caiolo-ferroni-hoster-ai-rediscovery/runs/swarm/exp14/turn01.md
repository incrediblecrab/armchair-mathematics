```python
from itertools import combinations
from collections import Counter
from math import comb, factorial, gcd
from time import monotonic

start = monotonic()
T = 36
edges = list(combinations(range(5), 2))
p, q = (0, 1), (2, 3)
edges = [e for e in edges if e not in (p, q)] + [p, q]
cols = [31 ^ (1 << u) ^ (1 << v) for u, v in edges]

def rank(mask):
    piv = [0]*5
    for j, v in enumerate(cols):
        if mask >> j & 1:
            while v:
                k = v.bit_length()-1
                if not piv[k]:
                    piv[k] = v
                    break
                v ^= piv[k]
    return sum(bool(v) for v in piv)

rk = [rank(m) for m in range(1024)]
assert rk[-1] == 5
perms = []
for flip1 in (0, 1):
    for flip2 in (0, 1):
        perm = [flip1, 1-flip1, 2+flip2, 3-flip2, 4]
        perms.append([edges.index(tuple(sorted((perm[u], perm[v])))) for u,v in edges[:8]])
def image(s, perm):
    return sum(1 << perm[k] for k in range(8) if s >> k & 1)

rep = [min(image(s, g) for g in perms) for s in range(256)]
reps = sorted(set(rep), key=lambda s:(s.bit_count(), s))
N = len(reps)
idx = {s:h for h,s in enumerate(reps)}
sub = []
for s in reps:
    sub.append(list(Counter(idx[rep[t]] for t in range(s) if (s&t)==t).items()))

cyc = {}
for i in range(3):
    for j in range(3):
        data = []
        for s in reps:
            m = s | (256 if i else 0) | (512 if j else 0)
            singles = s | (256 if i==1 else 0) | (512 if j==1 else 0)
            ok = all(rk[m] == rk[m^(1<<e)] for e in range(10) if singles >> e & 1)
            data.append((ok, s.bit_count()-rk[m]))
        cyc[i,j] = data

# Pack integer polynomials in a radix exceeding twice every possible signed
# coefficient sum: at most 2^n children, each contributing at most 2^n n!.
n = T+8
bits = 2*n + factorial(n).bit_length()+3
B = 1 << bits
mask = B-1
half = B//2
def unpack(v, k):
    out = []
    for _ in range(k):
        c = v & mask
        if c >= half:
            c -= B
        out.append(c)
        v = (v-c) >> bits
    assert v == 0
    return out

def pack(cs):
    v = 0
    for c in reversed(cs):
        v = (v << bits)+c
    return v

def signed_H(u, r):
    # U = sum of (-1)^m H_child over proper cyclic subtypes with weights.
    # Propositions 4.6-4.7 and palindromicity give
    # (1-x)(-1)^r H = x^r U(1/x)-U(x).
    c = unpack(u, r+1)
    h = []
    v = 0
    for k in range((r+1)//2):
        v += c[r-k] - c[k]
        h.append(v)
    return pack(h + (h[::-1] if r%2==0 else h[-2::-1]))

def gamma(h):
    d = len(h)-1
    out = []
    for k in range(d//2+1):
        out.append(h[k]-sum(c*comb(d-2*j,k-j) for j,c in enumerate(out)))
    assert all(c > 0 for c in out)
    assert h == h[::-1]
    return out

def primitive(f):
    while f and f[-1] == 0:
        f.pop()
    if not f:
        return []
    d = gcd(*f)
    return [v//d for v in f]

def negrem(f,g):
    # Cancel leading terms with positive multipliers, preserving Sturm signs.
    u = f[:]
    while u and len(u) >= len(g):
        a,b = abs(g[-1]), u[-1]*(1 if g[-1]>0 else -1)
        d = gcd(a,b)
        a,b = a//d,b//d
        k = len(u)-len(g)
        u = [a*v for v in u]
        for j,c in enumerate(g):
            u[k+j] -= b*c
        u = primitive(u)
    return [-v for v in u]

def variations(values):
    signs = [v>0 for v in values if v]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def sturm(g):
    seq = [primitive(g[:]), primitive([j*g[j] for j in range(1,len(g))])]
    while len(seq[-1])>1:
        rem = negrem(*seq[-2:])
        if not rem:
            break
        seq.append(rem)
    left = variations([f[-1]*(-1)**(len(f)-1) for f in seq])
    right = variations([f[0] for f in seq])
    return left,right,len(seq[-1])-1

def add_scaled(dst, src, w):
    for h,v in enumerate(src):
        dst[h] += w*v

hist = []
results = {}
for b in range(T//2+1):
    row, zrow = [], []
    for a in range(T-b+1):
        prev_b = [0]*N
        for l in range(b):
            add_scaled(prev_b, hist[l][a], comb(b,l))
        prev_a = [0]*N
        for k in range(a):
            add_scaled(prev_a, zrow[k], comb(a,k))
        hs, zs = [], []
        for t,(ok,off) in enumerate(cyc[min(a,2),min(b,2)]):
            u = sum(w*hs[h] for h,w in sub[t])
            r = off+a+b
            v = (1 if r==0 else signed_H(prev_a[t]+prev_b[t]+u,r)) if ok else 0
            hs.append(v)
            zs.append(u+v)
        zrow.append(zs)
        row.append([u+v for u,v in zip(prev_a,zs)])
        if a>=b>=1 and a+b>=8:
            r = a+b+3
            h = unpack((-1)**r*hs[-1],r)
            assert h[0] == 17*a*b + 14*(a+b)+6, (a,b,h)
            results[a,b] = gamma(h)
    hist.append(row)

total_cases = 0
for t in range(8,T+1):
    order = list(dict.fromkeys([t//2,1]+list(range(2,t//2+1))))
    for b in order:
        a = t-b
        g = results[a,b]
        v,w,k = sturm(g)
        if v-w != len(g)-1 or k:
            print("REVIEW", (a,b), "gamma ascending", g, "variations and gcd degree", (v,w,k), flush=True)
            raise SystemExit
        total_cases += 1
        if t==8:
            print("split", (a,b), "gamma ascending", g, "V(-inf),V(0)", (v,w))
    if t in (8,16,24,32,36):
        print("total",t,"splits",len(order),"gamma degree",(t+2)//2,
              "extreme/balanced constants",results[t-1,1][0],results[t-t//2,t//2][0])
print("COMPLETE",total_cases,"cases; all gamma zeros simple and strictly negative;",
      N,"ordinary mask orbits;",round(monotonic()-start,2),"seconds")
```
