```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import gcd, prod
import numpy as np

def spanmask(vs):
    return sum(1 << (v-1) for v in vs if v)

def binary_geometry(d):
    n = (1 << d)-1
    levels = [[(0,)]]
    for e in range(d):
        levels.append([s + tuple(x ^ v for x in s) for s in levels[-1]
                       for v in range(1, n+1) if v not in s])
    spaces = []
    for e, level in enumerate(levels):
        seen = set()
        for emb in level:
            y = spanmask(emb)
            if y in seen:
                continue
            seen.add(y)
            loc = {0: 0}
            for i, v in enumerate(emb[1:]):
                loc.update({a | (1 << (v-1)): b | (1 << i) for a,b in loc.items()})
            spaces.append((e, y, loc))
    group = np.array(levels[-1], dtype=np.int32)
    def lut(lo, hi):
        arr = np.zeros((1 << (hi-lo), len(group)), dtype=np.uint16)
        for m in range(1, len(arr)):
            bit = m & -m
            arr[m] = arr[m-bit] | (1 << (group[:,lo+bit.bit_length()] - 1))
        return arr
    cut = (n+1)//2
    low, high = lut(0,cut), lut(cut,n)
    def images(m):
        return low[m & ((1<<cut)-1)] | high[m>>cut]
    code = np.zeros(1<<n, dtype=np.int32)
    for m in range(1,len(code)):
        b = m & -m
        code[m] = code[m-b] + 3**(b.bit_length()-1)
    ids = np.full(3**n, -1, dtype=np.int32)
    allbits = (1<<n)-1
    hyps = [y for e,y,_ in spaces if e == d-1]
    spanning = [not any((m & ~y)==0 for y in hyps) for m in range(1<<n)]
    states = []
    usedF = np.zeros(1<<n, dtype=bool)
    for f in range(1<<n):
        if usedF[f]:
            continue
        fi = images(f)
        usedF[fi] = True
        cfi = code[fi]
        comp = allbits ^ f
        t = comp
        while True:
            if spanning[f|t] and ids[int(code[f])+2*int(code[t])] < 0:
                ids[cfi + 2*code[images(t)]] = len(states)
                states.append((f,t))
            if not t:
                break
            t = (t-1) & comp
    labelled = sum((1<<m.bit_count())-1 for m in range(1<<n) if spanning[m])
    assert np.count_nonzero(ids>=0) == labelled + sum(spanning)
    return spaces,code,ids,states,labelled

geom = [binary_geometry(d) for d in range(5)]
off = [sum(len(geom[i][3]) for i in range(d)) for d in range(6)]
meta = [(d,f,t) for d in range(5) for f,t in geom[d][3]]
links = []
for d,f,t in meta:
    counter = Counter()
    for e,y,loc in geom[d][0]:
        fy,ty = loc[f&y],loc[t&y]
        zs,code,ids,_,_ = geom[e]
        for zdim,z,_ in zs:
            if not fy and zdim != e:
                continue
            child = int(ids[int(code[fy])+2*int(code[ty&z])])
            if child >= 0:
                counter[(off[e]+child, e-zdim)] += 1
    links.append(tuple((i,h,m) for (i,h),m in counter.items()))
print("binary labelled admissible colorings:", geom[4][4],
      "orbits:", sum(bool(f) for f,t in geom[4][3]),
      "orbits by number of full points:", sorted(Counter(f.bit_count() for f,t in geom[4][3] if f).items()),
      flush=True)

def prim(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    g = gcd(*a)
    return [v//g for v in a]

def sturm_chain(p):
    seq = [prim(list(p))]
    der = prim([i*p[i] for i in range(1,len(p))])
    if not der:
        return seq
    seq.append(der)
    while True:
        a,b = list(seq[-2]),seq[-1]
        while len(a)>=len(b):
            shift = len(a)-len(b)
            c, babs = a[-1]*(1 if b[-1]>0 else -1), abs(b[-1])
            a = prim([babs*x - (c*b[i-shift] if i>=shift else 0) for i,x in enumerate(a)])
        if not a:
            return seq
        seq.append([-x for x in a])

def exact_roots(p):
    seq = sturm_chain(p)
    g = seq[-1]
    if len(g)>1:
        a = prim(list(p))
        out = [0]*(len(a)-len(g)+1)
        while len(a)>=len(g):
            i = len(a)-len(g)
            out[i],rem = divmod(a[-1],g[-1])
            assert rem == 0
            for j,v in enumerate(g):
                a[i+j] -= out[i]*v
            while a and not a[-1]:
                a.pop()
        assert not a
        seq = sturm_chain(out)
    def var(s):
        s = [x>0 for x in s if x]
        return sum(a!=b for a,b in zip(s,s[1:]))
    vminus = var([b[-1]*(-1)**(len(b)-1) for b in seq])
    vzero = var([b[0] for b in seq])
    return len(seq[0])-1, vminus-vzero
assert exact_roots([4,12,13,6,1]) == (2,2)
assert exact_roots([1,0,1]) == (2,0)

K = 12
q = 2
@lru_cache(None)
def gauss(n,j):
    if not 0<=j<=n:
        return 0
    if not j:
        return 1
    return gauss(n-1,j-1) + q**j*gauss(n-1,j)

# Each gamma coefficient counts a subset of saturated flags, bounded by
# the ambient flag count. Kronecker packing therefore decodes without carry.
flagbound = prod((q**i-1)//(q-1) for i in range(1,4+K+1))
bits = flagbound.bit_length()+1
B = 1<<bits
D = [1,1]
for c in range(2,4+K+1):
    D.append(D[-1]-B*D[-2])  # gamma of 1+x+...+x^c at B
A = [[0]*len(meta) for _ in range(K+1)]
A[0][0] = 1
best = None
for k in range(K+1):
    for d in range(5):
        @lru_cache(None)
        def weights(e,h):
            out = []
            for j in range(k+1):
                c = k+d-j-e
                if c<=0 or h>k-j:
                    continue
                count = gauss(k,j)*prod(q**(k-j)-q**a for a in range(h))
                signcount = count if c%2 else -count
                out.append((j,signcount*D[c],signcount*D[c-1]))
            return out
        @lru_cache(None)
        def contribution(child,h):
            e = meta[child][0]
            vals = [(A[j][child],wa,wh) for j,wa,wh in weights(e,h) if A[j][child]]
            return sum(a*wa for a,wa,wh in vals),sum(a*wh for a,wa,wh in vals)
        polys = {}
        for i in range(off[d],off[d+1]):
            _,f,t = meta[i]
            if (not f and k) or (not d and not k):
                continue
            a = v = 0
            for child,h,m in links[i]:
                wa,wh = contribution(child,h)
                a += m*wa
                v += m*wh
            A[k][i] = a
            assert a>0 and v>0
            if d==4 and k>=2:
                p = []
                while v:
                    p.append(v & (B-1))
                    v >>= bits
                assert len(p)==(d+k-1)//2+1 and all(0<u<=flagbound for u in p)
                polys.setdefault(tuple(p),(f,t))
        if polys:
            hist = Counter()
            for p,(f,t) in polys.items():
                sd,neg = exact_roots(p)
                hist[(len(p)-1,sd,neg)] += 1
                if sd!=neg:
                    print("FAIL: rank, full mask, thin mask, gamma, squarefree degree, negative roots:",
                          k+4,f,t,p,sd,neg,flush=True)
                    raise SystemExit
                if k==2:
                    a,b,c = p
                    ratio = Fraction(4*a*c,b*b)
                    if best is None or ratio>best[0]:
                        best = (ratio,f,t,p)
            print("rank",k+4,"distinct gamma => (degree,squarefree degree,negative roots):",
                  dict(hist),flush=True)
            if k==2:
                print("maximum rank-6 4AC/B^2; masks bit (u-1), gamma constant first:",best,flush=True)
        weights.cache_clear()
        contribution.cache_clear()
```
