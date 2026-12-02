```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="dual_cones_", dir=".")).resolve()
module = work / "cones.py"
module.write_text(r'''
from functools import lru_cache
from math import gcd
from struct import unpack
from time import monotonic

# A packed integer represents a polynomial in q, in radix 2^32.
# All beta coefficients are nonnegative by the insertion recurrence below.
# At q=1 their grand total is at most 7*11! < 2^32, including the AG seed.
BITS = 32
SEEDS = {"point": (1,), "AG": (1, 8, 28, 56, 14, 56, 84, 168)}

def mobius(f):
    b = list(f)
    h = 1
    while h < len(b):
        for i in range(len(b)):
            if i & h:
                b[i] -= b[i ^ h]
        h <<= 1
    return b

def lift(p, shift):
    # Equivalent positive form of flag splitting: insert a new smallest
    # letter after a letters, with weight Q^a. To have descents contained
    # in U, a must be 0 or in U. Deleting the letter then gives precisely
    # the projected flag constraints, including the merged rank.
    h = len(p)
    n = h.bit_length()
    out = [0] * (2*h)
    out[::2] = p
    z = n*shift
    for i, v in enumerate(p):
        out[h+i] += v << z
    for a in range(1, n):
        b = 1 << (a-1)
        z = a*shift
        for i in range(0, h, 2*b):
            j = 2*i+b
            for k in range(b):
                out[j+k] += (p[i+k] + p[i+b+k]) << z
    return out

def flag_split(f, Q):
    # Literal apex-prefix recurrence; independent check on lift().
    h = len(f)
    out = []
    for u in range(2*h):
        val = f[u >> 1]
        v = u
        while v:
            bit = v & -v
            low = 2*bit-1
            projected = ((u & low) | ((u & ~low) >> 1)) & (h-1)
            val += Q**bit.bit_length() * f[projected]
            v -= bit
        out.append(val)
    return out

@lru_cache(None)
def groups(k):
    top = (1 << (k-1))-1
    ans = [[] for _ in range((k-1)//2+1)]
    for s in range(1 << (k-2)):
        if not s & (s << 1):
            ans[s.bit_count()].append(top ^ s)
    return ans

def gamma(p, k):
    return tuple(sum(p[m] for m in g) for g in groups(k))

def digits(v):
    n = (v.bit_length()+31)//32
    return unpack("<%dI" % n, v.to_bytes(4*n, "little"))

def evaluate(dig, logq):
    return tuple(sum(c << (i*logq) for i,c in enumerate(row) if c)
                 for row in dig)

def primitive(a):
    g = gcd(*a)
    return [v//g for v in a] if g > 1 else a

def sturm(g):
    # Fast exact Sturm test. For consecutive degrees the negative remainder
    # below is multiplied by lc(b)^2, so no signs change. Positive leading
    # coefficients throughout give variations (d,0) at (-infty,+infty).
    # All coefficients of G are positive, excluding nonnegative roots.
    assert min(g) > 0
    d = len(g)-1
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1, d+1)])
    while len(b) > 1:
        u, v = b[-1], a[-1]
        z = a[-2]*u-v*b[-2]
        uv, uu = u*v, u*u
        c = [z*b[j] + (uv*b[j-1] if j else 0) - uu*a[j]
             for j in range(len(b)-1)]
        if c[-1] <= 0:
            import sympy as sp
            t = sp.Symbol("t")
            sf = sp.Poly.from_list(list(reversed(g)), t, domain="ZZ").sqf_part()
            return int(sf.count_roots(-sp.oo, 0)), int(sf.degree())
        a, b = b, primitive(c)
    return d,d

def newton(g):
    d = len(g)-1
    return all(i*(d-i)*g[i]**2 >= (i+1)*(d-i+1)*g[i-1]*g[i+1]
               for i in range(1,d))

@lru_cache(32768)
def edge_test(lc):
    return sturm(lc)

def families(seed, e, rmax=11):
    p = mobius(SEEDS[seed])
    def walk(p, word, jumped):
        r = (len(p)).bit_length()
        if r >= 5 and (e == 1 or jumped):
            yield r,word,p
        if r < rmax:
            for a in ((0,1) if e == 1 else ((0,e) if jumped else (0,1,e))):
                yield from walk(lift(p, BITS*a), word+(a,), jumped or a == e)
    yield from walk(p, (), False)

def search(seed, e, logs=(1,2,4), rmax=11):
    start = monotonic()
    objs = polys = equalities = strict = repeated_edges = repeated_grid = 0
    degrees = [0]*6
    for r,w,p in families(seed,e,rmax):
        objs += 1
        for k in range(5,r+1):
            polys += 1
            dg = tuple(digits(v) for v in gamma(p,k))
            deg = [len(v)-1 for v in dg]
            lc = [v[-1] for v in dg]
            d = len(lc)-1
            degrees[d] += 1
            for i in range(1,d):
                diff = 2*deg[i]-deg[i-1]-deg[i+1]
                if diff < 0 or (diff == 0 and
                    i*(d-i)*lc[i]**2 < (i+1)*(d-i+1)*lc[i-1]*lc[i+1]):
                    print("ASYMPTOTIC NEWTON HIT",seed,e,w,k,deg,lc,i,flush=True)
                    return
                equalities += diff == 0
                strict += diff > 0
            j = 0
            while j < d:
                end = j+1
                while end < d and deg[end+1]-deg[end] == deg[j+1]-deg[j]:
                    end += 1
                if end > j+1:
                    n,sf = edge_test(tuple(lc[j:end+1]))
                    if n < sf:
                        print("NONREAL LIMIT EDGE",seed,e,w,k,deg,lc,j,end,flush=True)
                        return
                    repeated_edges += sf < end-j
                j = end
            for h in logs:
                g = evaluate(dg,h)
                passed = newton(g)
                n,sf = sturm(g)
                if not passed or n < sf:
                    print("CONCRETE HIT: seed,e,word,trank,log2(q),G,Newton,roots,sqfdeg",
                          seed,e,w,k,h,g,passed,n,sf,flush=True)
                    return
                repeated_grid += sf < d
            if seed == "AG" and w == (1,0,1,0,e,0,e) and k == 9:
                print("checkpoint",seed,e,w,k,"q=2",evaluate(dg,1),
                      "q-degrees",deg,"leading",lc,flush=True)
    print("DONE",seed,e,"words",objs,"G families",polys,"by degree",degrees,
          "degree second differences (zero,positive)",(equalities,strict),
          "repeated edge/grid counts",(repeated_edges,repeated_grid),
          "tested log2(q)",logs,"seconds",round(monotonic()-start,2),flush=True)
''', encoding="ascii")

import sys
sys.path.insert(0, str(work))
import cones as C

print("reusable module:", module, flush=True)
for seed, ops in (("point",(0,1,0,2,0,2,2,0,2,0)), ("AG",(1,0,1,0,3,0,3))):
    f = list(C.SEEDS[seed])
    b = C.mobius(f)
    for a in ops:
        f = C.flag_split(f,1 << a)
        b = C.lift(b,a)
        assert C.mobius(f) == b
print("Literal projected-flag recurrence agrees on every mask of both check words through rank 11.", flush=True)
C.search("AG",8)
C.search("point",8)
```
