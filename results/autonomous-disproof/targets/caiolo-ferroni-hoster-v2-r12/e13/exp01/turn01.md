```python
import os, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="three_pairs_"))
print("work:", work, flush=True)
src = r'''
from itertools import product
from collections import Counter
from functools import lru_cache
from math import comb
import sympy as sp

def profiles(n):
    ans = set()
    for excess in product(range(n-5), repeat=6):
        if sum(excess) != n-6:
            continue
        p = tuple(sorted((1+excess[i], 1+excess[i+3]) for i in range(3)))
        ans.add(min(p, tuple(sorted((b,a) for a,b in p))))
    return sorted(ans)

def columns(p):
    A = [i for i,(a,b) in enumerate(p) for _ in range(a)]
    B = [i for i,(a,b) in enumerate(p) for _ in range(b)]
    edge = [(i,len(A)+j) for i,a in enumerate(A) for j,b in enumerate(B) if a != b]
    ordinary, exceptional = [], []
    counts = [0]*4
    for tail in product((1,2,3), repeat=len(A)+len(B)-1):
        v = (1,)+tail
        if any(v[i] == v[j] for i,j in edge):
            continue
        shared = len(set(v[:len(A)]) & set(v[len(A):]))
        counts[shared] += 1
        w = sum(c << (2*i) for i,c in enumerate(v))
        (exceptional if shared == 3 else ordinary).append(w)
    assert counts[2:] == [0,2]
    assert counts[0] == 2**len(A)+2**len(B)-2
    assert counts[1] == 2*sum((2**a-1)*(2**b-1) for a,b in p)
    return ordinary, exceptional, counts

# Two bits per F4 coordinate; 2^2 = 2+1 in the field.
EVEN = 0x55555555
def twice(x):
    l, h = x & EVEN, (x>>1) & EVEN
    return h | ((l^h)<<1)
T = [twice(x) for x in range(4**9)]
def mul(a,x):
    return (0,x,T[x],T[x]^x)[a]
inv = (0,1,3,2)
def project(x):
    a = x >> (2*((x.bit_length()-1)//2))
    return mul(inv[a],x)

def standard(points):
    piv = [None]*9
    k,extra = 0,[]
    for v in points:
        u = 0
        while v:
            j = (v.bit_length()-1)//2
            c = v>>(2*j)
            row = piv[j]
            if row is not None:
                v ^= row[0][c]
                u ^= row[1][c]
                continue
            unit = 1<<(2*k)
            a,b = mul(inv[c],v),mul(inv[c],u^unit)
            piv[j] = ((0,a,T[a],a^T[a]), (0,b,T[b],b^T[b]))
            k += 1
            break
        else:
            assert u
            extra.append(project(u))
    return k,tuple(sorted(extra))

def uniform_flags(k,m):
    out = []
    for mask in range(1<<max(0,k-1)):
        j, val = 0,1
        for h in range(1,k):
            if mask & (1<<(h-1)):
                val *= comb(m-j,h-j)
                j = h
        out.append(val)
    return tuple(out)

@lru_cache(None)
def product_paths(a,b):
    ans = []
    def walk(i,j,m,u,v):
        ans.append((m,u,v))
        for x in range(i,a+1):
            for y in range(j,b+1):
                if (x==i and y==j) or (x==a and y==b):
                    continue
                walk(x,y,m | 1<<(x+y-1),
                     u | (1<<(x-1) if 0<x<a else 0),
                     v | (1<<(y-1) if 0<y<b else 0))
    walk(0,0,0,0,0)
    return ans

@lru_cache(8192)
def product_flags(a,b,f,g):
    out = [0]*(1<<(a+b-1))
    for m,u,v in product_paths(a,b):
        out[m] += f[u]*g[v]
    return tuple(out)

def hypertraces(k,pts):
    m = len(pts)
    full = (1<<m)-1
    vals = [0]
    for j in range(k):
        lo = sum(((v>>(2*j))&1)<<i for i,v in enumerate(pts))
        hi = sum(((v>>(2*j+1))&1)<<i for i,v in enumerate(pts))
        a,b = lo | (hi<<m), hi | ((lo^hi)<<m)
        block = [v^a for v in vals]
        for v in block:
            yield full ^ ((v | (v>>m)) & full)
        if j+1<k:
            vals = vals + block + [v^b for v in vals] + [v^(a^b) for v in vals]

@lru_cache(150000)
def flags(k,ex):
    if not ex or k<=2:
        return uniform_flags(k,k+len(ex))
    support = [sum(1<<i for i in range(k) if (x>>(2*i))&3) for x in ex]
    part = 1
    while True:
        t = part
        for s in support:
            if s & part:
                part |= s
        if t==part:
            break
    if part != (1<<k)-1:
        pieces = []
        for bitmask in (part,((1<<k)-1)^part):
            ix = [i for i in range(k) if bitmask>>i&1]
            es = tuple(sorted(sum(((x>>(2*i))&3)<<(2*j) for j,i in enumerate(ix))
                              for x,s in zip(ex,support) if s&bitmask))
            pieces.append((len(ix),flags(len(ix),es)))
        (a,f),(b,g) = pieces
        return product_flags(a,b,f,g)
    if len(ex)==1:
        return uniform_flags(k,k+1)
    pts = [1<<(2*i) for i in range(k)] + list(ex)
    raw = Counter(hypertraces(k,pts))
    grouped = Counter()
    for mask,w in raw.items():
        if mask == 0:
            continue
        sel = []
        while mask:
            z = mask & -mask
            sel.append(pts[z.bit_length()-1])
            mask ^= z
        t,e = standard(sel)
        grouped[t,flags(t,e)] += w
    out = [0]*(1<<(k-1))
    for (t,f),w in grouped.items():
        # Include chains whose last flat is the whole trace (rank t).
        bit = 1<<(t-1)
        for mask,c in enumerate(f):
            out[mask] += w*c
            out[bit|mask] += w*c
    out[0] = 1
    for mask in range(1,len(out)):
        denom = (4**(k-mask.bit_length())-1)//3
        out[mask], rem = divmod(out[mask],denom)
        assert not rem
    return tuple(out)

Y = sp.Symbol('y')
def analyze(f,r):
    h = list(f[:1<<(r-1)])
    for i in range(r-1):
        for m in range(len(h)):
            if m>>i&1:
                h[m] -= h[m^(1<<i)]
    assert min(h)>=0
    gam = [0]*((r-1)//2+1)
    for s in range(1<<(r-2)):
        if not (s & (s<<1)):
            gam[s.bit_count()] += h[(len(h)-1)^s]
    q = sp.Poly.from_list(gam,Y,domain=sp.QQ)
    sf = q.sqf_part()
    zero = 0
    while q.eval(0)==0:
        q = q.exquo(sp.Poly(Y,Y,domain=sp.QQ))
        zero += 1
    if sf.eval(0)==0:
        sf = sf.exquo(sp.Poly(Y,Y,domain=sp.QQ))
    chain = sf.sturm()
    def variations(at):
        v = [sp.sign(p.LC())*(-1)**p.degree() if at==-sp.oo
             else sp.sign(p.LC()) if at==sp.oo else sp.sign(p.eval(at)) for p in chain]
        v = [a for a in v if a]
        return sum(a!=b for a,b in zip(v,v[1:]))
    v = tuple(variations(x) for x in (-sp.oo,0,sp.oo))
    ok = v[0]-v[1] == sf.degree()
    cuts = {7:(-5,-1),8:(-9,-2),9:(-20,-3,-sp.Rational(1,2))}[r]
    return gam,v,zero,ok,tuple(sp.sign(q.eval(c)) for c in cuts)
'''
(work/"study.py").write_text(src)
import sys
sys.path.insert(0,str(work))
from study import *

for n in (7,8,9):
    print("profiles", n, [(p,columns(p)[2]) for p in profiles(n)], flush=True)

start = time.monotonic()
for p in profiles(7):
    base,exc,_ = columns(p)
    for stage in range(3):
        pts = base+exc[:stage]
        k,e = standard(pts)
        assert k==7
        f = flags(k,e)
        print("profile,stage,#columns,flat counts,Q/Sturm/zero/pass/cuts:",
              p,stage,len(pts),[f[1<<i] for i in range(k-1)],
              analyze(f,7), "seconds",round(time.monotonic()-start,2),flush=True)
```
