```python
from math import comb
from fractions import Fraction
from random import Random
from time import monotonic
from collections import Counter
import numpy as np

start = monotonic()
seeds = [
    ((9,8,7,6,5,3,1), (5,3,1)),
    ((16,15,14,8,6,5,3,1), (9,8,7)),
]

def diagram(L, M):
    return [(i,j) for i,a in enumerate(L)
            for j in range(i + (M[i] if i < len(M) else 0), i+a)]

def eligible(L, M):
    if not L or len(M) > len(L) or any(b >= a for a,b in zip(L,M)):
        return False
    # Nonempty consecutive rows must overlap in a column.
    return all(i + (M[i] if i < len(M) else 0) <= i+L[i+1]
               for i in range(len(L)-1))

def ideals(L, M, cap):
    cells = diagram(L,M)
    bit = {c:1 << i for i,c in enumerate(cells)}
    states = [0]
    for i,j in cells:
        pred = bit.get((i-1,j),0) | bit.get((i,j-1),0)
        b = bit[i,j]
        states += [s | b for s in states if s & pred == pred]
        if len(states) > cap:
            return None
    return cells, bit, states

def sweeps(cells, bit, states, skip=0):
    idx = {s:i for i,s in enumerate(states)}
    edges = []
    for i,j in cells:
        b = bit[i,j]
        if b == skip:
            continue
        succ = bit.get((i+1,j),0) | bit.get((i,j+1),0)
        required = succ | b
        hi = [k for k,s in enumerate(states) if s & required == b]
        lo = [idx[states[k] ^ b] for k in hi]
        if hi:
            edges.append((np.array(lo, dtype=np.intp), np.array(hi, dtype=np.intp)))
    return idx, edges

def kernel(L, M, cap=22000):
    data = ideals(L,M,cap)
    if data is None:
        return None
    cells, bit, states = data
    m = len(cells)
    mark = bit[0,L[0]-1]
    upset = sum(bit[i,j] for i,j in cells if j == L[0]-1)
    left = [s for s in states if not s & mark]
    right = [s for s in states if s & mark]
    ai, ae = sweeps(cells,bit,left,mark)
    bi, be = sweeps(cells,bit,right,mark)
    proj = np.array([ai[s & ~upset] for s in right], dtype=np.intp)
    a = np.zeros(len(left), dtype=object)
    b = np.zeros(len(right), dtype=object)
    a[ai[0]] = b[bi[(1 << m)-1]] = 1
    g = []
    for k in range(m):
        g.append(int(a[proj] @ b) * (-1)**k)
        if k+1 < m:
            for lo,hi in reversed(ae):
                a[hi] -= a[lo]
            for lo,hi in reversed(be):
                b[lo] += b[hi]
    C = [sum(comb(m,j-k)*g[k] for k in range(j+1)) for j in range(m)]
    # Remove degree elevation exactly, so mixed signs are not hidden by it.
    if any(C):
        while len(C) > 1:
            Q = [C[0]]
            for v in C[1:-1]:
                Q.append(v-Q[-1])
            if Q[-1] != C[-1]:
                break
            C = Q
    else:
        C = [0]
    return C, m, len(states)

def moment(C,p,r):
    n = len(C)-1+p+r
    return sum(Fraction(c,(n+1)*comb(n,j+p)) for j,c in enumerate(C) if c)

def attach(L,M,p,r):
    w = L[0]+p
    return (tuple(range(w+r,w,-1)) + (w,) + L[1:],
            tuple(range(w+r-1,w-1,-1)) + M)

def chain_linear(L,M):
    cells,bit,S = ideals(L,M,1000000)
    idx,E = sweeps(cells,bit,S)
    a = np.zeros(len(S), dtype=object)
    a[idx[0]] = 1
    top = idx[(1 << len(cells))-1]
    counts = []
    for k in range(1,len(cells)+1):
        old = a.copy()
        for lo,hi in E:
            a[hi] += a[lo]
        a -= old
        counts.append(int(a[top]))
    return sum(Fraction((-1)**i*c,i+1) for i,c in enumerate(counts)), counts

def negative_point(C):
    import sympy as sp
    z = sp.Symbol("y")
    i = next(i for i,c in enumerate(C) if c)
    P = sp.Poly.from_list(list(reversed(C[i:])),z,domain=sp.ZZ)
    eps = sp.Rational(1,16)
    while True:
        roots = [iv for iv,mul in P.intervals(inf=0,eps=eps)]
        if (not roots or (roots[0][0] > 0 and
                all(a[1] < b[0] for a,b in zip(roots,roots[1:])))):
            break
        eps /= 4
    left = sp.Integer(0)
    probes = []
    for lo,hi in roots:
        probes.append((left+lo)/2)
        left = hi
    probes.append(left+1)
    for y in probes:
        if P.eval(y) < 0:
            x = Fraction(int(y.p),int(y.p+y.q))
            for bound in (4,8,16,32,64,128,256,512,1024):
                t = x.limit_denominator(bound)
                if 0 < t < 1 and sum(c*t**j*(1-t)**(len(C)-1-j)
                                      for j,c in enumerate(C) if c) < 0:
                    return t
            return x
    return None

expected = [(16,5,(1,9,36,192,16,2)), (21,12,(50,12,2))]
for (L,M),(d,j,vals) in zip(seeds,expected):
    C,m,N = kernel(L,M,500000)
    print("seed",L,M,"cells",m,"ideals",N,"degree",len(C)-1,
          "nonzero",[(i,v) for i,v in enumerate(C) if v],flush=True)
    assert C == [0]*j + list(vals) + [0]*(d+1-j-len(vals))
    direct,_ = chain_linear(*attach(L,M,2,2))
    print("p=r=2 strict-chain check",direct,flush=True)
    assert direct == moment(C,2,2)

def edit(parts, bound, frozen, rng):
    S = set(parts)
    movable = sorted(S-set(frozen))
    if movable and rng.randrange(4) != 0:
        q = rng.choice(movable)
        choices = [q+d for d in (-3,-2,-1,1,2,3)
                   if 1 <= q+d <= bound and q+d not in S]
        S.remove(q)
        if choices and rng.randrange(6):
            S.add(rng.choice(choices))
    else:
        choices = sorted(set(range(1,bound+1))-S)
        if choices:
            S.add(rng.choice(choices))
    return tuple(sorted(S,reverse=True))

def proposal(w,f,rng):
    L,M = seeds[f]
    s = w-L[0]
    outer = (w,w-1,w-2)+L[3:]
    inner = (M[0]+max(0,s), M[1]+max(0,s))+M[2:]
    return (edit(outer,w,(w,w-1),rng),
            edit(inner,w-1,(),rng))

seen = set(seeds)
stats = Counter()
byw = Counter()
byf = Counter()
mincase = maxdeg = None
witness = None
for rep in range(12):
    if witness or monotonic()-start > 260:
        break
    for w in range(11,25):
        if witness or monotonic()-start > 260:
            break
        for f in range(2):
            rng = Random(71000000+10000*rep+100*w+f)
            for attempt in range(75):
                L,M = proposal(w,f,rng)
                if (L,M) in seen or not eligible(L,M):
                    continue
                seen.add((L,M))
                out = kernel(L,M)
                if out is None:
                    stats["over_ideal_cap"] += 1
                    continue
                C,m,N = out
                byw[w] += 1
                byf[f] += 1
                stats["tested"] += 1
                stats["basis_entries"] += len(C)
                stats["negative_basis_entries"] += sum(c < 0 for c in C)
                if not any(C):
                    stats["zero"] += 1
                elif min(C) >= 0:
                    stats["nonzero_nonnegative_basis"] += 1
                else:
                    stats["mixed_or_negative_basis"] += 1
                    x = negative_point(C)
                    if x is not None:
                        witness = (L,M,C,x)
                        break
                rec = (moment(C,0,0),L,M,C,m,N)
                if mincase is None or rec[0] < mincase[0]:
                    mincase = rec
                if maxdeg is None or len(C) > len(maxdeg[3]):
                    maxdeg = rec
                break
            if witness or monotonic()-start > 260:
                break

print("search",dict(stats),"widths",sorted(byw.items()),"seed origins",dict(byf))
for label,rec in (("minimum integral",mincase),("maximum degree",maxdeg)):
    if rec:
        v,L,M,C,m,N = rec
        print(label,L,M,"cells",m,"ideals",N,"integral",v,"degree",len(C)-1,
              "nonzero",[(i,c) for i,c in enumerate(C) if c])
if witness:
    L,M,C,x = witness
    d = len(C)-1
    print("negative kernel",L,M,"C",C,"x",x,"K(x)",
          sum(c*x**j*(1-x)**(d-j) for j,c in enumerate(C)),flush=True)
    # Normalize by positive beta and rising-factorial factors during doubling.
    from math import prod
    n = 1
    while True:
        p,r = n*x.numerator,n*(x.denominator-x.numerator)
        num = sum(c*prod(range(p+1,p+j+1))*prod(range(r+1,r+d-j+1))
                  for j,c in enumerate(C) if c)
        if num < 0:
            print("negative moment numerator",num,"p,r",p,r,
                  "attached partitions",attach(L,M,p,r),flush=True)
            break
        n *= 2
```

