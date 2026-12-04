```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
import numpy as np

# Nine-heavy, three light 16-packets. At packet size 8, at most three
# heavy types can have capacity 6 rather than 7 (bucket slack 25).
# Rank 5 has an extra constraint: every feasible triple of active light
# labels modulo 4 is (x,x,x). Indeed turn 11 found exactly one ORDERED
# triple per eligible parent, and every permutation of it is feasible.
# Splitting a capacity-two light type into two slots also gives a triple.
# Keep the slots distinct; using just even light counts needs only x mod 4.

def sx(a):
    s = [0]
    for v in a:
        s += [x ^ v for x in s]
    return s

def xor(a):
    v = 0
    for x in a:
        v ^= x
    return v

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

def shapes(r):
    free = [x for x in range(1 << (r+1)) if x.bit_count() in (3,5)]
    pool = set(combinations(free,8-r))
    maps = [{x:xor(1 << q[i] for i in bits(x)) for x in free}
            for q in permutations(range(r+1))]
    while pool:
        a = min(pool)
        orb = {tuple(sorted(f[x] for x in a)) for f in maps}
        pool -= orb
        yield a,len(orb)

FULL = 2**32-1
def parents(p,r):
    px = sx(p)
    layer = [set() for _ in range(10)]
    for s,x in enumerate(px):
        layer[s.bit_count()].add(x)
    A = [FULL]*(1<<(8-r))
    for u,x in enumerate(px):
        w = u.bit_count()
        if x or w%2:
            continue
        c = sum(((sum((p[i]>>j)&1 for i in bits(u))//2)&1)<<j for j in range(5))
        for t in (4,20):
            z = (t-w)//2
            if 0<=z<=9:
                for v in layer[z]:
                    A[u>>(r+1)] &= ~(1<<(c^v))
    def visit(h,xs):
        if len(h)==8-r:
            yield h
            return
        k = len(xs)
        for v in range(32):
            ys = [y^v for y in xs]
            if all(A[k+j]>>y&1 for j,y in enumerate(ys)):
                yield from visit(h+(v,),xs+ys)
    if A[0]&1 and all(A):
        yield from visit((),[0])

def high_orbits(ps,p,r):
    pos = {v:i for i,v in enumerate(p)}
    ident = tuple(range(9))
    group,gens,trans = {ident},[],[]
    for q in permutations(p,r+1):
        lin = sx([q[0]^v for v in q[1:]])
        if len(set(lin)) != 1<<r:
            continue
        im = [q[0]^lin[v] for v in p]
        if not all(v in pos for v in im):
            continue
        perm = tuple(pos[v] for v in im)
        if perm in group:
            continue
        gens.append(perm)
        group,stack = {ident},[ident]
        while stack:
            a = stack.pop()
            for b in gens:
                v = tuple(a[t] for t in b)
                if v not in group:
                    group.add(v)
                    stack.append(v)
        inv = {y:x for x,y in enumerate(lin)}
        L = tuple(inv[t % (1<<r)] ^ (t & ~((1<<r)-1)) for t in range(32))
        carry = []
        for v,y in zip(p,im):
            hh = 0
            for j in range(r):
                raw = sum((((y>>k)&1)-((q[0]>>k)&1))*((L[1<<k]>>j)&1)
                          for k in range(r))
                hh |= (((raw-((v>>j)&1))//2)&1)<<j
            carry.append(hh)
        ops = []
        for i in range(r+1,9):
            idx = [i]+[j+1 for j in bits(p[i])]
            if p[i].bit_count()%2==0:
                idx.append(0)
            m = xor(1 << (perm[t]-r-1) for t in idx if perm[t]>r)
            ops.append((m,xor(carry[t] for t in idx)))
        trans.append((L,ops))
    remaining = set(ps)
    while remaining:
        h = remaining.pop()
        count,stack = 0,[h]
        while stack:
            a = stack.pop()
            count += 1
            X = sx(a)
            out = [tuple(L[X[m]]^b for m,b in ops) for L,ops in trans]
            if r==4:
                out.extend(tuple(v^((1<<j) if v&16 else 0) for v in a)
                           for j in range(4))
            for z in out:
                if z in remaining:
                    remaining.remove(z)
                    stack.append(z)
        yield h,count

C = np.arange(1024,dtype=np.uint16)
DBL = (C&31)<<5
NEG = C^DBL
ADD = C[:,None]^C[None,:]^(((C[:,None]&C[None,:])&31)<<5)
def reach(g,T,x=None):
    F = np.zeros(1024,dtype=np.uint64)
    F[0] = 1
    for i,v in enumerate(g):
        ix = ADD[NEG[v]]
        F |= F[ix]<<1
        if T>>i&1:
            F |= F[ix]<<1
        else:
            F |= F[ADD[DBL[v]]]<<2
    if x is not None:
        for _ in range(3):
            F |= F[ADD[NEG[x]]]<<1
    return F

@lru_cache(maxsize=4096)
def twists(b):
    return np.array([sum(1<<j for j in range(32) if b>>(j^v)&1)
                     for v in range(32)],dtype=np.uint32)

@lru_cache(None)
def grid(d):
    i = np.arange(32**(d-1),dtype=np.uint32)
    a = [np.zeros(len(i),dtype=np.uint32)]
    for j in range(d-1):
        c = (i>>(5*j))&31
        a += [b^c for b in a]
    return a

@lru_cache(maxsize=8192)
def images(A):
    if not A[0]&1 or not all(A):
        return 0
    mid = len(A)//2
    xs = grid(mid.bit_length())
    ok = np.ones(len(xs[0]),dtype=bool)
    for m in range(1,mid):
        if A[m]!=FULL:
            ok &= (np.uint32(A[m])>>xs[m])&1 != 0
    ids = np.flatnonzero(ok)
    opt = np.full(len(ids),FULL,dtype=np.uint32)
    for m in range(mid):
        if A[mid+m]!=FULL:
            opt &= twists(A[mid+m])[xs[m][ids]]
    return int(np.unpackbits(opt.view(np.uint8)).sum())

Ts = [s for s in range(512) if s.bit_count()<=3]
def lift_counts(p,h,r,x):
    g = [a|(b<<5) for a,b in zip(p,h)]
    R = {T:reach(g,T,x) for T in Ts}
    assert int(R[0][0])&((1<<4)|(1<<20))==0
    As = {T:[FULL]*(1<<(8-r)) for T in Ts}
    for u,par in enumerate(sx(p)):
        w = u.bit_count()
        if not w or w%2 or par:
            continue
        s = [sum(((p[i]>>j)&1)+2*((h[i]>>j)&1) for i in bits(u))
             for j in range(5)]
        neg = [(-a//2)%4 for a in s]
        base = sum((a&1)<<j | (a>>1)<<(j+5) for j,a in enumerate(neg))
        idx = base ^ (np.arange(32,dtype=np.uint16)<<5)
        targets = sum(1<<((t-w)//2) for t in (8,40) if t>=w)
        m = u>>(r+1)
        lookup = {}
        for T in Ts:
            J = T&u
            if J not in lookup:
                row = (R[J][idx]&targets)==0
                lookup[J] = int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
            As[T][m] = lookup[J]
    return {T:images(tuple(A)) for T,A in As.items()}

for r in (4,5):
    totals,places,ext = Counter(),Counter(),Counter()
    eligible = 0
    residual = []
    for extra,weight in shapes(r):
        p = (0,)+tuple(1<<j for j in range(r))+tuple(x>>1 for x in extra)
        ps = set(parents(p,r))
        if not ps:
            continue
        for hf,ow in high_orbits(ps,p,r):
            h = (0,)*(r+1)+hf
            g = [a|(b<<5) for a,b in zip(p,h)]
            F = reach(g,0)
            dbl = ((F[NEG]&((1<<3)|(1<<19)))==0) & ((F[DBL]&((1<<2)|(1<<18)))==0)
            if r==4:
                # By turn 11 all 1020 parents admitting ANY three
                # packets admit (2,1), and only 1020 even admit (2,).
                if not dbl.any():
                    continue
                x = None
            else:
                rep3 = C[dbl & ((F&((1<<1)|(1<<17)))==0)]
                if not len(rep3):
                    continue
                assert len(rep3)==1
                x = int(rep3[0])
            wt = weight*ow
            eligible += wt
            vals = lift_counts(p,h,r,x)
            local = Counter()
            for T,v in vals.items():
                j = T.bit_count()
                totals[j] += wt*v
                places[j] += wt*bool(v)
                local[j] += v
            for j,v in local.items():
                ext[j] += wt*bool(v)
            if any(local.values()):
                residual.append((extra,hf,x,wt,[local[j] for j in range(4)]))
    assert eligible == {4:1020,5:12300}[r]
    print("rank, eligible C4 parents:",r,eligible)
    print("unpromoted count, extendible parents, parent/placement pairs,",
          "avoiding C8 lift/placement pairs:",
          [(j,ext[j],places[j],totals[j]) for j in range(4)])
    print("residual orbit representatives (barycentric extras, core high bits,",
          "common C4 light label or None, weight, lift counts):",residual,flush=True)
```
