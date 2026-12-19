```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
import numpy as np

# Nine-heavy branch: at least two 16-term packets outside the core are
# compulsory. First enforce that cut. Then enumerate all next digits of
# the nine core labels, allowing either all nine or just eight of the
# types to supply seven 8-term packets. These are exact lift counts.
# In particular, if the three light types provide only two 16-packets,
# their bucket maxima and the nine heavy maxima sum to 644. The slack
# is only 9, so at most one heavy type can fail to provide seven packets.

def sx(a):
    s = [0]
    for x in a:
        s += [v ^ x for v in s]
    return s

def xor(a):
    v = 0
    for x in a:
        v ^= x
    return v

def shapes(r):
    free = [x for x in range(1 << (r+1)) if x.bit_count() in (3,5)]
    pool = set(combinations(free,8-r))
    trans = [{x:xor(1 << perm[i] for i in range(r+1) if x>>i&1)
              for x in free} for perm in permutations(range(r+1))]
    while pool:
        a = min(pool)
        orb = {tuple(sorted(t[x] for x in a)) for t in trans}
        pool -= orb
        yield a,len(orb)

FULL = 2**32-1
def parents(p,r):
    n = len(p)
    px = sx(p)
    layer = [set() for _ in range(n+1)]
    for s,x in enumerate(px):
        layer[s.bit_count()].add(x)
    A = [FULL]*(1 << (n-r-1))
    for u,x in enumerate(px):
        w = u.bit_count()
        if x or w%2:
            continue
        carry = sum(((sum((p[i]>>j)&1 for i in range(n) if u>>i&1)//2)&1)<<j
                    for j in range(5))
        for t in (4,20):
            z = (t-w)//2
            if 0 <= z <= n:
                for v in layer[z]:
                    A[u>>(r+1)] &= ~(1<<(carry^v))
    def visit(h,xs):
        if len(h) == n-r-1:
            yield h
            return
        k = len(xs)
        for v in range(32):
            ys = [y^v for y in xs]
            if all(A[k+j]>>y&1 for j,y in enumerate(ys)):
                yield from visit(h+(v,),xs+ys)
    if A[0]&1 and all(A):
        yield from visit((),[0])

# Stabilizer generators on the nine parity points. For each permutation
# record the induced affine transformation on the normalized high digits.
def generators(p,r):
    n = len(p)
    pos = {v:i for i,v in enumerate(p)}
    ident = tuple(range(n))
    subgroup = {ident}
    gens = []
    transforms = []
    for q in permutations(p,r+1):
        col = [q[0]^v for v in q[1:]]
        lin = sx(col)
        if len(set(lin)) != 1<<r:
            continue
        im = [q[0]^lin[v] for v in p]
        if not all(v in pos for v in im):
            continue
        perm = tuple(pos[v] for v in im)
        if perm in subgroup:
            continue
        gens.append(perm)
        subgroup = {ident}
        stack = [ident]
        while stack:
            a = stack.pop()
            for b in gens:
                v = tuple(a[t] for t in b)
                if v not in subgroup:
                    subgroup.add(v)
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
        for i in range(r+1,n):
            v = p[i]
            idx = [i]+[j+1 for j in range(r) if v>>j&1]
            if v.bit_count()%2 == 0:
                idx.append(0)
            mask = xor(1 << (perm[t]-r-1) for t in idx if perm[t]>r)
            ops.append((mask,xor(carry[t] for t in idx)))
        transforms.append((L,ops))
    return transforms

def high_orbits(ps,p,r):
    gens = generators(p,r)
    remaining = set(ps)
    while remaining:
        h = remaining.pop()
        stack = [h]
        count = 0
        while stack:
            a = stack.pop()
            count += 1
            X = sx(a)
            out = [tuple(L[X[m]]^b for m,b in ops) for L,ops in gens]
            if r == 4:
                for j in range(4):
                    out.append(tuple(x ^ ((1<<j) if x&16 else 0) for x in a))
            for y in out:
                assert y in ps
                if y in remaining:
                    remaining.remove(y)
                    stack.append(y)
        yield h,count

# Group elements are p | h<<5. F[s] is a bitset of attainable lengths
# in C4^5; all twelve types retain separate capacities.
C = np.arange(1024,dtype=np.uint16)
ADD = C[:,None]^C[None,:]^(((C[:,None]&C[None,:])&31)<<5)
NEG = C^((C&31)<<5)
def reach(g,omit=-1):
    F = np.zeros(1024,dtype=np.uint32)
    F[0] = 1
    for i,v in enumerate(g):
        ix = ADD[NEG[v]]
        if i == omit:
            F |= F[ix]<<1
            F |= F[ix]<<1
        else:
            F |= F[ix]<<1
            F |= F[ADD[(v&31)<<5]]<<2
    return F

def light_pair_possible(F):
    X = C[(F & ((1<<3)|(1<<19))) == 0]
    two = (F & ((1<<2)|(1<<18))) == 0
    return any(two[ADD[x,X]].any() for x in X)

@lru_cache(maxsize=8192)
def shifted_options(mask):
    return np.array([sum(1<<j for j in range(32) if mask>>(j^v)&1)
                     for v in range(32)],dtype=np.uint32)

@lru_cache(None)
def grid(d):
    i = np.arange(32**(d-1),dtype=np.uint32)
    a = [np.zeros(len(i),dtype=np.uint32)]
    for j in range(d-1):
        c = (i>>(5*j))&31
        a += [b^c for b in a]
    return a

def count_images(A,d):
    mid = 1<<(d-1)
    if not A[0]&1 or not all(A):
        return 0
    xs = grid(d)
    ok = np.ones(len(xs[0]),dtype=bool)
    for m in range(1,mid):
        if A[m]!=FULL:
            ok &= (np.uint32(A[m])>>xs[m])&np.uint32(1) != 0
    ids = np.flatnonzero(ok)
    opt = np.full(len(ids),FULL,dtype=np.uint32)
    for m in range(mid):
        if A[mid+m]!=FULL:
            opt &= shifted_options(A[mid+m])[xs[m][ids]]
    return int(np.unpackbits(opt.view(np.uint8)).sum())

def lifts(p,h,r,F):
    # Counts in C8: u_i+2*z_i. When cap=6 instead of 7, only
    # u_i=1 changes the reduced capacity, from three to two.
    n = len(p)
    d = n-r-1
    g = [a|(b<<5) for a,b in zip(p,h)]
    small = [reach(g,j) for j in range(n)]
    A = [[FULL]*(1<<d) for _ in range(n+1)]
    for u,par in enumerate(sx(p)):
        w = u.bit_count()
        if not w or w%2 or par:
            continue
        s = [sum(((p[i]>>j)&1)+2*((h[i]>>j)&1) for i in range(n) if u>>i&1)
             for j in range(5)]
        neg = [(-a//2)%4 for a in s]
        base = sum((a&1)<<j | (a>>1)<<(j+5) for j,a in enumerate(neg))
        idx = base ^ (np.arange(32,dtype=np.uint16)<<5)
        ts = sum(1<<((t-w)//2) for t in (8,40) if t>=w)
        def allowed(R):
            a = (R[idx]&ts)==0
            return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
        m = u>>(r+1)
        normal = allowed(F)
        for j in range(n+1):
            A[j][m] = allowed(small[j]) if u>>j&1 else normal
    vals = [count_images(a,d) for a in A]
    assert all(v>=vals[-1] for v in vals[:-1])
    return vals[-1],sum(vals[:-1]),sum(bool(v) for v in vals[:-1])

for r,expected,eligible in [(4,155660,132140),(5,706380,26220)]:
    H = Counter()
    for extra,weight in shapes(r):
        p = (0,)+tuple(1<<i for i in range(r))+tuple(x>>1 for x in extra)
        ps = set(parents(p,r))
        if not ps:
            continue
        for h,ow in high_orbits(ps,p,r):
            k = weight*ow
            H['parents'] += k
            H['orbit reps'] += 1
            h = (0,)*(r+1)+h
            F = reach([a|(b<<5) for a,b in zip(p,h)])
            assert not int(F[0])&((1<<4)|(1<<20))
            if not light_pair_possible(F):
                continue
            H['eligible'] += k
            H['eligible reps'] += 1
            full,one,np1 = lifts(p,h,r,F)
            H['all-seven extendible parents'] += k*bool(full)
            H['all-seven avoiding C8 lifts'] += k*full
            H['one-six extendible parent/placement pairs'] += k*np1
            H['one-six avoiding C8 lift/placement pairs'] += k*one
    assert H['parents']==expected and H['eligible']==eligible
    print("nine-heavy, rank",r,dict(H),flush=True)
```
