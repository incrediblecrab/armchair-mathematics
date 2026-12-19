```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

# Nine heavy types, exactly two light 16-packets. At 8-term scale all
# heavy capacities are 7 except at most one 6. Turn 10's two counts
# satisfy 38340=9*4260: reducing one capacity never introduces a new
# avoiding core lift. Reconstruct the lifts and impose the two light
# packets jointly. Their C4 labels can be arbitrary, even equal.
def sx(cols):
    a = [0]
    for v in cols:
        a += [x ^ v for x in a]
    return a

def xor(xs):
    a = 0
    for v in xs:
        a ^= v
    return a

def inds(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

def parity_shapes():
    free = [x for x in range(64) if x.bit_count() in (3,5)]
    pool = set(combinations(free,3))
    maps = [{x:xor(1 << perm[j] for j in inds(x)) for x in free}
            for perm in permutations(range(6))]
    while pool:
        a = min(pool)
        orb = {tuple(sorted(f[x] for x in a)) for f in maps}
        pool -= orb
        yield a,len(orb)

FULL = 2**32-1
def images(A):
    def visit(h,xs):
        if len(h)==3:
            yield h
            return
        k = len(xs)
        for v in range(32):
            ys = [y^v for y in xs]
            if all(A[k+j]>>y&1 for j,y in enumerate(ys)):
                yield from visit(h+(v,),xs+ys)
    if A[0]&1 and all(A):
        yield from visit((),[0])

def c4parents(p):
    px = sx(p)
    layer = [set() for _ in range(10)]
    for s,x in enumerate(px):
        layer[s.bit_count()].add(x)
    A = [FULL]*8
    for u,x in enumerate(px):
        w = u.bit_count()
        if x or w%2:
            continue
        c = sum(((sum((p[i]>>j)&1 for i in inds(u))//2)&1)<<j for j in range(5))
        for t in (4,20):
            z = (t-w)//2
            if 0<=z<=9:
                for v in layer[z]:
                    A[u>>6] &= ~(1<<(c^v))
    return set(images(A))

def orbits(ps,p):
    pos = {v:i for i,v in enumerate(p)}
    ident = tuple(range(9))
    group,gens,trans = {ident},[],[]
    for q in permutations(p,6):
        lin = sx([q[0]^v for v in q[1:]])
        if len(set(lin)) != 32:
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
        L = [lin.index(t) for t in range(32)]
        carry = []
        for v,y in zip(p,im):
            hh = 0
            for j in range(5):
                raw = sum((((y>>k)&1)-((q[0]>>k)&1))*((L[1<<k]>>j)&1)
                          for k in range(5))
                hh |= (((raw-((v>>j)&1))//2)&1)<<j
            carry.append(hh)
        ops = []
        for i in (6,7,8):
            idx = [i]+[j+1 for j in inds(p[i])]+([0] if p[i].bit_count()%2==0 else [])
            m = xor(1 << (perm[t]-6) for t in idx if perm[t]>=6)
            ops.append((m,xor(carry[t] for t in idx)))
        trans.append((L,ops))
    remaining = ps.copy()
    while remaining:
        h = remaining.pop()
        count,stack = 0,[h]
        while stack:
            a = stack.pop()
            count += 1
            X = sx(a)
            for L,ops in trans:
                z = tuple(L[X[m]]^b for m,b in ops)
                if z in remaining:
                    remaining.remove(z)
                    stack.append(z)
        yield h,count

C = np.arange(1024,dtype=np.uint16)
DBL = (C&31)<<5
NEG = C^DBL
ADD = C[:,None]^C[None,:]^(((C[:,None]&C[None,:])&31)<<5)
def reach4(g,demote):
    F = np.zeros(1024,dtype=np.uint64)
    F[0] = 1
    for i,v in enumerate(g):
        ix = ADD[NEG[v]]
        F |= F[ix]<<1
        if demote==i:
            F |= F[ix]<<1
        else:
            F |= F[ADD[DBL[v]]]<<2
    return F

def pack(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")

def even_tables(p,h):
    g = [a|(b<<5) for a,b in zip(p,h)]
    R = [reach4(g,i) for i in range(-1,9)]
    # For even targets, odd supports of core selections are uniquely
    # indexed by their three free bits. Precompute divided sum offsets.
    blocks = []
    A = [FULL]*8
    for u,par in enumerate(sx(p)):
        w = u.bit_count()
        if w%2 or par:
            continue
        s = [sum(((p[i]>>j)&1)+2*((h[i]>>j)&1) for i in inds(u))
             for j in range(5)]
        assert all(v%2==0 for v in s)
        ds = [(-v//2)%4 for v in s]
        base = sum((a&1)<<j | (a>>1)<<(j+5) for j,a in enumerate(ds))
        ts = sum(1<<((t-w)//2) for t in (8,40) if t>=w)
        A[u>>6] = pack((R[0][base ^ (np.arange(32,dtype=np.uint16)<<5)] & ts)==0)
        blocks.append((u,w,base))
    for k in images(A):
        X = sx(k)
        for d in range(-1,9):
            holes = [np.ones(1024,dtype=bool) for _ in range(2)]
            for u,w,base in blocks:
                b = base ^ (X[u>>6]<<5)
                F = R[d+1] if d>=0 and u>>d&1 else R[0]
                V = F[ADD[b]]
                for j in (1,2):
                    ts = sum(1<<((t-w)//2-j) for t in (8,40) if t>=w+2*j)
                    holes[j-1] &= (V & ts)==0
            # x,y are negative C4 light labels. All one-packet and
            # two-packet selections out of two distinct slots are tested.
            one = C[holes[0]]
            aa,bb = np.nonzero(holes[1][ADD[one[:,None],one[None,:]]])
            yield k,d,one[aa],one[bb]

stats = Counter()
reps = set()
examples = {}
for extra,mult in parity_shapes():
    p = (0,1,2,4,8,16)+tuple(x>>1 for x in extra)
    ps = c4parents(p)
    if not ps:
        continue
    for hf,ow in orbits(ps,p):
        h = (0,)*6+hf
        g = [a|(b<<5) for a,b in zip(p,h)]
        F = reach4(g,-1)
        one = C[(F&((1<<3)|(1<<19)))==0]
        if not any((((F[ADD[x,one]]&((1<<2)|(1<<18)))==0).any()) for x in one):
            continue
        wt = mult*ow
        for k,d,x,y in even_tables(p,h):
            key = int(d>=0)
            stats[key,'tested'] += wt
            if not len(x):
                continue
            stats[key,'extendible'] += wt
            stats[key,'ordered pairs'] += wt*len(x)
            stats[key,'equal pairs'] += wt*int((x==y).sum())
            reps.add((extra,hf,k,wt))
            exkey = (key,bool((x!=y).any()))
            if exkey not in examples:
                t = int(np.flatnonzero(x!=y)[0]) if exkey[1] else 0
                examples[exkey] = extra,hf,k,d,int(NEG[x[t]]),int(NEG[y[t]])
assert stats[0,'tested']==4260 and stats[1,'tested']==38340
print("nine-heavy, two light 16-packets; normalized counts:",sorted(stats.items()))
print("residual (parity extras, C4 high bits, C8 top bits, parent weight):",
      len(reps),sorted(reps)[:60])
print("examples (including positive light C4 labels):",examples)
```
