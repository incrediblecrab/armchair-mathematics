```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd
from random import Random
import numpy as np

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def sign(a):
    return a if a > (0,0,0) else tuple(-x for x in a)

def cross(a,b):
    x,y,z = a
    u,v,w = b
    return y*w-z*v, z*u-x*w, x*v-y*u

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def eg(a,b):
    if b == 0:
        return abs(a), (1 if a >= 0 else -1), 0
    g,x,y = eg(b,a%b)
    return g,y,x-(a//b)*y

def coordinates(normal, rows):
    a,b,c = normal
    if a == b == 0:
        return [(x,y) for x,y,z in rows]
    g,t,u = eg(a,b)
    # Plane basis (b/g,-a/g,0), (-c*t,-c*u,g).
    out = []
    for x,y,z in rows:
        assert z % g == 0
        j = z//g
        i = (x+j*c*t)//(b//g) if b else -(y+j*c*u)//(a//g)
        assert (i*(b//g)-j*c*t,-i*(a//g)-j*c*u,j*g) == (x,y,z)
        out.append((i,j))
    return out

@lru_cache(None)
def cyclic_kernels(bound):
    # All index-e sublattices of Z^2 with cyclic quotient, in HNF,
    # for e <= bound. This is NOT a saturation step.
    return [(h,b,v) for h in range(1,bound+1)
            for v in range(1,bound//h+1) for b in range(h) if gcd(h,b,v)==1]

LOW = [sum(1<<x for x in range(1024) if not x&(1<<i)) for i in range(10)]
ALL = (1<<1024)-1
def xor_perm(m,c):
    for j in bits(c):
        lo, b = LOW[j], 1<<j
        m = ((m&lo)<<b) | ((m>>b)&lo)
    return m

def rank(values):
    piv = {}
    for c in values:
        while c and c.bit_length() in piv:
            c ^= piv[c.bit_length()]
        if c:
            piv[c.bit_length()] = c
    return len(piv)

certs = {}
@lru_cache(None)
def basis(n,D):
    blocks = [tuple((x+t)%n for x in D) for t in range(n)]
    inc = [[(x-y)%n for y in D] for x in range(n)]
    rest = sorted(set(range(n))-set(D))
    rng = Random(n + sum(1<<x for x in D))
    for trial in range(32):
        if trial:
            rng.shuffle(rest)
        cols, spans = [0]*n,[1]*n
        for i,x in enumerate(list(D)+rest):
            f = 0
            for t in inc[x]:
                f |= spans[t]
            ok = ALL ^ f
            if not ok:
                break
            if i < 10:
                c = 1<<i
            else:
                r = rng.randrange(1024)
                tail = ok>>r
                c = r+(tail&-tail).bit_length()-1 if tail else (ok&-ok).bit_length()-1
            assert ok>>c&1
            cols[x] = c
            for t in inc[x]:
                spans[t] |= xor_perm(spans[t],c)
        else:
            assert all(rank(cols[x] for x in block)==10 for block in blocks)
            certs[n,D] = tuple(cols)
            return True
    return False

@lru_cache(None)
def affine(n,D):
    return min(tuple(sorted(u*(x-y)%n for x in D))
               for u in range(1,n) if gcd(n,u)==1 for y in D)

def run(L):
    X = [(j,int(i==1),int(i==2)) for i,l in enumerate(L) for j in range(l)]
    W = {sub(sub(x,y),z) for x in X for y in X for z in X}
    R = sorted({sign(sub(x,y)) for x,y in combinations(W,2)})
    rid = {r:i for i,r in enumerate(R)}
    flags = [1<<i for i in range(len(R))]
    forbidden = {sign(sub(x,y)) for x,y in combinations(X,2)}
    for i,l in enumerate(L):
        end_plus_step = (l,int(i==1),int(i==2))
        forbidden.update(sign(sub(end_plus_step,y)) for y in X)
    bad = sum(flags[rid[r]] for r in forbidden)

    # Target catalogue is only for upper certificates. Increasing equality
    # sets is safe provided that all ten points of D stay distinct.
    targets, Ds = [], []
    for n in range(10,33):
        for s in range(1,n):
            if n%s or n//s<max(L):
                continue
            for a in range(n):
                for b in range(n):
                    if gcd(n,s,a,b)!=1:
                        continue
                    D = tuple(sorted((j*s+i*a+h*b)%n for j,i,h in X))
                    if len(set(D))==10:
                        targets.append((n,s,a,b))
                        Ds.append(D)
    tv = np.array(targets,dtype=np.int32)
    opts = []
    for r in R:
        match = (tv[:,1:] @ np.array(r,dtype=np.int32)) % tv[:,0] == 0
        opts.append(int.from_bytes(np.packbits(match,bitorder="little").tobytes(),"little"))
    entire = (1<<len(targets))-1
    success,miss,largest,fail_examples = Counter(),Counter(),Counter(),[]
    by_order = Counter()
    @lru_cache(None)
    def target_ok(i):
        n = targets[i][0]
        return basis(n,affine(n,Ds[i]))
    def test(eq,rank_,descr):
        if eq&bad:
            return
        cand = entire
        for j in bits(eq):
            cand &= opts[j]
            if not cand:
                break
        for i in bits(cand):
            if target_ok(i):
                n = targets[i][0]
                success[rank_] += 1
                largest[rank_] = max(n,largest[rank_])
                by_order[n] += 1
                return
        miss[rank_] += 1
        if len(fail_examples)<6:
            fail_examples.append((rank_,descr,eq.bit_count(),cand.bit_count()))
    test(0,0,())

    line = defaultdict(list)
    for i,r in enumerate(R):
        h = gcd(*r)
        u = tuple(x//h for x in r)
        line[u].append((i,h))
    line_masks = [0]*len(R)
    for u,items in line.items():
        union = sum(flags[i] for i,h in items)
        for i,h in items:
            line_masks[i] = union
        eqs = {sum(flags[i] for i,h in items if h%e==0)
               for e in range(1,1+max(h for i,h in items))}
        for eq in eqs-{0}:
            test(eq,1,u)

    # For rank two, some independent killed pair spans the rational plane.
    # Its normalized cross product identifies the plane; the gcd of that
    # cross product bounds the order of the image of the saturated plane
    # in the actual cyclic group. Record the *individual* rows killed by
    # each possible image, not all rows in the plane.
    planes, E = {}, {}
    for i,j in combinations(range(len(R)),2):
        c = cross(R[i],R[j])
        g = gcd(*c)
        if not g:
            continue
        p = sign(tuple(x//g for x in c))
        planes[p] = planes.get(p,0) | flags[i] | flags[j]
        E[p] = max(E.get(p,0),g)
    distinct = 0
    max_tors = 0
    for p,mask in planes.items():
        ii = list(bits(mask))
        uv = coordinates(p,[R[i] for i in ii])
        eqs = {}
        for h,b,v in cyclic_kernels(E[p]):
            eq = sum(flags[i] for i,(x,y) in zip(ii,uv)
                     if y%v==0 and (x-b*(y//v))%h==0)
            if not eq or eq&bad or eq in eqs:
                continue
            first = (eq&-eq).bit_length()-1
            if eq&~line_masks[first]:
                eqs[eq] = (h,b,v)
        for eq,hnf in eqs.items():
            # Torsion order of the quotient by the rows actually generated,
            # measured by the gcd of their two-dimensional minors.
            active = [v for i,v in zip(ii,uv) if eq&flags[i]]
            idx = 0
            for (x,y),(z,w) in combinations(active,2):
                idx = gcd(idx,x*w-y*z)
                if idx==1:
                    break
            max_tors = max(max_tors,idx)
            test(eq,2,(p,hnf,idx))
        distinct += len(eqs)
    assert distinct==success[2]+miss[2]
    print(L,"W/rows/planes",len(W),len(R),len(planes),
          "certified ranks 0,1,2",tuple(success[i] for i in range(3)),
          "unresolved",dict(miss),"largest certificate targets",dict(largest),
          "max actual rank-two torsion order",max_tors,
          "first unresolved (rank,plane and kernel,equalities,target count)",fail_examples,
          flush=True)

for a in range(8,3,-1):
    for b in range(min(a,9-a),0,-1):
        c = 10-a-b
        if 1<=c<=b:
            run((a,b,c))
print("distinct verified target bases",len(certs),
      "ten-column ranks checked",sum(n for n,D in certs))
```
