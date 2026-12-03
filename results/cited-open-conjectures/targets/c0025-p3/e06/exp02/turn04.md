```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
import numpy as np
from sympy import Matrix

# Rebuild both representations in this run; no saved files are needed.
G = 2**24 * prod(2**i-1 for i in (2,6,8,12))
def sp(n):
    return 2**((n//2)**2) * prod(2**i-1 for i in range(2,n+1,2))
def gl(n):
    return prod(2**n-2**i for i in range(n))
H = sp(8)
assert G == 69888*H

def xtab(cols):
    t = [0]
    for c in cols:
        t += [v^c for v in t]
    return t

short = [tuple(2*s if j==i else 0 for j in range(4))
         for i in range(4) for s in (1,-1)]
long = [tuple(a if k==i else b if k==j else 0 for k in range(4))
        for i,j in combinations(range(4),2) for a,b in product((2,-2),repeat=2)]
roots = short + long + list(product((1,-1),repeat=4))
pos = {r:i for i,r in enumerate(roots)}
fs = [(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
bs = [(2,-2,0,0),*fs[:3]]
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def add(x,y,t): return tuple(a+t*b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def pair(a,b): return 2*dot(a,b)//dot(b,b)
def cr(a): return Matrix([8*x//dot(a,a) for x in a])
inv = Matrix.hstack(*(cr(a) for a in fs)).inv()

def rootgen(a):
    cols = [1<<i for i in range(52)]
    h = inv*cr(a)
    for i,b in enumerate(roots):
        if b == neg(a):
            cols[i] ^= (1<<pos[a]) ^ sum((int(x)%2)<<(48+j) for j,x in enumerate(h))
        elif b != a:
            p = 0
            while add(b,a,-p-1) in pos: p += 1
            k = 1
            while (w := add(b,a,k)) in pos:
                if comb(p+k,k)%2: cols[i] ^= 1<<pos[w]
                k += 1
    for j,b in enumerate(fs):
        if pair(a,b)%2: cols[48+j] ^= 1<<pos[a]
    return [xtab(cols[i:i+8]) for i in range(0,52,8)]

def act(t,v):
    return (t[0][v&255]^t[1][(v>>8)&255]^t[2][(v>>16)&255]^
            t[3][(v>>24)&255]^t[4][(v>>32)&255]^t[5][(v>>40)&255]^t[6][v>>48])

fg = [rootgen(a) for b in fs for a in (b,neg(b))]
base = 4<<48
points, idx = [base], {base:0}
for v in points:
    for t in fg:
        w = act(t,v)
        if w not in idx:
            idx[w] = len(points)
            points.append(w)
n = len(points)
assert n == 69888
ids = np.arange(n,dtype=np.int32)
perms, mats = [], []
for b in bs:
    for a in (b,neg(b)):
        t = rootgen(a)
        P = np.fromiter((idx[act(t,v)] for v in points),dtype=np.int32,count=n)
        assert P[0]==0 and np.array_equal(P[P],ids)
        perms.append(P)
        cols = []
        for j,w in enumerate(short):
            u = add(w,a,2 if a in short else 1)
            cols.append((1<<j)^((1<<short.index(u)) if u in short else 0))
        mats.append(xtab(cols))

def sym(x,y):
    return (((((x&85)<<1)^((x&170)>>1))&y).bit_count() & 1)

# Express each natural-module transvection in the eight subsystem generators.
e = [1<<i for i in range(8)]
assert all(mats[6][x] == x^(64 if sym(x,64) else 0) for x in range(256))
words, queue = {64:()}, [64]
for v in queue:
    for j,m in enumerate(mats):
        w = m[v]
        if w not in words:
            words[w] = words[v]+(j,)
            queue.append(w)
assert len(words)==255
tw = {v:w[::-1]+(6,)+w for v,w in words.items()}

def fix(cols):
    cur, word = cols.copy(), []
    for i,y in enumerate(e):
        x = cur[i]
        if x==y: continue
        if sym(x,y):
            path = [x^y]
        else:
            z = next(z for z in range(1,256) if sym(x,z) and sym(y,z)
                     and all(sym(z,b)==sym(y,b) for b in e[:i]))
            path = [x^z,z^y]
        for v in path:
            cur = [w^(v if sym(w,v) else 0) for w in cur]
            for j in tw[v]:
                if word and word[-1]==j: word.pop()
                else: word.append(j)
    assert cur==e
    cur = cols.copy()
    perm = ids
    for j in word:
        cur = [mats[j][v] for v in cur]
        perm = perms[j][perm]
    assert cur==e
    return int(np.count_nonzero(perm==ids))

# Enumerate GL rational canonical types. For a fixed companion matrix A,
# every nondegenerate A-invariant alternating form has |Sp8| isometries
# from the standard space. Each resulting conjugate of A has |C_GL(A)|
# preimages among the (form,isometry) pairs.
def pmul(a,b):
    v = 0
    while b:
        if b&1: v ^= a
        a <<= 1
        b >>= 1
    return v
def rem(a,b):
    while a.bit_length()>=b.bit_length(): a ^= b<<(a.bit_length()-b.bit_length())
    return a
irr = []
for p in range(3,512,2):
    if all(rem(p,r) for r in irr if 2*(r.bit_length()-1)<=p.bit_length()-1):
        irr.append(p)
blocks = []
for p in irr:
    q,k = p,1
    while q.bit_length()<=9:
        blocks.append((q.bit_length()-1,p,k,q))
        q,k = pmul(q,p),k+1
blocks.sort()
def types(n,start=0):
    if n==0: yield ()
    for j in range(start,len(blocks)):
        d = blocks[j][0]
        if d>n: break
        for tail in types(n-d,j): yield (blocks[j],)+tail

def pivots(rows):
    piv = {}
    for x in rows:
        while x:
            k = x.bit_length()-1
            if k not in piv:
                piv[k] = x
                break
            x ^= piv[k]
    return piv

def axtab(cols):
    t = np.zeros(1<<len(cols),dtype=np.uint32)
    for i,c in enumerate(cols):
        k = 1<<i
        t[k:2*k] = t[:k]^c
    return t

def standard(A,B):
    bt,at = xtab(B),xtab(A)
    def f(x,y): return (bt[x]&y).bit_count()%2
    vs,basis = e.copy(),[]
    while vs:
        x = vs.pop(0)
        y = vs.pop(next(i for i,v in enumerate(vs) if f(x,v)))
        basis.extend((x,y))
        vs = [v^(x if f(v,y) else 0)^(y if f(v,x) else 0) for v in vs]
    coord = {v:i for i,v in enumerate(xtab(basis))}
    return [coord[at[v]] for v in basis]

hist = Counter()
norbits = 0
for typ in types(8):
    cnt = Counter((p,k) for d,p,k,q in typ)
    if any(cnt[int(bin(p)[2:][::-1],2),k]!=c for (p,k),c in cnt.items()): continue
    s = cnt[3,1]
    if s%2: continue
    # The isolated identity blocks T have nondegenerate restriction:
    # rad(ker(A-I)) = ker(A-I) intersect im(A-I). Split off T
    # orthogonally; cross pairings factor through U/(A-I)U.
    active = [b for b in typ if b[3]!=3]
    mult = gl(s)//sp(s) * 2**(s*sum(p==3 for d,p,k,q in active))
    cexp = sum((p.bit_length()-1)*min(k,l) for d,p,k,q in typ
               for D,P,l,Q in typ if P==p)
    cfactor = 1
    for (p,k),c in cnt.items():
        for i in range(1,c+1):
            t = (p.bit_length()-1)*i
            cexp -= t
            cfactor *= (1<<t)-1
    cgl = (1<<cexp)*cfactor

    A,offset = [],[]
    for d,p,k,q in active:
        o = len(A)
        offset.append(o)
        A.extend([1<<(o+j+1) for j in range(d-1)]+[(q^(1<<d))<<o])
    m = len(A)
    at = xtab(A)
    ij = list(combinations(range(m),2))
    def wedge(x,y):
        return sum(((((x>>i)&(y>>j))^((x>>j)&(y>>i)))&1)<<k
                   for k,(i,j) in enumerate(ij))
    piv = pivots(wedge(A[i],A[j])^(1<<k) for k,(i,j) in enumerate(ij))
    free = [j for j in range(len(ij)) if j not in piv]
    fb = []
    for j in free:
        v = 1<<j
        for k,r in sorted(piv.items()):
            if (r&v).bit_count()%2: v ^= 1<<k
        fb.append(v)
    assert len(fb)<=16

    # Partition forms into orbits under commuting invertible basis changes.
    # These generators need not give the full centralizer: disjoint smaller
    # orbits have the same valid counting weights.
    transformations = set()
    for b,(d,p,k,q) in enumerate(active):
        o = offset[b]
        for h,(D,P,l,Q) in enumerate(active):
            if P!=p: continue
            t = offset[h]
            if b==h:
                ws = [w for w in range(2,1<<D) if rem(w,p)]
            else:
                fac = 1
                for _ in range(max(0,l-k)): fac = pmul(fac,p)
                ws = [fac<<i for i in range(D-fac.bit_length()+1)]
            for w in ws:
                M = e[:m]
                w <<= t
                for j in range(d):
                    M[o+j] = w if b==h else M[o+j]^w
                    w = at[w]
                mt = xtab(M)
                assert len(set(mt))==1<<m and all(mt[A[j]]==at[M[j]] for j in range(m))
                rows = [wedge(M[ij[z][0]],M[ij[z][1]]) for z in free]
                L = tuple(sum(((r&v).bit_count()%2)<<j for j,r in enumerate(rows)) for v in fb)
                if L!=tuple(1<<i for i in range(len(fb))): transformations.add(L)
    tabs = [axtab(L) for L in transformations]
    masks = axtab(fb)
    seen = np.zeros(len(masks),dtype=bool)
    for u in range(len(masks)):
        if seen[u]: continue
        seen[u] = True
        front = np.array([u],dtype=np.uint32)
        length = 1
        while tabs and len(front):
            adj = np.unique(np.concatenate([t[front] for t in tabs]))
            front = adj[~seen[adj]]
            seen[front] = True
            length += len(front)
        v = int(masks[u])
        B = [0]*m
        for k,(i,j) in enumerate(ij):
            if v>>k & 1:
                B[i] ^= 1<<j
                B[j] ^= 1<<i
        if len(pivots(B))!=m: continue
        rep = standard(A+e[m:],B+[1<<(i^1) for i in range(m,8)])
        f = fix(rep)
        assert 1<=f<=n
        hist[f] += Fraction(H*length*mult,cgl)
        norbits += 1

assert sum(hist.values())==H and all(v.denominator==1 for v in hist.values())
assert hist[n]==1
print("index:",n,"nondegenerate form orbits processed:",norbits)
print("H histogram (fixed cosets, number of elements):",sorted((f,int(v)) for f,v in hist.items()))
# Count (element, fixed coset) in two ways for each positive f.
ambient = {f:n*v/f for f,v in hist.items()}
assert all(v.denominator==1 for v in ambient.values())
covered = sum(map(int,ambient.values()))
D = G-covered
print("G:",G,"H:",H,"covered:",covered,"D:",D)
print("delta:",Fraction(D,G),"325D-89|G|:",325*D-89*G)
```
