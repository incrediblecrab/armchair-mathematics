```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
import time
import numpy as np

# Every triangulated polygon with contiguous seam A and complementary arc B
# has a unique strip of mixed triangles, from its first boundary A-B edge
# to its last. Each step advances on one arc, possibly jumping over a pure
# polygon pocket. Test every reduced strip that can arise at the requested sizes.
@lru_cache(None)
def words(s):
    if s == 1:
        return ((0,),)
    return tuple(w + (c,) for w in words(s-1)
                 for c in range(min(4, max(w)+2)))

@lru_cache(None)
def basis(s):
    W = words(s)
    P = [[0]*4 for _ in range(s)]
    for i,w in enumerate(W):
        for j,c in enumerate(w):
            P[j][c] |= 1 << i
    return (1 << len(W))-1, P

@lru_cache(None)
def used(n):
    if not n:
        return np.array(0,dtype=np.uint8)
    return used(n-1)[...,None] | np.array([1,2,4,8],dtype=np.uint8)

@lru_cache(None)
def factor(s,t,scope):
    full,P = basis(s)
    q = tuple(v for v in scope if v>=s)
    L = [full]*16
    for S in combinations(range(4),t-1):
        m = sum(1<<c for c in S)
        a = 0
        for v in scope:
            if v<s:
                for c in range(4):
                    if c not in S:
                        a |= P[v][c]
        for u in range(16):
            if not (u & ~m):
                L[u] &= a
    return (q,np.array(L,dtype=object)[used(len(q))]) if q else ((),L[0])

def project(s,constraints):
    a = basis(s)[0]
    A = []
    for t,scope in constraints:
        q,b = factor(s,t,scope)
        if q:
            A.append((q,b))
        else:
            a &= b
    # In a zipper all off-arc scopes have span at most two.
    while a and A:
        x = min(q[0] for q,b in A)
        bucket = [(q,b) for q,b in A if x in q]
        A = [(q,b) for q,b in A if x not in q]
        V = sorted({v for q,b in bucket for v in q})
        assert V[0]==x and V[-1]<=x+2
        z = None
        for q,b in bucket:
            b = b.reshape(tuple(4 if v in q else 1 for v in V))
            z = b if z is None else z & b
        z = np.bitwise_or.reduce(z,axis=0)
        if len(V)>1:
            A.append((tuple(V[1:]),z))
        else:
            a &= int(z)
    return a

@lru_cache(None)
def catalog(s):
    # Positive certificates only: a language contains every proper boundary
    # trace of a planar auxiliary disk. Two such disks can be glued on
    # opposite sides of the common seam and properly colored by the 4CT.
    full,P = basis(s)
    if s==2:
        return (sum(1<<i for i,w in enumerate(words(s)) if w[0]!=w[1]),)
    @lru_cache(None)
    def cell(V):
        ans = 0
        for i,w in enumerate(words(s)):
            if (all(w[a]!=w[b] for a,b in zip(V,V[1:]+V[:1]))
                and (len(V)==3 or len({w[a] for a in V})<4)):
                ans |= 1<<i
        return ans
    @lru_cache(None)
    def subdivide(i,j):
        if j==i+1:
            return (full,)
        S = set()
        for m in range(1,1<<(j-i-1)):
            V = (i,)+tuple(x for x in range(i+1,j) if m>>(x-i-1)&1)+(j,)
            acc = {cell(V)}
            for a,b in zip(V,V[1:]):
                acc = {p&q for p in acc for q in subdivide(a,b)}
            S.update(acc)
        return S
    minimal = []
    for a in sorted(subdivide(0,s-1),key=int.bit_count):
        assert a
        if not any((a&b)==b for b in minimal):
            minimal.append(a)
    return tuple(minimal)

def audit_strip(s,r,steps):
    a,b = 0,s
    F = []
    for i in range(s+r-2):
        if i in steps:
            F.append((a,a+1,b))
            a += 1
        else:
            F.append((a,b,b+1))
            b += 1
    assert (a,b)==(s-1,s+r-1)
    E = {e for f in F for e in combinations(f,2)}
    N = {v:tuple(sorted(w for e in E if v in e for w in e if w!=v))
         for v in range(s,s+r)}
    fm = [sum(1<<v for v in f) for f in F]
    # Saturation preserves all untouched off-seam vertices and can only
    # shrink the language. Seam vertices have no neighborhood constraints.
    sat = {sum(1<<i for i,f in enumerate(fm) if not (f & (u<<s)))
           for u in range(1<<r)}
    lang = {}
    for m in sorted(sat,reverse=True):
        t = 0
        neq = set()
        C = []
        for i,f in enumerate(F):
            if m>>i&1:
                t |= fm[i]
                neq.update(combinations(f,2))
        for v,q in N.items():
            if not (t>>v&1):
                if len(q)<=3:
                    neq.update(combinations(q,2))
                else:
                    C.append((3,q))
        C.extend((2,e) for e in neq)
        w = project(s,C)
        lang.setdefault(w,m)
    keep = []
    for w in sorted(lang,key=int.bit_count):
        if not any((w&u)==u for u in keep):
            keep.append(w)
    return len(sat), [(w,lang[w]) for w in keep]

@lru_cache(None)
def cert(s,w):
    return any((w & t)==t for t in catalog(s))

stats = Counter()
misses = []
for s in range(2,9):
    tick = time.monotonic()
    c = Counter()
    for r in range(2,min(8,14-s)+1):
        for steps in combinations(range(s+r-2),s-1):
            nm,rows = audit_strip(s,r,frozenset(steps))
            c.update(strips=1,markings=1<<(s+r-2),saturated=nm,minimal=len(rows))
            for w,m in rows:
                if not cert(s,w):
                    c['uncertified'] += 1
                    if len(misses)<8:
                        misses.append((s,r,steps,m,w.bit_count()))
    stats.update(c)
    print("exposed seam",s,"auxiliary languages",len(catalog(s)),
          dict(c),"seconds",round(time.monotonic()-tick,2),flush=True)

# Check that the pocket decomposition counts *all* labeled polygon
# triangulations with a fixed seam, not just a selected set of zippers.
def cat(i):
    return comb(2*i,i)//(i+1)

@lru_cache(None)
def expand(length,steps):
    if not steps:
        return int(length==0)
    return sum(cat(d-1)*expand(length-d,steps-1)
               for d in range(1,length-steps+2))

osum = Counter()
for k in (6,7,8):
    ncores = nmarked = 0
    for n in range(10,15):
        p = n-k
        total = sum(comb(s+r-2,s-1)*expand(k-1,s-1)*expand(p-1,r-1)
                    for s in range(2,k+1) for r in range(2,p+1))
        assert total==cat(n-2)
        ncores += total
        nmarked += total*(1<<(n-2))
    print("original seam",k,"polygon shores",ncores,"marked shores",nmarked)
    osum.update(cores=ncores,marked=nmarked)

# Lifting a positive strip certificate:
# - Attach each pure seam pocket to the auxiliary seam edge and require
#   properness there. Its new vertices are seam vertices, and have no
#   shore-local neighborhood constraints. This preserves the disk embedding.
# - For each nontrivial off-arc pocket, proxy-mark its incident mixed
#   triangle in the reduced strip. Color the first new pocket vertex with
#   the missing fourth color of that triangle; the two pocket endpoints
#   now both see three colors without using a fictitious guard. Across each
#   subsequent dual-tree edge use the missing fourth color again. Each new
#   degree-two vertex sees two colors, and each higher-degree pocket vertex
#   is in two incident triangles across an interior edge and sees three.
#   Every pocket face is rainbow, so any actual marking there is allowed.
# Only real marks are used when testing seam coverage on the joined shores.
print("combined kernel audit",dict(stats),"first uncertified",misses,
      "original labeled shore totals",dict(osum))
```
