```python
from itertools import product, combinations
from functools import lru_cache
import numpy as np

K = (1,2,4,8)
def good(m): return m.bit_count() >= 3
def join(xs):
    m = 0
    for x in xs: m |= x
    return m
def promises(base):
    return [m for m in range(1,16) if m & base == base and not good(m)] + [15]
S = [(a,c,i,o) for a,c in product(K,repeat=2)
     for i in promises(1|c) for o in promises(a)]
N = len(S)
G = {(a,c):[(j,i,o) for j,(b,d,i,o) in enumerate(S) if (a,c)==(b,d)]
     for a,c in product(K,repeat=2)}
@lru_cache(None)
def left(a,c,i,o):
    return [j for j,u,v in G[a,c] if good(u|i) and good(v|o)]
@lru_cache(None)
def right(a,c,i,o):
    return [j for j,u,v in G[a,c] if (good(i) or u&i==u) and (good(o) or v&o==v)]
@lru_cache(None)
def triangles(a,b):
    if b<=a+1: return ((),)
    return tuple(l+r+((a,k,b),) for k in range(a+1,b)
                 for l in triangles(a,k) for r in triangles(k,b))
def hexmatrix(t):
    adj = [set() for _ in range(6)]
    for f in t:
        for i,j in combinations(f,2): adj[i].add(j); adj[j].add(i)
    M = np.zeros((N,N),np.uint8)
    for z in product(K,repeat=6):
        a,x,b,d,y,c = z
        m = [join(z[j] for j in v)|int(i<3) for i,v in enumerate(adj)]
        if any(m[i].bit_count()<min(3,len(adj[i])+int(i<3)) for i in (1,4)): continue
        h = a|x|b
        lab = 1 + 2*bool(h&4) + 4*bool(h&8) + 8*((h&12)==12)
        M[np.ix_(left(a,c,m[0],m[5]),right(b,d,m[2],m[3]))] |= lab
    return M

def rows(M):
    return tuple(tuple(int.from_bytes(x,'little') for x in
                       np.packbits((M & (1<<h))!=0,axis=1,bitorder='little'))
                 for h in range(4))
M = [hexmatrix(t) for t in triangles(0,5)]
fw,bw = [[rows(m.T if rev else m) for m in M] for rev in (False,True)]

# F[h] is the bitset of seam states reachable while witnessing at least
# the requested subset h of {4,8}. The anchored inner mark has color 2.
def image(f,rr):
    v = 0
    while f:
        b = f & -f
        v |= rr[b.bit_length()-1]
        f -= b
    return v
def step(F,R):
    return tuple(join(image(F[h^u],R[u]) for u in range(4) if u&h==u)
                 for h in range(4))
def minimal(fs):
    a = []
    for f in sorted(set(fs),key=lambda f:sum(x.bit_count() for x in f)):
        if not any(all((x&y)==x for x,y in zip(g,f)) for g in a): a.append(f)
    return a
def layers(start,alphabet,depth):
    ls = [[(1<<start,0,0,0)]]
    for _ in range(depth):
        ls.append(minimal(step(f,r) for f in ls[-1] for r in alphabet))
    return ls
def universal(F,B,h):
    return all(any(f[u]&b[h^u] for u in range(4) if u&h==u)
               for f in F for b in B)

summary = {}
best = None
for s in sorted((j for j in range(N) if S[j][0]==2),key=lambda j:(S[j][1]!=1,j)):
    F,B = layers(s,fw,2),layers(s,bw,2)
    plain2 = universal(F[1],B[1],0)
    rich3 = universal(F[1],B[2],3)
    rich4 = universal(F[2],B[2],3)
    key = plain2,rich3,rich4
    summary[key] = summary.get(key,0)+1
    score = 2*rich3+2*rich4+plain2
    if best is None or score>best[0]:
        best = score,S[s],key,[list(map(len,L)) for L in (F,B)]
    if all(key): break
print("hex alphabet: universal (plain length 2, rich length 3, rich length 4)")
print("anchor counts tried:",summary,"best:",best,flush=True)

# Signed long tile +: diagonal AD; D fans to the inner path A...B and
# A fans to the outer path C...D. Sign - is its left-right reflection.
# Scan a path with fixed external neighbor-color mask base. Its table
# records start, first, penultimate, last, and the entire path-color mask.
def periods(base):
    T = frozenset((a,u,a,u,a|u) for a,u in product(K,repeat=2))
    hist = {}
    counts = []
    p = 0
    while T not in hist:
        hist[T]=p
        counts.append(len(T))
        T = frozenset((a,f,t,v,m|v) for a,f,r,t,m in T for v in K
                      if good(base|r|v))
        p += 1
    return hist[T],p-hist[T],counts
for base in (1,3):
    print("path base",base,"first repeated index, period, table sizes from p=0:",
          periods(base))
```
