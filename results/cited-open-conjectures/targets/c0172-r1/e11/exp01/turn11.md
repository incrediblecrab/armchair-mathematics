```python
import itertools as I
from collections import Counter
from functools import lru_cache
import time
import numpy as np

start = time.monotonic()

def canon(w):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in w)

def norm(w,e,n):
    V = [v[i:]+v[:i] for v in (w,w[::-1]) for i in range(len(w))]
    b = min(map(canon,V))
    best = None
    for v in V:
        if canon(v)!=b: continue
        seen = list(dict.fromkeys(v))
        for tail in I.permutations(sorted(set(range(n))-set(seen))):
            q = {x:i for i,x in enumerate(seen+list(tail))}
            rec = tuple(sorted(tuple(sorted((q[x],q[y]))) for x,y in e))
            if best is None or rec<best: best = rec
    return b,best

def adj(e):
    a = [0]*8
    for x,y in e:
        a[x] |= 1<<y
        a[y] |= 1<<x
    return tuple(a)

def coregen():
    L = {((0,1),((0,1),))}
    for n in range(2,8):
        L = {norm(w[:i]+(x,n)+w[i:],e+((x,n),),n+1)
             for w,e in L for i,x in enumerate(w)}
    C = set(L)
    while L:
        N = set()
        for w,e in L:
            a = adj(e)
            D = sum(max(0,3-s.bit_count()) for s in a)
            for i in range(len(w)):
                v = w[i:]+w[:i]
                x,_,z = v[:3]
                if x!=z and not (a[x]>>z&1) and D-(a[x].bit_count()<3)-(a[z].bit_count()<3)>=6:
                    N.add(norm((x,)+v[2:],e+((x,z),),8))
        L = N-C
        C.update(L)
    return sorted(C)

def abstract(e):
    a = adj(e)
    groups = {}
    for i,x in enumerate(a):
        groups.setdefault(x.bit_count(),[]).append(i)
    return min(tuple(sum(1<<j for j in range(i) if a[x]>>v[j]&1)
                     for i,x in enumerate(v))
               for prod in I.product(*(I.permutations(groups[d]) for d in sorted(groups)))
               for v in [sum(prod,())])

# Generate positive runs first, rather than selecting a terminal count and
# allowing zero-length runs. Every interior junction already has two distinct
# terminals. At an end, retain a singleton precisely if its vertex would
# otherwise have degree below three. Removal is only on the demand side;
# no vertices are deleted from the exterior proper-constraint graph.
@lru_cache(1024)
def minimal_counts(w,leaf,two):
    L = len(w)
    out = set()
    for i in range(L):
        b = w[i:]+w[:i]+(w[i],)
        masks = {}
        for x in range(L+1):
            s = 0
            for y in range(x,L+1):
                bit = 1<<b[y]
                if s&bit: break
                s |= bit
                masks[x,y] = s
        for m in range(1,L+1):
            if (m,L) not in masks: continue
            l,r = 1<<b[0],1<<b[m]
            def visit(x,p,once,twice):
                if x==m:
                    if (leaf|two)&~once: return
                    need = leaf&~twice
                    if need&~(l|r): return
                    if not need: out.add(p)
                    elif l==r:
                        out.add((l,)+p)
                        out.add(p+(r,))
                    else:
                        out.add(((l,) if need&l else ())+p+((r,) if need&r else ()))
                    return
                for y in range(x+1,m+1):
                    s = masks.get((x,y))
                    if s is None: break
                    visit(y,p+(s,),once|s,twice|(once&s))
            visit(0,(),0,0)
    return Counter(map(len,out))

cores = coregen()
assert len(cores)==359
counts = Counter()
for w,e in cores:
    a = adj(e)
    low = [sum(1<<i for i,x in enumerate(a) if x.bit_count()==d) for d in (1,2)]
    counts.update(minimal_counts(w,*low))
print("abstract cores",len({abstract(e) for w,e in cores}),"plane records",len(cores),
      "minimal ordered contact records by width",sorted(counts.items()),
      "total",sum(counts.values()),"seconds",round(time.monotonic()-start,1),flush=True)
assert [counts[k] for k in range(7,15)] == [616009,649369,505397,292906,124912,37555,7179,660]
assert max(counts)==14

# Independent literal open-neighborhood check of the six-port example:
# no demand on a core vertex consults the color on that vertex itself.
e = ((0,1),(0,2),(0,3),(0,4),(0,7),(4,5),(4,6),(4,7))
p = (7,13,57,48,80,211)
k = len(p)
Nbr = [[v for v in range(8) if adj(e)[i]>>v&1]+
       [8+j for j,s in enumerate(p) if s>>i&1] for i in range(8)]
W = tuple(w for w in I.product(range(4),repeat=k) if w==canon(w)
          and all(w[j]!=w[j-1] for j in range(k)))
ind = {w:i for i,w in enumerate(W)}
U = np.array(list(I.product(range(4),repeat=8)),dtype=np.uint8)
cnt = []
for w in W:
    A = np.column_stack((U,np.broadcast_to(w,(len(U),k))))
    good = np.ones(len(U),dtype=bool)
    for N in Nbr:
        seen = sum((A[:,N]==c).any(axis=1).astype(np.uint8) for c in range(4))
        good &= seen>=min(len(N),3)
    cnt.append(int(good.sum()))
b = sum(1<<i for i,n in enumerate(cnt) if n==0)

# Enumerate all partitions, not just maximal pair-compatible coarsenings.
parts = []
def rec(p):
    if len(p)==k:
        if not any(p[a]==p[c] and p[b]==p[d] and p[a]!=p[b]
                   for a,b,c,d in I.combinations(range(k),4)):
            parts.append(p)
    else:
        for x in range(max(p,default=-1)+2):
            rec(p+(x,))
rec(())
def peel(S):
    sizes = [S.bit_count()]
    while True:
        t = S
        for i,w in enumerate(W):
            if not (S>>i&1): continue
            for d in (1,2,3):
                typ = [min(c,c^d) for c in w]
                def allowed(p):
                    if len(set(zip(typ,p)))!=max(p)+1: return False
                    if any(typ[j-1]==typ[j] and p[j-1]!=p[j] for j in range(k)): return False
                    for z in range(1<<(max(p)+1)):
                        v = canon(tuple(c^d if z>>h&1 else c for c,h in zip(w,p)))
                        if not (S>>ind[v]&1): return False
                    return True
                if not any(allowed(p) for p in parts):
                    t ^= 1<<i
                    break
        if t==S: return S,sizes
        S = t
        sizes.append(t.bit_count())
g,sizes = peel(b)

F = ((0,5,6),(0,1,6),(1,2,6),(2,6,7),(2,3,7),(3,4,7),(4,5,7),(5,6,7))
ext = []
for w in W:
    n = 0
    for v in I.product(range(4),repeat=2):
        z = w+v
        n += all(len({z[a],z[b],z[c]})==3 for a,b,c in F)
    ext.append(n)
R = sum(1<<i for i,n in enumerate(ext) if n)
assert g==0x152ef98a and R==0x2ad10475 and not R&g
print("independent six-port check: cyclic rows",len(W),"unrestricted core maps per row",len(U),
      "bad mask",hex(b),"peel sizes",sizes,"fixed mask",hex(g),"cap mask",hex(R),
      "cap row count",R.bit_count(),"raw intersection",(R&b).bit_count(),
      "fixed intersection",(R&g).bit_count(),flush=True)
```
