```python
from collections import Counter
from functools import lru_cache
from math import comb, factorial, prod
import json
import tempfile

# Independent enumeration: generate unordered rooted trees, then forget the
# root but keep its bipartition color. Include every size through h+1.
shapes, sizes, ids = [], [], {}
def children(left, first=0):
    if left == 0:
        yield ()
        return
    for i in range(first, len(sizes)):
        if sizes[i] > left:
            break
        for tail in children(left-sizes[i], i):
            yield (i,) + tail

for n in range(1, 14):
    for ch in list(children(n-1)):
        ids[ch] = len(shapes)
        shapes.append(ch)
        sizes.append(n)

@lru_cache(None)
def root_aut(i):
    return prod(factorial(k) for k in Counter(shapes[i]).values()) * prod(
        root_aut(j) for j in shapes[i])

parts = [(0, 1, (), 1)]
for i in range(len(shapes)):
    adj, A, B = [], [], []
    def build(j, parent, parity):
        v = len(adj)
        adj.append([])
        (A if parity == 0 else B).append(v)
        if parent >= 0:
            adj[v].append(parent)
            adj[parent].append(v)
        for k in shapes[j]:
            build(k, v, parity ^ 1)
    build(i, -1, 0)
    def reroot(v, p):
        return ids[tuple(sorted(reroot(w,v) for w in adj[v] if w != p))]
    roots = [reroot(v,-1) for v in A]
    if min(roots) == i:
        masks = tuple(sum(1 << B.index(w) for w in adj[v]) for v in A)
        parts.append((len(A),len(B),masks,root_aut(i)*roots.count(i)))
parts.sort(key=lambda t:(t[0]+t[1],t))
def enum(a,b,k,first=0):
    if k == 0:
        if a == b == 0:
            yield ()
        return
    for i in range(first,len(parts)):
        x,y,_,_ = parts[i]
        if (x+y)*k > a+b:
            break
        if x<=a and y<=b:
            for tail in enum(a-x,b-y,k-1,i):
                yield (i,)+tail

# Independent checksum: count labeled forests by exposing the component
# containing a specified row, using the bipartite tree count.
@lru_cache(None)
def labeled(a,b,k):
    if a==0:
        return int(b==k)
    if k<=0 or k>a+b:
        return 0
    ans = labeled(a-1,b,k-1)
    for x in range(1,a+1):
        for y in range(1,b+1):
            ans += (comb(a-1,x-1)*comb(b,y)*x**(y-1)*y**(x-1)
                    *labeled(a-x,b-y,k-1))
    return ans

def ids_in(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def transpose(F,s):
    return tuple(sum((1<<x) for x,row in enumerate(F) if row & (1<<y))
                 for y in range(s))

# Deliberately omit the size-three duplicate argument, component bound,
# endpoint budgets, witness disjointness, and global low-copy demand.
# Retain a superset of every tight pure shore, not only intervals.
def options(F,s):
    r=len(F)
    deg=[v.bit_count() for v in F]
    mx=[-99]*(1<<r)
    out={}
    for I in range(1,1<<r):
        vs=list(ids_in(I))
        N, repeated=0,0
        for x in vs:
            repeated |= N & F[x]
            N |= F[x]
        t,j=len(vs),N.bit_count()
        mx[I]=max([t-j]+[mx[I^(1<<x)] for x in vs])
        if N==repeated or j>3:
            continue
        low_neighbors=t+3-j
        q=r-low_neighbors
        if q<0 or mx[I]>t-j:
            continue
        if any(deg[x]+low_neighbors<5 for x in vs):
            continue
        # The q missed low copies must see mixed neighbors outside I.
        if q and r-t<min(4,3 if q<=3 else 4):
            continue
        if 4*q-min(q,3)+sum(max(0,5-deg[x]) for x in vs)>4*r-3:
            continue
        for x in vs:
            for y in ids_in(F[x] & ~repeated):
                out.setdefault((x,y),[]).append(I)
    return out

keepers={}
for r,s,h in [(7,8,11),(7,8,12),(6,9,12)]:
    hist=Counter()
    best=[]
    weight=0
    for C in enum(r,s,15-h):
        a,b=0,0
        F=[]
        for i in C:
            x,y,M,_=parts[i]
            F.extend(v<<b for v in M)
            a+=x
            b+=y
        assert (a,b)==(r,s) and sum(x.bit_count() for x in F)==h
        aut=prod(parts[i][3] for i in C)*prod(factorial(n) for n in Counter(C).values())
        w,rem=divmod(factorial(r)*factorial(s),aut)
        assert not rem
        weight+=w
        U=options(F,s)
        V=options(transpose(F,s),r)
        covered=set(U)|{(x,y) for y,x in V}
        hist[len(covered)]+=1
        if len(covered)==h:
            best.append(F)
    assert weight==labeled(r,s,15-h)
    keepers[f"{r},{s},{h}"]=best
    print((r,s,h),"unrestricted component sizes; forest types",sum(hist.values()),
          "labeled checksum",weight,"individually coverable edge histogram",
          sorted(hist.items()),flush=True)
with tempfile.NamedTemporaryFile(mode="w",prefix="shore15_independent_",suffix=".json",
                                 delete=False) as f:
    json.dump(keepers,f)
    print("forests for common-block test:",f.name,flush=True)
```
