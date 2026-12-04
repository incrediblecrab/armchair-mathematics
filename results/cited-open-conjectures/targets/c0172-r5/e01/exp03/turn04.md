```python
from itertools import permutations, product
from functools import lru_cache
from collections import Counter
import hashlib
import numpy as np

# Recover exact whole tables (including dominated rows) for recursively
# decorated double fans. A slot has 27 ordinary symbols and one bare-edge
# symbol so that a forgotten vertex of degree two is tested at threshold two.
C = range(4)
B = [1 << i for i in C]
cap = tuple(15 if s.bit_count() >= 3 else s for s in range(16))
M = [s for s in range(1, 16) if cap[s] == s]
P = list(permutations(C))
PM = {p: tuple(sum(B[p[i]] for i in C if s & B[i]) for s in range(16)) for p in P}
@lru_cache(None)
def norm(c,m):
    return min((tuple(p[i] for i in c),tuple(PM[p][x] for x in m)) for p in P)
rows = [(a,b,m,n) for a,b in product(C,repeat=2) for m in M if m&B[b]
        for n in M if n&B[a]]
rep = {r:sum(norm(r[:2],r[2:]),()) for r in rows}
reps = sorted(set(rep.values()))
idx = {r:reps.index(v) for r,v in rep.items()}
assert len(reps)==27
bare = 1<<27
opts, outbit = {}, {}
for a,b in product(C,repeat=2):
    opts[a,b] = np.array([(idx[x,y,m,n],m,n) for x,y,m,n in rows if (x,y)==(a,b)]
                          + [(27,B[b],B[a])], dtype=np.intp)
    ob = np.zeros((16,16),np.uint32)
    for m,n in product(range(16),repeat=2):
        if m&B[b] and n&B[a]:
            ob[m,n] = 1<<idx[a,b,cap[m],cap[n]]
    outbit[a,b] = ob

def mask(*xs):
    return cap[sum(B[i] for i in set(xs))]
kernels = {}
def submit(desc,rs):
    rs = set(rs)
    assert rs, desc
    k = len(next(iter(rs))[0])
    for s,sign in product(range(k),(1,-1)):
        order = tuple((s+sign*i)%k for i in range(k))
        h = set()
        for c,m,d in rs:
            cc,mm = norm(tuple(c[i] for i in order),tuple(m[i] for i in order))
            h.add((cc,mm,tuple(bool(d[i]) for i in order[1:-1])))
        kernels.setdefault(frozenset(h),desc+(s,sign))

submit(("triangle",),[(c,tuple(mask(c[i-1],c[(i+1)%3]) for i in range(3)),(1,1,1))
                      for c in product(C,repeat=3)])
S = frozenset((q,f,g,f,g,mask(f,g)) for q,f,g in product(range(2),C,C))
seen = {}
n = 2
while (min(n,3),S) not in seen:
    seen[min(n,3),S] = n
    submit(("open",n),[((0,f,q,l),(s,mask(0,q,g),s,mask(0,q,u)),(n==2,0,n==2,0))
                       for q,f,g,u,l,s in S])
    submit(("closed-pole-face",n),[((0,q,f),(cap[s|B[q]],cap[s|1],mask(0,q,g)),(0,0,0))
                                   for q,f,g,u,l,s in S if mask(0,q,u)==15])
    S = frozenset((q,f,g,l,v,cap[s|B[v]]) for q,f,g,u,l,s in S for v in C
                  if mask(0,q,u,v)==15)
    n+=1
print("perimeter path repeat",n,seen[min(n,3),S],flush=True)

halves = []
T = frozenset((q,-1,f,B[f]) for q,f in product(range(2),C))
while T not in halves:
    halves.append(T)
    T = frozenset((q,l,v,cap[s|B[v]]) for q,u,l,s in T for v in C
                  if cap[1|B[q]|B[v]|(0 if u==-1 else B[u])] == 15)
for i,A in enumerate(halves,1):
    for j,D in enumerate(halves,1):
        submit(("closed-path-face",i,j),[
            ((0,x,y),(cap[s|t|B[q]],cap[1|B[q]|B[y]|(0 if u==-1 else B[u])],
                      cap[1|B[q]|B[x]|(0 if v==-1 else B[v])]),(0,0,0))
            for q,u,x,s in A for qq,v,y,t in D if qq==q and cap[s|t|1]==15])
print("split-path repeat",len(halves)+1,halves.index(T)+1,"unpruned kernels",len(kernels),flush=True)

pop = np.array([s.bit_count() for s in range(16)])
@lru_cache(None)
def coordinates(c):
    k = len(c)-1
    I,L,R = [],[],[]
    key = 0
    for i in range(k):
        shape = [1]*k
        shape[i] = 26
        j,l,r = (v.reshape(shape) for v in opts[c[i],c[i+1]].T)
        I.append(j); L.append(l); R.append(r)
        key = key*28+j
    return I,L,R,key.ravel()
ops = {2:{},3:{}}
triangle = None
for h,desc in kernels.items():
    k = len(next(iter(h))[0])-1
    t = np.zeros((28,)*k,np.uint32)
    for c,m,d in h:
        I,L,R,key = coordinates(c)
        good = True
        for i in range(1,k):
            size = pop[m[i]|R[i-1]|L[i]]
            good = good & ((size>=3) | ((size==2) & d[i-1] & (I[i-1]==27) & (I[i]==27)))
        z = np.where(good,outbit[c[0],c[-1]][m[0]|L[0],m[-1]|R[-1]],np.uint32(0))
        np.bitwise_or.at(t.ravel(),key,z.ravel())
    ops[k].setdefault(t.tobytes(),(t,desc,()))
    if desc[0]=="triangle":
        triangle=t
ear = int(triangle[27,27])
eids = [i for i in range(27) if ear>>i&1]
assert ear==0x104800 and int(np.bitwise_or.reduce(triangle[np.ix_(eids,eids)].ravel()))==0x6500340
print("distinct exact slot tensors",[(k,len(v)) for k,v in ops.items()],flush=True)

# Contract one fixed child relation at a time. Identical partial tensors,
# not unions of different tensors, can share a representative derivation.
trees = {bare:"edge",ear:"ear"}
while True:
    ts = list(trees)
    selects = [[i for i in range(28) if t>>i&1] for t in ts]
    assert all(selects)
    width = max(map(len,selects))
    inds = np.array([v+[v[-1]]*(width-len(v)) for v in selects])
    for k in (2,3):
        layer = ops[k]
        for depth in range(k):
            nxt = {}
            for h,desc,word in layer.values():
                for j in range(0,len(ts),32):
                    vv = np.bitwise_or.reduce(h[inds[j:j+32]],axis=1)
                    if depth+1==k:
                        for v,off in zip(*np.unique(vv,return_index=True)):
                            trees.setdefault(int(v),(desc,word+(ts[j+int(off)],)))
                    else:
                        for off,v in enumerate(vv):
                            key = v.tobytes()
                            if key not in nxt:
                                nxt[key] = (v.copy(),desc,word+(ts[j+off],))
            layer=nxt
    print("full decorated fan closure",len(ts),"->",len(trees),flush=True)
    if len(ts)==len(trees) or 0 in trees:
        break
diff = sum(1<<j for j,(a,b,m,n) in enumerate(reps) if a!=b)
eq = (1<<27)-1-diff
def frontier(t):
    if t==bare: return bare
    rs = [r for r in rows if t>>idx[r]&1]
    return sum(1<<j for j in {idx[a,b,m,n] for a,b,m,n in rs
               if not any((a,b)==(x,y) and (m,n)!=(u,v) and (m&u)==m and (n&v)==n
                          for x,y,u,v in rs)})
print("maximal-row projections",len(set(map(frontier,trees))))
print("equal/unequal possibilities",dict(Counter((t==bare or bool(t&eq),t==bare or bool(t&diff))
                                                  for t in trees)))
print("SHA256 of ascending four-byte little-endian whole tables, bare=2^27:",
      hashlib.sha256(b''.join(t.to_bytes(4,'little') for t in sorted(trees))).hexdigest())
bad = [t for t in trees if t!=bare and not t&diff]
print("no-unequal branches",[(hex(t),trees[t]) for t in bad[:5]])
if not bad:
    print("octahedron accepts",len(trees)**3,"ordered exact-table triples")

# Count the immediate wheel-ear interaction directly on open neighborhoods,
# with one representative of each dihedral orbit of five-slot attachments.
for pattern in ("00000","10000","11000","10100","11100","11010","11110","11111"):
    es = [i for i,b in enumerate(pattern) if b=="1"]
    count = 0
    example = None
    for rim in product(C,repeat=5):
        if len(set(rim))<3 or any(rim[i]==rim[(i+1)%5] for i in es):
            continue
        base = [1|B[rim[i-1]]|B[rim[(i+1)%5]] for i in range(5)]
        for tips in product(C,repeat=len(es)):
            m = base.copy()
            for i,t in zip(es,tips):
                m[i] |= B[t]; m[(i+1)%5] |= B[t]
            if all(x.bit_count()>=3 for x in m):
                count+=4  # fixed hub color 0
                if example is None:
                    example=(0,rim,tips,[x.bit_count() for x in m])
    print("wheel ear slots",pattern,"valid labeled colorings",count,
          ("hub,rim,tips,rim-seen "+str(example)) if pattern=="11111" else "",flush=True)
```
