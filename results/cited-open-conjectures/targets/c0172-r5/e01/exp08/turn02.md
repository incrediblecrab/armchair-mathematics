```python
from collections import defaultdict, deque, Counter
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import or_
import numpy as np

def e(a,b):
    return (min(a,b),max(a,b))

def tri(a,b,c):
    return tuple(sorted((a,b,c)))

def inc(F):
    D = defaultdict(list)
    for a,b,c in F:
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            D[e(x,y)].append(z)
    return D

def cap(n,h,p=None):
    if p is None:
        return {tri(h,i,(i+1)%n) for i in range(n)}
    return {tri(p,(p+i)%n,(p+i+1)%n) for i in range(1,n-1)}

def roots(F):
    for (x,y),(a,b) in inc(F).items():
        D = inc(F-{tri(x,y,a),tri(x,y,b)})
        out = (x,a,y,b)
        for i,h in enumerate(out):
            for d in (1,-1):
                l,r = out[(i-d)%4],out[(i+d)%4]
                ix = {h:0,l:1,r:2}
                q = deque([(h,l)])
                vis = set()
                while q:
                    u,v = q.popleft()
                    for w in D[e(u,v)]:
                        f = tri(u,v,w)
                        if f not in vis:
                            vis.add(f)
                            if w not in ix:
                                ix[w] = len(ix)
                            q.extend(((u,w),(w,v)))
                yield tuple(sorted(e(ix[u],ix[v]) for u,v in D))

hexes = set(roots(cap(6,6)|cap(6,7)))
pent = set()
for p,q in product([None,*range(5)],repeat=2):
    A,B = cap(5,5,p),cap(5,6,q)
    if len(inc(A).keys() & inc(B).keys()) != 5:
        continue
    F = A|B
    D = inc(F)
    for (x,y),(a,b) in D.items():
        if e(a,b) not in D:
            pent.add(frozenset(F-{tri(x,y,a),tri(x,y,b)}|{tri(a,b,x),tri(a,b,y)}))
pents = {E for F in pent for E in roots(F)}
edges = {("W",0):((0,1),(0,2),(1,2))}
for name,tiles in (("H",hexes),("P",pents)):
    edges.update({(name,i):E for i,E in enumerate(sorted(tiles))})
assert (len(hexes),len(pents)) == (6,75)

pc = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
subs = [[t for t in range(16) if t&s == t] for s in range(16)]
M = (1<<64)-1
diag = sum(1<<(65*i) for i in range(64))
triples = (7,11,13,14)

@lru_cache(None)
def contribution(l,r,a,b):
    rows = sum(1<<(64*(16*l+i)) for i in range(16) if (a|i).bit_count() >= 3)
    outs = sum(1<<(16*r+j) for j in subs[b])
    return rows*outs

def transfer(E):
    n = 1+max(max(t) for t in E)
    k = np.arange(4**(n-1),dtype=np.uint32)
    c = [np.zeros_like(k)]+[(k>>(2*i))&3 for i in range(n-1)]
    bits = [1<<x for x in c]
    ok = np.ones(k.shape,dtype=bool)
    masks = []
    for v in range(n):
        N = [a+b-v for a,b in E if v in (a,b)]
        m = np.bitwise_or.reduce([bits[w] for w in N])
        masks.append(m)
        if v >= 3:
            ok &= pc[m] >= min(3,len(N))
    code = (c[1]<<14)|(c[2]<<12)|(masks[1]<<8)|(masks[2]<<4)|masks[0]
    by_h = [0]*16
    for z in map(int,np.unique(code[ok])):
        by_h[z&15] |= contribution(z>>14,(z>>12)&3,(z>>8)&15,(z>>4)&15)
    # Component s guarantees the hub sees every color in s. Allow emitting
    # submasks: replacing a guarantee by the actual larger mask never hurts.
    return tuple(reduce(or_,(by_h[t] for t in range(16) if t&s==s),0) for s in range(15))

def below(A,B):
    return all(a&b == a for a,b in zip(A,B))

def minimal(pairs):
    kept = {}
    for A in sorted(pairs,key=lambda X:sum(x.bit_count() for x in X)):
        if not any(below(B,A) for B in kept):
            kept[A] = pairs[A]
    return kept

def right_multiplier(B):
    rows = tuple(tuple((b>>(64*j))&M for j in range(64)) for b in B)
    @lru_cache(maxsize=131072)
    def reach(s,mask):
        if not mask:
            return 0
        bit = mask & -mask
        return rows[s][bit.bit_length()-1] | reach(s,mask^bit)
    def times(A):
        ar = [tuple((a>>(64*j))&M for j in range(64)) for a in A]
        out = []
        for s in range(15):
            rr = [0]*64
            for t in subs[s]:
                for j,x in enumerate(ar[t]):
                    rr[j] |= reach(s^t,x)
            out.append(sum(x<<(64*j) for j,x in enumerate(rr)))
        return tuple(out)
    return times

raw = {transfer(E):(i,) for i,E in edges.items()}
basis = minimal(raw)
print("Joint alphabet W,H,P:",len(edges),"exact guaranteed-mask relations:",len(raw),
      "inclusion-minimal:",len(basis),flush=True)
for A,(i,) in basis.items():
    print("basis",i,"H,L,R=0,1,2",edges[i],flush=True)

mult = [(right_multiplier(B),w) for B,w in basis.items()]
front = basis
history = {}
for k in range(1,13):
    good = sum(any(A[s]&diag for s in triples) for A in front)
    print("length",k,"minimal unexplored products",len(front),
          "with 3-color hub diagonal",good,flush=True)
    if k >= 3:
        if good != len(front):
            A,w = next((A,w) for A,w in front.items() if not any(A[s]&diag for s in triples))
            print("REJECTED WORD",w,"edges in order:",[edges[i] for i in w],flush=True)
            print("diagonal state counts by hub triple:",
                  [(s,(A[s]&diag).bit_count()) for s in triples],flush=True)
            break
        front = {A:w for A,w in front.items() if not any(below(B,A) for B in history)}
        if not front:
            print("CLOSED: every cyclic mixed word of every length >=3 accepts.",flush=True)
            break
        history = minimal({**history,**front})
    if len(front)*len(basis)>6000 or k==12:
        print("Frontier limit; no all-length claim.",flush=True)
        break
    nxt = {}
    for A,u in front.items():
        for times,v in mult:
            C = times(A)
            nxt.setdefault(C,u+v)
    front = minimal(nxt)
```
