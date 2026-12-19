```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter

def canon(w):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in w)
def cm(cs):
    m = 0
    for c in cs: m |= 1 << c
    return m
def sat(m): return 15 if m.bit_count() >= 3 else m
def pack(ms): return sum(sat(m) << (4*i) for i,m in enumerate(ms))
def unpack(p,n=5): return tuple((p >> (4*i)) & 15 for i in range(n))
def put(S,p):
    if any((p & q) == p for q in S): return
    S.difference_update(q for q in tuple(S) if (p & q) == q)
    S.add(p)
def maximal(seq):
    S = set()
    for x in sorted(set(seq), key=int.bit_count, reverse=True): put(S,x)
    return tuple(sorted(S))
def intersect(A,B):
    return {w:z for w in A.keys() & B.keys()
            if (z:=maximal(a & b for a in A[w] for b in B[w]))}
def common(rels):
    it = iter(rels); A = next(it)
    for B in it: A = intersect(A,B)
    return A

W = [w for w in product(range(4),repeat=5) if w == canon(w)]
P = [w for w in W if len(set(w)) == 3 and all(w[i-1]!=w[i] for i in range(5))]
top = (1<<20)-1
C = []
for m in range(32):
    rel = {}
    for w in W:
        S = set()
        for h in range(4):
            masks = [cm((w[i-1],w[(i+1)%5],h)) for i in range(5)]
            hub = cm(w)
            for i in range(5):
                if not(m>>i&1): continue
                j=(i+1)%5; spare = 15^cm((h,w[i],w[j]))
                if spare.bit_count()!=1: break
                hub |= spare; masks[i] |= spare; masks[j] |= spare
            else:
                if hub.bit_count()>=3: put(S,pack(masks))
        if S: rel[w]=tuple(sorted(S))
    C.append(rel)

L,R,H,O = (0,1,2,6,5),(0,5,6,3,4),(2,3,6),tuple(range(5))
N=[set() for _ in range(7)]
for cyc in (L,R,H,O):
    for i,v in enumerate(cyc):
        N[v].add(cyc[i-1]); N[cyc[i-1]].add(v)

@lru_cache(None)
def namemap(w):
    names=tuple(dict.fromkeys(w))
    perm=names+tuple(c for c in range(4) if c not in names)
    return tuple(cm(perm[c] for c in range(4) if m>>c&1) for m in range(16))
@lru_cache(None)
def translate(ms,w,cyc):
    tr=namemap(w)
    return tuple(sum(tr[q] << (4*v) for v,q in zip(cyc,unpack(s))) for s in ms)

dispatch=[[],[]]
for w in product(range(4),repeat=7):
    if w!=canon(w): continue
    l,r = (tuple(w[v] for v in cyc) for cyc in (L,R))
    m=[cm(w[u] for u in ns) for ns in N]
    for g in (0,1):
        if g:
            if len({w[v] for v in H})!=3:continue
            for v in H:m[v]=15
        dispatch[g].append((w[:5],canon(l),l,canon(r),r,pack(m)))
@lru_cache(None)
def rootmask(s):
    if any(((s>>(4*i))&15).bit_count()<3 for i in (5,6)):return -1
    return pack(unpack(s))
def join(A,B,g,only=None,stop_on_finish=False):
    ans={}
    for w,kl,l,kr,r,b in dispatch[g]:
        if (only is not None and w not in only) or kl not in A or kr not in B:continue
        S=ans.setdefault(w,set())
        if top in S:continue
        for a1 in translate(A[kl],l,L):
            ab=a1|b
            for a2 in translate(B[kr],r,R):
                z=rootmask(ab|a2)
                if z<0:continue
                if z==top and stop_on_finish:return True
                put(S,z)
                if z==top:break
            if top in S:break
    if stop_on_finish:return False
    return {w:tuple(sorted(S)) for w,S in ans.items() if S}

# At a non-root occurrence the parent can use any dihedral placement.
def oriented(A,k,d):
    B={}
    for w,ms in A.items():
        perm=[(k+d*i)%5 for i in range(5)]
        u=tuple(w[i] for i in perm)
        oldtonew=tuple(dict.fromkeys(u))+tuple(c for c in range(4) if c not in u)
        tr=tuple(cm(oldtonew.index(c) for c in range(4) if m>>c&1) for m in range(16))
        B[canon(u)]=tuple(sorted(sum(tr[(s>>(4*p))&15]<<(4*i) for i,p in enumerate(perm)) for s in ms))
    return B
def orbitmeet(A):
    return common(oriented(A,k,d) for k,d in product(range(5),(1,-1)))
def stat(A):return (len(A),sum(map(len,A.values())),sum(top in ms for ms in A.values()))

U0=common(C)
print("universal cap guarantees (words, maximal masks, finished)",stat(U0),
      "sample",[(w,[f"{s:05x}" for s in U0[w]]) for w in P[:1]],flush=True)
U=U0
for it in range(20):
    js=[join(U,U,g,only=U) for g in (0,1)]
    V=orbitmeet(common([U,*js]))
    print("universal cap/junction iteration",it+1,stat(V),flush=True)
    if U==V:break
    U=V
print("final universal invariant",[(w,[f"{s:05x}" for s in ms]) for w,ms in sorted(U.items())],flush=True)

# Separate leaf and nonleaf at the root. A nonleaf may have guarantees
# stronger than U, as it is never itself a cap. Keep its actual placement.
def signature(A):return tuple(sorted(A.items()))
D={}
for g in (0,1):
    B=join(U,U,g)
    print("first junction over universal inputs",g,stat(B),flush=True)
    for k,d in product(range(5),(1,-1)):
        V=oriented(B,k,d)
        D[signature(V)]=V
T=list(D.values())
classes=(C,T)
for i,j in product(range(2),repeat=2):
    for g in (0,1):
        total=len(classes[i])*len(classes[j])
        yes=sum(join(a,b,g,stop_on_finish=True) for a,b in product(classes[i],classes[j]))
        print("root child types (0=cap, 1=nonleaf)",i,j,"guard",g,"finished",yes,"/",total,flush=True)
```
