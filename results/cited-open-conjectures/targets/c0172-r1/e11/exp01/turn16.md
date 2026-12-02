```python
import itertools as I
from collections import Counter
from functools import lru_cache
import numpy as np

# Assemble the five-port survivor as an actual disk. No cycle inequalities
# are imposed by the counting routine, even on the five terminals.
U = tuple(range(8))
T = tuple(range(8,13))
bare = ((0,5,7),(5,6,7),(0,6,7),
        (1,8,9),(1,0,9),(0,2,9),(2,9,10),(2,0,10),(0,3,10),
        (3,10,11),(3,0,11),(0,4,11),(4,11,12),(4,0,12),(0,5,12))
rim = (1,8,12,5,6,0)
def edges(f):
    return [tuple(sorted(e)) for e in I.combinations(f,2)]

def checkdisk(F,b):
    # Check boundary edges, Euler characteristic, connectedness and local
    # links. Thus the abstract triangle complex is a disk with the given rim.
    E = Counter(e for f in F for e in edges(f))
    V = set.union(*(set(f) for f in F))
    assert set(E.values()) <= {1,2} and len(V)-len(E)+len(F)==1
    assert {e for e,n in E.items() if n==1} == {
        tuple(sorted((x,y))) for x,y in zip(b,b[1:]+b[:1])}
    def connected(es,verts):
        S = {next(iter(verts))}
        while True:
            Q = S|{y for x,y in es if x in S}|{x for x,y in es if y in S}
            if Q==S: return S==verts
            S=Q
    assert connected(E,V)
    for x in V:
        link = [tuple(y for y in f if y!=x) for f in F if x in f]
        D = Counter(v for e in link for v in e)
        assert connected(link,set(D)) and set(D.values())<={1,2}
        assert sum(d==1 for d in D.values())==2*(x in b)
    return {x:{y for y in V if tuple(sorted((x,y))) in E} for x in V}

def canon(w):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in w)
def orbitsize(w):
    return (1,4,12,24,24)[len(set(w))]
pc = np.array([i.bit_count() for i in range(16)],np.uint8)
A = np.array(list(I.product(range(4),repeat=8)),np.uint8)
B = (1<<A).astype(np.uint8)
def corecolorbits(N):
    return np.bitwise_or.reduce(B[:,list(sorted(N))],axis=1,initial=0)

@lru_cache(None)
def triangulations(v):
    if len(v)<3: return ((),)
    return tuple(((v[0],x,v[-1]),)+p+q
                 for i,x in enumerate(v[1:-1],1)
                 for p in triangulations(v[:i+1]) for q in triangulations(v[i:]))
wheel = tuple((T[j-1],T[j],13) for j in range(5))
caps = triangulations(T)+(wheel,)
graphs = Counter()
sums = Counter()
smallest = {}
example = {}
rows_checked = set()

for cap in caps:
    base = bare+cap
    N0 = checkdisk(base,rim)
    V = tuple(sorted(set(N0)-set(U)))
    internal = {x:corecolorbits(N0[x]&set(U)) for x in N0}
    assert [sum(1<<x for x in N0[t]&set(U)) for t in T]==[2,7,13,25,49]

    @lru_cache(None)
    def goodU(w):
        ok = np.ones(len(A),bool)
        for x in U:
            ext = 0
            for y in N0[x]-set(U):
                ext |= 1<<w[y-8]
            ok &= pc[internal[x]|ext]>=min(3,len(N0[x]))
        return np.flatnonzero(ok)

    for mask in range(1,1<<len(cap)):
        marked = tuple(f for i,f in enumerate(cap) if mask>>i&1)
        if set.union(*(set(f) for f in marked)) != set(V):
            continue
        n = len(N0)
        F = bare+tuple(f for i,f in enumerate(cap) if not(mask>>i&1))+tuple(
            (a,b,n+i) for i,f in enumerate(marked) for a,b in edges(f))
        N = checkdisk(F,rim)
        C = tuple(range(n,n+len(marked)))
        assert all(N[x]==N0[x] for x in U)
        cs = np.array(list(I.product(range(4),repeat=len(C))),np.uint8)
        centerbits = [(np.bitwise_or.reduce(1<<cs[:,[c-n for c in sorted(N[x]&set(C))]],
                                           axis=1,initial=0)).astype(np.uint8) for x in V]
        valid = 0
        exterior_words = set()
        good_words = set()
        witness = None
        for w in I.product(range(4),repeat=len(V)):
            if w!=canon(w): continue
            # This restriction follows from the open-neighborhood demand at
            # EACH added degree-three vertex; it does not restrict its color.
            if any(len({w[x-8] for x in f})<3 for f in marked): continue
            exterior_words.add(w[:5])
            uu = goodU(w)
            if not len(uu): continue
            S = np.empty((len(uu),len(V)),np.uint8)
            for i,x in enumerate(V):
                extra = 0
                for y in N0[x]&set(V):
                    extra |= 1<<w[y-8]
                S[:,i] = internal[x][uu]|extra
            uniq,ix,nn = np.unique(S,axis=0,return_index=True,return_counts=True)
            count = 0
            for v,j,m in zip(uniq,ix,nn):
                allow = np.ones(len(cs),bool)
                for i,x in enumerate(V):
                    allow &= pc[v[i]|centerbits[i]]>=min(3,len(N[x]))
                cnt = int(allow.sum())
                count += int(m)*cnt
                if cnt and witness is None:
                    witness = tuple(map(int,A[uu[j]]))+w+tuple(map(int,cs[np.flatnonzero(allow)[0]]))
            if count: good_words.add(w[:5])
            valid += orbitsize(w)*count
        assert witness is not None
        assert all(len({witness[y] for y in N[x]})>=min(len(N[x]),3) for x in N)
        typ = "wheel" if cap==wheel else "polygon"
        graphs[typ]+=1
        sums[typ]+=valid
        if typ not in smallest or valid<smallest[typ]:
            smallest[typ]=valid
            example[typ]=(cap,mask,witness)
        if mask==(1<<len(cap))-1:
            print("fully marked",typ,cap,"external row orbits",len(exterior_words),
                  "extending orbits",len(good_words),"labeled solutions",valid,
                  "witness","".join(map(str,witness)),flush=True)
            if typ=="wheel":
                allcyc = [w for w in I.product(range(4),repeat=5) if w==canon(w)
                          and all(w[j]!=w[j-1] for j in range(5))]
                exact = {''.join(map(str,w)):len(goodU(w+((max(set(range(4))-set(w)),)
                                       if len(set(w))<4 else (0,)))) for w in allcyc}
                print("U-extension counts for all cyclically proper five-port rows",exact,flush=True)
                assert all(bool(n)==(len(set(w))==3) for w,n in exact.items())
    goodU.cache_clear()
print("graphs with U exactly untouched",dict(graphs),"labeled solution totals by type",dict(sums),
      "minima",smallest,"minimum examples (cap faces, mask, witness)",example)
```
