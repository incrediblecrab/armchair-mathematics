```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
import numpy as np

# Test larger heptagonal disks with short even cycles: arbitrary sequences
# of nested unit C4, C6 and C7 rims, capped by a triangulated polygon whose
# triangles can have any of the previously certified recursive fillings.
start=monotonic()
sizes=(4,6,7)
P=tuple(sum(1<<j for j in c) for c in combinations(range(5),2))
palette=list(permutations(range(5)))
def edge(a,b): return min(a,b),max(a,b)
def act(m,n,s,r):
    return sum(1<<((s*i+r)%n) for i in range(n) if m>>i&1)
def sym(law,n):
    return min(tuple(sorted(act(x,n,s,r) for x in law)) for s in (-1,1) for r in range(n))

laws={}; colors={}; classes={}; orbit={}; labeled={}
for n in sizes:
    L=set()
    def visit(w):
        if len(w)==n:
            if not w[-1]&w[0]:
                L.add(tuple(sorted(sum(1<<i for i,a in enumerate(w) if a>>j&1)
                                   for j in range(5))))
        else:
            for a in P:
                if not w or not a&w[-1]: visit(w+(a,))
    visit(())
    laws[n]=sorted(L)
    colors[n]=[tuple(sum(1<<j for j,m in enumerate(law) if m>>i&1) for i in range(n))
               for law in laws[n]]
    classes[n]=sorted({sym(l,n) for l in L})
    orbit[n]=[classes[n].index(sym(l,n)) for l in laws[n]]
    labeled[n]=np.array([[[sum(1<<p[j] for j in range(5) if a>>j&1) for a in col]
                           for p in palette] for col in colors[n]],np.uint8)
print("Ring sizes / labeled laws / dihedral classes:",
      [(n,len(laws[n]),len(classes[n])) for n in sizes],flush=True)

# Exact sufficient sets for the innermost cap, using the previously
# verified three-port invariant in the same palette-orbit ordering.
idx={}
for x in product(P,repeat=3):
    if x not in idx:
        j=len(set(idx.values()))
        for p in palette:
            idx[tuple(sum(1<<p[i] for i in range(5) if a>>i&1) for a in x)]=j
Ls=[L for L in product((1,2,3),repeat=3) if sum(L) not in (3,5)]
inv=dict(zip(Ls,[24576,5120,7168,26624,22528,516,772,91,234,644,
                 370,422,24832,17152,5248,2168,3240,4736,10544,23520]))
def cycles(n,E):
    adj=[set() for _ in range(n)]
    for a,b in E: adj[a].add(b); adj[b].add(a)
    out=set()
    def dfs(w):
        u=w[-1]
        if len(w)>=3 and w[0] in adj[u] and w[1]<u:
            out.add(tuple(sorted(edge(w[i-1],w[i]) for i in range(len(w)))))
        if len(w)<5:
            for v in adj[u]:
                if v>w[0] and v not in w: dfs(w+(v,))
    for u in range(n): dfs((u,))
    return out

@lru_cache(None)
def triang(i,j):
    if j==i+1: return ((),)
    return tuple(a+b+((i,k,j),) for k in range(i+1,j)
                 for a in triang(i,k) for b in triang(k,j))

safe={}
for n in sizes:
    rim={edge(i,(i+1)%n) for i in range(n)}
    mask=(1<<len(classes[n]))-1; eligible=0
    for faces in triang(0,n-1):
        ed=[tuple(combinations(f,2)) for f in faces]
        H=set().union(*ed); chords=sorted(H-rim); short=cycles(n,H)
        for ls in product((1,2,3),repeat=len(chords)):
            E=dict.fromkeys(rim,1); E.update(zip(chords,ls))
            if any(sum(E[e] for e in c) in (3,5) for c in short): continue
            eligible+=1
            targets=[inv[tuple(E[e] for e in es)] for es in ed]
            for j,col in enumerate(colors[n]):
                if any(not (m>>idx[tuple(col[i] for i in f)]&1) for f,m in zip(faces,targets)):
                    mask &= ~(1<<orbit[n][j])
    safe[n]=mask
    print("Cap",n,"eligible triangulation/length profiles",eligible,
          "uniformly guaranteed orbit IDs",[i for i in range(len(classes[n])) if mask>>i&1])

# A complete finite transfer test. For each outer law orbit, collect
# possible sets of reachable inner law orbits, separately for each pair
# of rim sizes. Only inclusion-minimal sets affect the fixed-point test.
def bracelet(w):
    return min(t[i:]+t[:i] for t in (w,w[::-1]) for i in range(len(w)))
@lru_cache(None)
def lengthrows(k):
    out=[]
    def extend(w):
        if len(w)==k:
            if w[-1]+w[0] not in (2,4): out.append(w)
        else:
            for x in (1,2,3):
                if not w or x+w[-1] not in (2,4): extend(w+(x,))
    extend(())
    return np.array(out,np.int8)

requirements=defaultdict(set)
for n,m in product(sizes,repeat=2):
    k=n+m
    ws=sorted({bracelet(tuple(int(i in a) for i in range(k))) for a in combinations(range(k),n)})
    rim={edge(i,(i+1)%n) for i in range(n)}|{edge(n+j,n+(j+1)%m) for j in range(m)}
    X=labeled[m]
    table=np.zeros((len(laws[n]),n,m,4,len(laws[m]),2),dtype=np.uint64)
    for j,c in enumerate(colors[n]):
        for a,b in product(range(n),range(m)):
            x=X[:,:,b]
            for l,allowed in enumerate(((x&c[a])==0,(x&c[a])!=0,x!=c[a]),1):
                buf=np.zeros((len(laws[m]),128),np.uint8); buf[:,:120]=allowed
                table[j,a,b,l]=np.packbits(buf,axis=1,bitorder="little").view("<u8")
    rows=lengthrows(k)
    total=0; zero=0
    for w in ws:
        a=b=0; bridges=[]
        for z in w:
            bridges.append((a,n+b))
            if z: a=(a+1)%n
            else: b=(b+1)%m
        ix={e:i for i,e in enumerate(bridges)}
        good=np.ones(len(rows),bool)
        for i,e in enumerate(bridges):
            if ix[e]!=i: good &= rows[:,i]==rows[:,ix[e]]
        for c in cycles(k,rim|set(bridges)):
            inds=[ix[e] for e in c if e in ix]
            d=len(c)-len(inds)+rows[:,inds].sum(axis=1)
            good &= (d!=3)&(d!=5)
        rs=rows[good]; total+=len(rs)
        if not len(rs): continue
        for j in range(len(laws[n])):
            allowed=np.full((len(rs),len(laws[m]),2),np.iinfo(np.uint64).max,np.uint64)
            for i,(a,b) in enumerate(bridges): allowed &= table[j,a,b-n][rs[:,i]]
            yes=np.any(allowed!=0,axis=2)
            v=np.zeros(len(rs),np.uint32)
            for t,o in enumerate(orbit[m]): v |= yes[:,t].astype(np.uint32)<<o
            zero+=int(np.sum(v==0))
            requirements[n,m,orbit[n][j]].update(map(int,np.unique(v)))
    for j in range(len(classes[n])):
        T=requirements[n,m,j]
        requirements[n,m,j]={a for a in T if not any(a!=b and a&b==b for b in T)}
    print("Outer/inner",n,m,"bracelets / eligible saturated profiles / empty labeled rows:",
          len(ws),total,zero,flush=True)

rounds=0
while True:
    nxt=safe.copy()
    for (n,m,j),sets in requirements.items():
        if any(not (x&safe[m]) for x in sets): nxt[n] &= ~(1<<j)
    if nxt==safe: break
    rounds+=1; safe=nxt
    print("After collar depth",rounds,"guaranteed class masks",safe)
for n in sizes:
    print("Arbitrary depth, rim",n,"guaranteed labeled laws",
          sum((safe[n]>>j)&1 for j in orbit[n]),"of",len(laws[n]),
          "guaranteed dihedral representatives",
          [c for j,c in enumerate(classes[n]) if safe[n]>>j&1])
print("All twisted pairs with these heptagonal exteriors share a (5:2) law:",
      safe[7] != 0,"elapsed",round(monotonic()-start,1))
```
