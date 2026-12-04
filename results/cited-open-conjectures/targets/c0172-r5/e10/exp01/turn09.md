```python
from functools import lru_cache
from itertools import combinations, product, permutations

# Grow an opposite arc of length two to arbitrary depth. A layer is a
# triangulated quadrilateral (p,x,q,y), with x exposed to the original
# disk and y exposed to the next layer. Only p,q persist across layers.
@lru_cache(None)
def disks(P,I):
    if len(P)==2:
        return ((),) if not I else ()
    u,v=P[0],P[-1]
    out=[]
    for h in range(1,len(P)-1):
        f=tuple(sorted((u,v,P[h])))
        for m in range(1<<len(I)):
            L=tuple(x for i,x in enumerate(I) if m>>i&1)
            R=tuple(x for x in I if x not in L)
            for A in disks(P[:h+1],L):
                for B in disks(P[h:],R):
                    out.append(tuple(sorted(A+B+(f,))))
    for x in I:
        for A in disks(P+(x,),tuple(y for y in I if y!=x)):
            if not any(u in f and v in f for f in A):
                out.append(tuple(sorted(A+(tuple(sorted((u,v,x))),))))
    return tuple(out)

def norm(p):
    d={}
    return tuple(d.setdefault(v,len(d)) for v in p)

tr=tuple(p for p in product(range(4),repeat=3) if p==norm(p))
Ix={p:i for i,p in enumerate(tr)}
sat=tuple(15 if m.bit_count()>=3 else m for m in range(16))
perm=list(permutations(range(4)))
rename={}
for p in product(range(4),repeat=3):
    key=norm(p)
    g=next(g for g in perm if tuple(g[a] for a in key)==p)
    rename[p]=(Ix[key],tuple(sum(1<<g[a] for a in range(4) if m>>a&1) for m in range(16)))

def maximal(S):
    out=[]
    for x in sorted(set(S),key=int.bit_count,reverse=True):
        if not any((x|y)==y for y in out): out.append(x)
    return tuple(sorted(out))

@lru_cache(None)
def named(T,p):
    i,g=rename[p]
    return tuple(g[x&15]|(g[(x>>4)&15]<<4)|(g[x>>8]<<8) for x in T[i])

def harder(A,B):
    return all(all(any((x|y)==y for y in bb) for x in aa) for aa,bb in zip(A,B))

def maketile(n,F,m):
    E={e for f in F for e in combinations(f,2)}
    N=[{w for f in F if v in f for w in f if v!=w} for v in range(n)]
    marked=[f for h,f in enumerate(F) if m>>h&1]
    covered=set().union(*marked)
    outerneed=min(3,len(N[3])+sum(3 in f for f in marked))
    tab=[]
    for p in tr:
        for y in range(4):
            rows=[]
            for q in product(range(4),repeat=n-4):
                c=p+(y,)+q
                if any(len({c[v] for v in f})!=3 for f in marked): continue
                masks=[15 if v in covered else sat[sum(1<<a for a in {c[w] for w in N[v]})]
                       for v in range(n)]
                if any(masks[v].bit_count()<min(3,len(N[v])) for v in range(4,n)): continue
                rows.append(sum(a<<(4*i) for i,a in enumerate(masks[:4])))
            tab.append(maximal(rows))
    return (int((0,2) in E),outerneed,tuple(tab))

def layer(tile,cap=None):
    edge,outerneed,tab=tile
    result=[]
    for i,p in enumerate(tr):
        rows=[]
        for y in range(4):
            if cap is None:
                rows.extend(x&4095 for x in tab[4*i+y] if (x>>12).bit_count()>=outerneed)
                continue
            # y is internal now. Degree two on both sides would require
            # a duplicate pq chord, excluded before this transition.
            for x in tab[4*i+y]:
                for z in named(cap,(p[0],y,p[2])):
                    if ((x>>12)|((z>>4)&15)).bit_count()<3: continue
                    a=sat[(x|z)&15]; b=(x>>4)&15; c=sat[((x|z)>>8)&15]
                    rows.append(a|(b<<4)|(c<<8))
        result.append(maximal(rows))
    return tuple(result)

def prune(D):
    result={}
    for (h,A),w in sorted(D.items(),key=lambda z:(len(z[1]),z[1])):
        if not any(g==h and B!=A and harder(B,A) for g,B in D):
            result[h,A]=w
    return result

tiles={}
catalog=[]
for t in range(3):
    for F in disks((0,1,2,3),tuple(range(4,4+t))):
        if t==2 and F>tuple(sorted(tuple(sorted(9-v if v>=4 else v for v in f)) for f in F)):
            continue
        for m in range(1<<len(F)):
            i=len(catalog); catalog.append((4+t,F,m))
            tile=maketile(4+t,F,m)
            tiles.setdefault(tile,i)
print("marked quadrilaterals, distinct transfers:",len(catalog),len(tiles),flush=True)

# Remove dominated layer transfers for internal use only; all terminal
# profiles are generated before pruning, using their actual outer degree.
seeds={}
for tile,i in tiles.items():
    state=(tile[0],layer(tile))
    seeds.setdefault(state,(i,))
D=prune(seeds)
print("distinct and minimal one-layer end caps:",len(seeds),len(D),flush=True)
distinct={(tile[0],tile[2]):(tile,i) for tile,i in tiles.items()}
keep=[value for (h,T),value in distinct.items()
      if not any(g==h and S!=T and harder(S,T) for g,S in distinct)]
print("minimal internal layer transfers:",len(keep),flush=True)

for step in range(20):
    C=D.copy()
    for (h,T),word in D.items():
        for tile,i in keep:
            if h and tile[0]: continue
            state=(h|tile[0],layer(tile,T))
            w=(i,)+word
            if state not in C or (len(w),w)<(len(C[state]),C[state]): C[state]=w
    M=prune(C)
    print("depth step, generated+old, minimal:",step+2,len(C),len(M),flush=True)
    if M.keys()==D.keys():
        D=M
        break
    D=M
else:
    raise RuntimeError("closure not reached")

# Check the claimed invariant against ALL unreduced one-layer extensions.
tested=0
for (h,T),word in D.items():
    for tile in tiles:
        if h and tile[0]: continue
        out=layer(tile,T);ch=h|tile[0]
        assert any(g==ch and harder(A,out) for g,A in D)
        tested+=1
assert all(any(h==g and harder(A,B) for g,A in D) for h,B in seeds)
print("all distinct-transfer closure checks:",tested,flush=True)
for (h,T),word in sorted(D.items(),key=lambda z:(z[0][0],z[1])):
    print("pq-edge",h,"word outermost-at-root-first",word,
          "layers (n,faces,mark mask)",[catalog[i] for i in word],
          "rows for canonical triples",tr,T,flush=True)
```
