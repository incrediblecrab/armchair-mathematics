```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

# Tube: a unit-edge cube between two caps. Each cap has four lensed
# outer-ring edges, and either four matching or eight antiprism lens links.
def cap(anti):
    ring = [(4+i, 4+(i+1)%4) for i in range(4)]
    links = [(a, 4+i) for i in range(4)
             for a in ((i, (i+1)%4) if anti else (i,))]
    return ring + links

square = [(i,(i+1)%4) for i in range(4)]
def canonical(k):
    X, Y, s = (1<<k)-1, ((1<<k)-1)<<k, 1<<(2*k)
    return [(X,Y,X,Y), (X,Y,(X^1)|s,Y), (X,Y,X,(Y^(1<<k))|s)]

def cube_relation(k):
    A = canonical(k)
    R = [0]*3
    for perm in permutations(range(2*k+1)):
        def rename(s):
            return sum(1<<j for i,j in enumerate(perm) if s>>i&1)
        for t,B in enumerate(A):
            b = tuple(map(rename,B))
            for u,a in enumerate(A):
                if all(not (x&y) for x,y in zip(a,b)):
                    R[u] |= 1<<t
    return R

def projection_table(k, edges):
    # A concrete palette color is an unrestricted subset of the outer ring.
    # Enumerating k-subsets at all four outer vertices enumerates exactly
    # the integral pattern-mass vectors, with no nonexistent unit edges.
    sets = [sum(1<<i for i in s) for s in combinations(range(2*k+1),k)]
    ix = {v:i for i,v in enumerate(sets)}
    ov = np.array([[(v&w).bit_count() for w in sets] for v in sets], np.uint8)
    m, base, n = len(sets), k+1, len(edges)
    grid = np.indices((m,)*3,dtype=np.int16).reshape(3,-1)
    out = np.zeros(base**n,np.uint8)
    for t,A in enumerate(canonical(k)):
        ok = np.zeros(base**n,bool)
        for b0 in range(m):
            V = [ix[v] for v in A]+[b0,*grid]
            code = np.zeros(grid.shape[1],np.int32)
            for u,v in edges:
                code *= base
                code += ov[V[u],V[v]]
            ok[code] = True
        ok = ok.reshape((base,)*n)
        # Coordinatewise dilation: a coloring with overlap z works for
        # p=z and p=z+1, clipped to 0..k. Copy avoids cascading shifts.
        for j in range(n):
            hi,lo = [slice(None)]*n,[slice(None)]*n
            hi[j],lo[j] = slice(1,None),slice(None,-1)
            ok[tuple(hi)] |= ok[tuple(lo)].copy()
        out |= ok.ravel().astype(np.uint8)<<t
    return out

def odd_girth(k,n,unit,lens,P):
    # Exact capped distances. Each lens already supplies an odd cycle of
    # length h, so capping at h does not alter the minimum odd girth.
    h = 2*k+3
    D = np.full((len(P),2*n,2*n),h,np.uint8)
    idx = np.arange(2*n)
    D[:,idx,idx] = 0
    def edge(u,v,L,parity):
        for s in range(2):
            a,b = 2*u+s,2*v+(s^parity)
            D[:,a,b] = D[:,b,a] = np.minimum(D[:,a,b],L)
    for u,v in unit:
        edge(u,v,1,1)
    for j,(u,v) in enumerate(lens):
        edge(u,v,2*P[:,j]+1,1)
        edge(u,v,2*(k+1-P[:,j]),0)
    for j in range(2*n):
        np.minimum(D,D[:,:,j,None]+D[:,None,j,:],out=D)
    return D[:,2*np.arange(n),2*np.arange(n)+1].min(axis=1)

for k,anti in [(2,False),(3,False),(2,True)]:
    edges = cap(anti)
    R = cube_relation(k)
    tab = projection_table(k,edges)
    base,h = k+1,2*k+3
    powers = base**np.arange(len(edges)-1,-1,-1,dtype=np.int64)
    G,H,rep = Counter(),Counter(),{}
    for start in range(0,len(tab),2048):
        ids = np.arange(start,min(start+2048,len(tab)))
        P = ((ids[:,None]//powers)%base).astype(np.uint8)
        gs = odd_girth(k,8,square,edges,P)
        G.update({int(g):int(c) for g,c in zip(*np.unique(gs,return_counts=True))})
        masks = tab[ids]
        for t in np.unique(masks[gs==h]):
            which = np.flatnonzero((gs==h)&(masks==t))
            H[int(t)] += len(which)
            rep.setdefault(int(t),tuple(map(int,P[which[0]])))
    def ways(a,b):
        return sum((R[i]&b).bit_count() for i in range(3) if a>>i&1)
    pairs = [(ways(a,b),a,b) for a in H for b in H]
    misses = sum(H[a]*H[b] for w,a,b in pairs if w==0)
    w,a,b = min(pairs)
    # Verify both arms even in the full representative two-cap tube.
    # Rings in order: outer L, cube L, cube R, outer R.
    maps = [[4+i for i in range(4)]+list(range(4)),list(range(8,16))]
    full_edges = [(m[u],m[v]) for m in maps for u,v in edges]
    full_unit = [(q+u,q+v) for q in (4,8) for u,v in square]+[(4+i,8+i) for i in range(4)]
    ps = np.array([rep[a]+rep[b]],np.uint8)
    gf = int(odd_girth(k,16,full_unit,full_edges,ps)[0])
    print("k",k,"links",len(edges)-4,"cap odd girths",dict(sorted(G.items())),
          "admissible cap trace masks",dict(sorted(H.items())),"cube rows",R,
          "locally admissible ordered cap pairs",sum(H.values())**2,
          "pairs without integral glue",misses,
          "least-compatible masks", (a,b), "number of trace matches",w,
          "representative arms",rep[a],rep[b],"full odd girth",gf,flush=True)
```
