```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from math import comb
import numpy as np
import networkx as nx

# Test the missing reverse K5 constraints in the 12+11 split at 210.
# All graph labels below are structural, not positions in the total order.
R = [0x55295ebbc1a0570, 0x55295ebbc1e0570, 0x55295ebbc1e0470,
     0x24c607cfae1c01f0, 0x5aa8aaafc156780]
P = list(combinations(range(12), 2))
F = np.arange(4096, dtype=np.int32)
inc = ((F[:, None] >> np.arange(12)) & 1).astype(np.int8)
size = inc.sum(axis=1)
def f(n):
    return comb(n-4, 2) if n >= 6 else 0

# Compute an unordered catalogue of possible 11-sides at 24..26 edges.
# Every graph here has maximum degree five: <=4 would give <=22 edges.
# Root at a degree-five vertex. Its five neighbours are independent.
# The remaining five induce a triangle-free five-vertex graph H. Each
# independent row into H has size <=4. Sorted rows forget no orbit.
V11 = range(11)
P11 = list(combinations(V11,2))
types = {e:[] for e in (24,25,26)}
seen = set()
for H in nx.graph_atlas_g():
    if len(H)!=5 or any(nx.triangles(H).values()): continue
    he = list(H.edges)
    aut = list(nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
    trans = [[sum(1<<p[v] for v in H if m>>v&1) for m in range(32)] for p in aut]
    opts = [m for m in range(32) if m.bit_count()<=4 and
            all(not (m>>a&1 and m>>b&1) for a,b in he)]
    for rows in combinations_with_replacement(opts,5):
        e = 5+len(he)+sum(m.bit_count() for m in rows)
        if e not in types: continue
        if any(H.degree(v)+sum(m>>v&1 for m in rows)>5 for v in H): continue
        if any(tuple(sorted(p[m] for m in rows))<rows for p in trans): continue
        adj = [0]*11
        def join(a,b):
            adj[a] |= 1<<b
            adj[b] |= 1<<a
        for a,b in he: join(6+a,6+b)
        for a,m in enumerate(rows,1):
            join(0,a)
            for v in H:
                if m>>v&1: join(a,6+v)
        alpha = [0]*2048
        for s in range(1,2048):
            bit=s&-s
            alpha[s]=max(alpha[s^bit],1+alpha[(s^bit)&~adj[bit.bit_length()-1]])
        if alpha[-1]>5: continue
        # Deduplicate across choices of root exactly, using all degree-five
        # re-rootings. Permute only the five non-neighbours at each rooting.
        from itertools import permutations
        def rooted_key(x):
            N=[v for v in V11 if adj[x]>>v&1]
            O=[v for v in V11 if v!=x and not adj[x]>>v&1]
            best=None
            for o in permutations(O):
                h=sum(1<<k for k,(u,v) in enumerate(combinations(o,2)) if adj[u]>>v&1)
                if best is not None and h>best[0]: continue
                z=tuple(sorted(sum(1<<k for k,v in enumerate(o) if adj[u]>>v&1) for u in N))
                if best is None or (h,z)<best: best=(h,z)
            return best
        key=rooted_key(0)
        if key in seen: continue
        for x in V11:
            if adj[x].bit_count()==5: seen.add(rooted_key(x))
        types[e].append((tuple(adj),tuple(alpha)))
print("11-side catalogue before imposing order:",
      {e:len(z) for e,z in types.items()},flush=True)

# Every actual V is in this catalogue, but not every catalogue member
# admits an AP6-free order. Exclude the latter via exact subset DP:
# append a vertex, rejecting precisely when a blue AP6 first appears.
# Instead, for this projection retain them all; no order-existence
# assumption or unproved ordering symmetry is used.

@lru_cache(None)
def vchoices(e,n,tau,cap):
    # A=N_V(z). Its red graph has cover number <=cap because any red
    # W-edge seen by z must miss a cover of V[A] with its two rows.
    # For each edge internal to A, its endpoints in turn must jointly
    # miss >=tau vertices of W. Save the exact edges for this test.
    ret=[]
    for j,(adj,alpha) in enumerate(types[e]):
        sets=[]
        for S in combinations(V11,n):
            m=sum(1<<x for x in S)
            if n-alpha[m]>cap: continue
            edges=tuple((x,y) for x,y in combinations(S,2) if adj[x]>>y&1)
            sets.append((m,edges))
        ret.append(sets)
    return ret

@lru_cache(None)
def possible(e,nz,ny,zz,dv,tz,ty,tc,common,cz,cy,cb):
    if not (0<=nz<=11 and 0<=ny<=11): return False
    zopts=vchoices(e,nz,tz,cz)
    yopts=vchoices(e,ny,ty,cy)
    for j,(adj,alpha) in enumerate(types[e]):
        deg=tuple(m.bit_count() for m in adj)
        for Z,Ez in zopts[j]:
            for Y,Ey in yopts[j]:
                B=Z&Y
                if B.bit_count()>cb and zz: continue
                # m[v] is the number of missing W neighbours of v:
                # deg_V(v) + [vz red] + [vy red] - 5 + D(v).
                m=[deg[v]+(Z>>v&1)+(Y>>v&1)-5 for v in V11]
                lo=[max(0,-k) for k in m]
                if zz:
                    for v in V11:
                        if B>>v&1: lo[v]=max(lo[v],tc-m[v])
                if sum(lo)>dv: continue
                req=[(a,b,tz-m[a]-m[b]) for a,b in Ez]
                req.extend((a,b,ty-m[a]-m[b]) for a,b in Ey)
                if zz:
                    req.extend((a,b,common-m[a]-m[b]) for a,b in Ez
                               if B>>a&1 and B>>b&1)
                # Each of the original two regular pivots in V has
                # zero W misses. No apex is red to both pivots.
                piv=[(a,b) for a,b in P11 if adj[a]>>b&1 and
                     m[a]==m[b]==0 and lo[a]==lo[b]==0 and
                     not(Z>>a&1 and Z>>b&1) and not(Y>>a&1 and Y>>b&1)]
                if not piv: continue
                def fit(D):
                    if sum(D)>dv: return False
                    if not any(D[a]==D[b]==0 for a,b in piv): return False
                    h,a,b=max(((k-D[u]-D[v],u,v) for u,v,k in req),default=(0,0,0))
                    if h<=0: return True
                    for l in range(h+1):
                        T=D.copy(); T[a]+=l; T[b]+=h-l
                        if fit(T): return True
                    return False
                if fit(lo): return True
    return False

# Rebuild the earlier W projections and collect small reusable query
# signatures. Do not treat an interrupted signature search as UNSAT.
allqueries=Counter()
for ii,M in enumerate(R):
    G=nx.Graph(); G.add_nodes_from(range(12))
    G.add_edges_from(q for j,q in enumerate(P) if M>>j&1)
    E=list(G.edges()); w=len(E)
    x=np.array([a for a,b in E]); y=np.array([b for a,b in E])
    deg=np.array([G.degree(i) for i in G])
    aut=[tuple(g[i] for i in G) for g in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    alpha=[0]*4096
    adj=[sum(1<<b for b in G[a]) for a in G]
    for s in range(1,4096):
        bit=s&-s; alpha[s]=max(alpha[s^bit],1+alpha[(s^bit)&~adj[bit.bit_length()-1]])
    cov=[m.bit_count()-alpha[m] for m in range(4096)]
    es=(inc[:,x]*inc[:,y]).sum(axis=1)
    ok=np.ones(4096,dtype=bool)
    for s in range(4096):
        lim=es[s]+size[s]-f(int(size[s])+1)
        if lim<size[s]:ok &= size[F&s]<=lim
    Ds=set()
    for h in range(30-w,6):
        for q in combinations_with_replacement(range(12),h):
            D=tuple(q.count(v) for v in G)
            L=deg-4+D
            if min(L)>=0 and min(L[x]+L[y])==2:
                Ds.add(min(tuple(D[v] for v in p) for p in aut))
    Q=Counter()
    for D in Ds:
        L=deg-4+D; dw=sum(D); et=w+6+dw
        a,b=min((a,b) for a,b in E if L[a]+L[b]==2)
        if L[a]>L[b]: a,b=b,a
        opts=F[ok & np.all(inc<=L,axis=1)]
        U=opts[(inc[opts,a]==(L[a]==1))&(inc[opts,b]==(L[a]==0))]
        B=opts[(inc[opts,a]==0)&(inc[opts,b]==1)]
        for u0 in U:
            u=int(u0); C=B[np.all(inc[B]+inc[u]<=L,axis=1)]
            if L[a]==0:C=C[C>=u]
            if not len(C):continue
            rem=L-inc[u]-inc[C]; sr=rem[:,x]+rem[:,y]
            hu=inc[u,x]+inc[u,y]; hb=inc[C[:,None],x]+inc[C[:,None],y]
            take=np.all(sr+(hu>0).astype(int)+(hb>0).astype(int)>=2,axis=1)
            if not take.any():continue
            C=C[take]; rem=rem[take]; sr=sr[take]; hb=hb[take]
            cz=np.min(np.where(hu==0,sr,99),axis=1)
            cy=np.min(np.where(hb==0,sr,99),axis=1)
            cb=np.min(np.where((hu==0)&(hb==0),sr,99),axis=1)
            for zz in (0,1):
                for dz in range(6-dw):
                    for dy in range(6-dw-dz):
                        dv=5-dw-dz-dy
                        nz=5+u.bit_count()-dz-zz
                        ny=5+size[C]-dy-zz
                        ev=et-nz-ny-zz
                        keep=(w+24-u.bit_count()-size[C]+zz>=45)&(ev>=21)&(ev<=26)
                        keep&=(ev+nz>=28)&(ev+ny>=28)&(nz<=5+cz)&(ny<=5+cy)
                        if zz:keep &= nz+ny-11<=cb
                        keep &= rem.max(axis=1)<=ev-17
                        for a0,b0 in P:keep &= rem[:,a0]+rem[:,b0]<=ev-14+int(G.has_edge(a0,b0))
                        for k in np.flatnonzero(keep):
                            v=int(C[k]); common=4095^(u|v)
                            sig=(int(ev[k]),int(nz),int(ny[k]),zz,dv,
                                 cov[4095^u],cov[4095^v],cov[common],common.bit_count(),
                                 int(cz[k]),int(cy[k]),int(cb[k]))
                            Q[sig]+=1
    assert all(k[0] in types for k in Q)
    print("W",ii,"projected leaves",sum(Q.values()),"signatures",len(Q),flush=True)
    allqueries.update(Q)

from time import monotonic
start=monotonic()
tested=Counter(); openq=Counter(); unresolved=[]
for sig,n in sorted(allqueries.items(),key=lambda item:-item[1]):
    if monotonic()-start>145:
        unresolved.append((sig,n))
        continue
    res=possible(*sig)
    tested[res]+=n
    if res:openq[sig]=n
print("12+11 tested projection leaves by feasible result",dict(tested),
      "untested leaves",sum(n for _,n in unresolved),
      "feasible signatures",len(openq),"first feasible",list(openq.items())[:8],flush=True)
```
