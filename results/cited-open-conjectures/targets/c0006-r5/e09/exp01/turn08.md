```python
import itertools as it
import time
from collections import Counter
import networkx as nx
import numpy as np

# Apply the five-disjoint-path cut to EVERY six-vertex remainder, including
# the dense ones. This also checks whether the 171-edge class-count cutoff
# in earlier runs could have hidden a different quotient.
start = time.monotonic()
pc = int.bit_count
pop = np.array([pc(i) for i in range(64)], dtype=np.int16)
summary = Counter()
pending = []
residual = Counter()
profiles = Counter()

def graph_code(g):
    return sum(int(g.has_edge(i,j)) << (i*(i-1)//2+j)
               for i in range(6) for j in range(i))

def solve(g):
    e = g.number_of_edges()
    code = graph_code(g)
    h = [sum(1 << j for j in g[i]) for i in range(6)]
    I = [s for s in range(64) if all(not (s >> i & 1 and s & h[i]) for i in range(6))]
    al = [max(pc(z) for z in I if not z & ~s) for s in range(64)]
    if al[63] >= 5:
        summary[e,"independent-five"] += 1
        return
    low = 27-e
    def possible(s,k):
        if k<0 or k*al[63]+(11-k)*al[63^s]<low:
            return False
        ii = [v for v in I if not v & ~s]
        mx = [v for v in ii if not any(z!=v and not v & ~z for z in ii)]
        return any(all(sum(bool(v & u) for v in cols)>=pc(u) for u in ii)
                   for cols in it.combinations_with_replacement(mx,k))
    aut = list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    def images(s):
        return {sum(1 << p[i] for i in range(6) if s >> i & 1) for p in aut}
    def tabs(s,k):
        yes = [v for v in I if v&s]
        no = [v for v in I if not v&s]
        out = []
        isets = [z for z in I if z]
        # Exactly j non-anchor vertices meet s; others may have empty masks.
        for j in range(k+1):
            if j*al[63]+(11-j)*al[63^s]<low:continue
            groups = {}
            for v in it.combinations_with_replacement(no,11-j):
                mass = sum(map(pc,v))
                if mass+j*al[63]>=low:
                    groups.setdefault(mass,[]).append(v)
            partial = [z for z in isets if not z & ~s]
            for u in it.combinations_with_replacement(yes,j):
                su=sum(map(pc,u))
                if not all(sum(bool(m&z) for m in u)>=pc(z) for z in partial):continue
                for sv,vs in groups.items():
                    if su+sv<low:continue
                    for v in vs:
                        t = (0,)+u+v
                        a = tuple(sum(bool(m&(1<<i)) for m in t) for i in range(6))
                        if any(not a[i] or a[i]+pc(h[i])>=12 for i in range(6)):continue
                        hit = tuple(sum(bool(m&z) for m in t) for z in range(64))
                        if all(hit[z]>=pc(z) for z in isets):
                            out.append((t,a,hit,su+sv))
        return out
    # If a cut costs <=4, the two side deficiencies add up to >=2.
    # Check all single-side deficiency >=2 possibilities first.
    ss = [s for s in range(1,64) if s==min(images(s)) and possible(s,pc(s)-2)]
    single = 0
    for s in ss:
        aa = tabs(s,pc(s)-2)
        if aa:
            pending.append((code,s,len(aa)))
            single += len(aa)
    pairs=[]
    for s in range(64):
        if pc(s)!=3 or not possible(s,2) or not possible(63^s,2):continue
        if s!=min(min(v,63^v) for v in images(s)):continue
        pairs.append(s)
    summary[e,"tested-U"]+=1
    ca=cb=cp=cd=ce=0
    for s in pairs:
        A=tabs(s,2);B=tabs(63^s,2)
        ca+=len(A);cb+=len(B);cp+=len(A)*len(B)
        if not A or not B:continue
        bm=np.array([b[0] for b in B],dtype=np.int16)
        ba=np.array([b[1] for b in B],dtype=np.int16)
        for t,a,hit,ta in A:
            cap=np.array([12-pc(h[i])-a[i] for i in range(6)],dtype=np.int16)
            ok=np.all(ba<=cap,axis=1)
            cd+=int(ok.sum())
            if not np.any(ok):continue
            cost=np.asarray(hit,dtype=np.int16)-pop
            ev=144+e+ta-cost[bm].sum(axis=1)
            inds=np.flatnonzero(ok & (ev>=171))
            ce+=len(inds)
            for j in inds:
                b=B[j][0]
                G=h.copy()+[0]*24
                def add(i,j):
                    G[i]|=1<<j;G[j]|=1<<i
                for i in range(12):
                    for z in range(6):
                        if t[i]>>z&1:add(i+6,z)
                        if b[i]>>z&1:add(i+18,z)
                    for k in range(12):
                        if not t[i]&b[k]:add(i+6,k+18)
                assert sum(map(pc,G))==2*ev[j]
                assert max(map(pc,G))<=12
                if any(not G[i]&(1<<l) and not G[i]&G[l]
                       for i in range(30) for l in range(i)):continue
                assert not any(G[i]&(1<<l) and G[i]&G[l]
                               for i in range(30) for l in range(i))
                # Test alpha exactly on the twin quotient instead of using
                # only the necessary local Hall inequalities.
                rows=list(dict.fromkeys(G))
                rep=[G.index(row) for row in rows]
                w=[G.count(row) for row in rows]
                H=nx.Graph()
                H.add_nodes_from(range(len(rows)))
                H.add_edges_from((i,l) for i,row in enumerate(rows)
                                 for l in range(i) if row>>rep[l]&1)
                if max(sum(w[i] for i in c) for c in nx.find_cliques(nx.complement(H)))>12:continue
                d=[12-pc(x) for x in G]
                dmin=100
                for i in range(30):
                    if d[i]:continue
                    for l in range(i):
                        if d[l] or not G[i]&(1<<l):continue
                        for z in range(30):
                            if (G[i]|G[l])>>z&1:continue
                            x=min(d[a] for a in range(30) if G[i]&G[z]&(1<<a))
                            y=min(d[a] for a in range(30) if G[l]&G[z]&(1<<a))
                            dmin=min(dmin,x+y+d[z])
                residual[int(ev[j]),len(w),dmin]+=1
                if dmin>=4:
                    bits="".join(str(int(H.has_edge(i,l))) for i in H for l in range(i))
                    print("NEEDS ORDER SEARCH:",code,s,int(ev[j]),w,bits,flush=True)
    profiles[e,"single-side tables"]+=single
    profiles[e,"paired cuts"]+=len(pairs)
    profiles[e,"table pairs"]+=cp
    profiles[e,"degree OK"]+=cd
    profiles[e,"edge OK"]+=ce
    print("U",code,"edges",e,"one-side",[(s,pc(s)-2) for s in ss],
          "actual one-side tables",single,"triple cuts",pairs,
          "pairs/degreeOK/edgeOK",cp,cd,ce,flush=True)

for g in sorted((g for g in nx.graph_atlas_g() if len(g)==6 and not any(nx.triangles(g).values())),
                key=lambda g:(-g.number_of_edges(),graph_code(g))):
    solve(g)
print("U coverage:",sorted(summary.items()))
print("Single-side deficient survivor jobs (U, subset, A tables):",pending)
print("Pair-cut totals:",{key:sum(n for (e,k),n in profiles.items() if k==key)
                         for key in sorted({k for e,k in profiles})})
print("Saturated alpha<=12 paired tables (edges, classes, min cycle deficit):",sorted(residual.items()))
print("Seconds:",round(time.monotonic()-start,2))
```
