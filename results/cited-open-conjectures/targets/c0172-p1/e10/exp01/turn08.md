```python
from collections import Counter
from functools import cache, reduce
from itertools import combinations
from operator import and_
import networkx as nx
import numpy as np

def edge(a,b):
    return tuple(sorted((a,b)))

def embeddings(G):
    E = {edge(*e) for e in G.edges()}
    a,b = min(E)
    E.remove((a,b))
    seen,ops = {a,b},[]
    while E:
        inside = [e for e in E if set(e)<=seen]
        if inside:
            u,v = min(inside)
            new = False
        else:
            e = min(e for e in E if set(e)&seen)
            u,v = e if e[0] in seen else e[::-1]
            seen.add(v)
            new = True
        E.remove(edge(u,v))
        ops.append((u,v,new))
    def rec(F,k):
        if k==len(ops):
            yield F
            return
        u,v,new = ops[k]
        for j,f in enumerate(F):
            if u not in f or (not new and v not in f):
                continue
            other = F[:j]+F[j+1:]
            for i,x in enumerate(f):
                if x!=u:
                    continue
                if new:
                    yield from rec(other+(f[:i+1]+(v,u)+f[i+1:],),k+1)
                else:
                    for h,y in enumerate(f):
                        if y==v:
                            l,r = sorted((i,h))
                            yield from rec(other+(f[l:r+1],f[r:]+f[:l+1]),k+1)
    yield from rec(((a,b),),0)

def rimkey(f):
    return min(g[i:]+g[:i] for g in (f,f[::-1]) for i in range(len(f)))

def native_fills(G):
    orig = frozenset(edge(*e) for e in G.edges())
    @cache
    def triang(f):
        if len(f)==2:
            return [(frozenset(),())]
        out = []
        for i in range(1,len(f)-1):
            t = (f[0],f[i],f[-1])
            e = set()
            if i>1:
                e.add(edge(f[0],f[i]))
            if i<len(f)-2:
                e.add(edge(f[i],f[-1]))
            if e&orig:
                continue
            for l,L in triang(f[:i+1]):
                for r,R in triang(f[i:]):
                    out.append((l|r|e,L+R+(t,)))
        return out
    seen = set()
    for F in embeddings(G):
        assert all(len(set(f))==len(f) for f in F)
        for h,outer in enumerate(F):
            if len(outer)==3:
                continue
            old = tuple(f for i,f in enumerate(F) if i!=h and len(f)==3)
            parts = [(frozenset(),())]
            for i,f in enumerate(F):
                if i==h or len(f)==3:
                    continue
                parts = [(e|g,A+B) for e,A in parts for g,B in triang(f) if not e&g]
            for E,cap in parts:
                key = (rimkey(outer),tuple(sorted(tuple(sorted(t)) for t in old)),
                       tuple(sorted(tuple(sorted(t)) for t in cap)))
                if key in seen:
                    continue
                seen.add(key)
                faces = (outer,)+old+cap
                darts = Counter((f[i-1],x) for f in faces for i,x in enumerate(f))
                assert all(x!=y and c==darts[y,x]==1 for (x,y),c in darts.items())
                assert len(G)-len(darts)//2+len(faces)==2
                for v in G:
                    turn = {f[i-1]:f[(i+1)%len(f)] for f in faces for i,x in enumerate(f) if x==v}
                    a = next(iter(turn))
                    orbit = set()
                    while a not in orbit:
                        orbit.add(a)
                        a = turn[a]
                    assert orbit==set(turn)
                yield E,faces,cap

def independent_count(G):
    n = len(G)
    pop = np.array([i.bit_count() for i in range(16)],np.uint8)
    total = 0
    for start in range(0,4**n,65536):
        end = min(start+65536,4**n)
        c = ((np.arange(start,end,dtype=np.uint32)[:,None] >>
              (2*np.arange(n,dtype=np.uint32)))&3).astype(np.uint8)
        b = np.uint8(1)<<c
        ok = np.ones(len(c),bool)
        for v in G:
            ok &= pop[np.bitwise_or.reduce(b[:,list(G[v])],axis=1)]>=min(3,G.degree(v))
        total += int(ok.sum())
    return total

def run(name,G,T):
    assert nx.is_biconnected(G)
    n = len(G)
    rows = np.zeros((1,1),np.uint8)
    for i in range(1,n):
        top = rows.max(axis=1)
        rows = np.concatenate([np.column_stack((r,np.full(len(r),c,np.uint8)))
                               for c in range(4) if len(r:=rows[top+1>=c])])
    def packed(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    used = [packed(rows.max(axis=1)==i) for i in range(4)]
    def count(z):
        return sum((z&m).bit_count()*w for m,w in zip(used,(4,12,24,24)))
    ALL = (1<<len(rows))-1
    assert count(ALL)==4**n
    bits = np.uint8(1)<<rows
    pop = np.array([i.bit_count() for i in range(16)],np.uint8)
    @cache
    def seen3(nb):
        return packed(pop[np.bitwise_or.reduce(bits[:,nb],axis=1)]>=min(3,len(nb)))
    def star(H,v):
        return seen3(tuple(sorted(H[v])))
    L = tuple(v for v in G if G.degree(v) in (2,3))
    assert set(T+L)==set(G)
    base = reduce(and_,(star(G,v) for v in L),ALL)
    hist = []
    for m in range(1<<len(T)):
        z = base
        for i,v in enumerate(T):
            z &= star(G,v) if (m>>i)&1 else ~star(G,v)
        hist.append(count(z))
    assert hist[-1]==0 and all(hist[-1-(1<<i)] for i in range(len(T)))
    drop = {v:count(reduce(and_,(star(G,w) for w in G if w!=v),ALL)) for v in L}
    assert min(drop.values())>0
    print(name,"core_edges",sorted(edge(*e) for e in G.edges()),"target_order",T,
          "low",L,"labeled_pass_mask_histogram",hist,"drop_one_low",drop,flush=True)
    stats,unlock,minima = Counter(),Counter(),{}
    smallest = None
    for E,faces,cap in native_fills(G):
        H = G.copy()
        H.add_edges_from(E)
        stars = [star(H,v) for v in range(n)]
        z = reduce(and_,stars,ALL)
        cnt = count(z)
        assert cnt>0
        stats["native_fillings"]+=1
        stats["with_guard_masks"]+=1<<len(cap)
        touched = frozenset(v for e in E for v in e)
        unlock[len(set(T)&touched),len(set(L)&touched)]+=1
        minima[touched] = min(minima.get(touched,cnt),cnt)
        rain = [seen3(tuple(sorted(t))) for t in cap]
        if reduce(and_,rain,z):
            stats["one_map_covers_every_cap_guard_mask"]+=1
        else:
            # With all selected face triples rainbow, giving each guard its
            # missing color satisfies it and its three incident vertices.
            # Uncovered old vertices see exactly their old neighbors.
            for mask in range(1<<len(cap)):
                a = ALL
                touched_guard = set()
                for j,t in enumerate(cap):
                    if (mask>>j)&1:
                        a &= rain[j]
                        touched_guard.update(t)
                for v in range(n):
                    if v not in touched_guard:
                        a &= stars[v]
                if not a:
                    print("candidate_with_empty_cap_guard_mask",name,faces,cap,mask,flush=True)
                    raise AssertionError("independent final-graph certificate needed")
                stats["guard_masks_checked_separately"]+=1
        rank = (cnt,tuple(sorted(E)),faces)
        if smallest is None or rank<smallest:
            smallest=rank
    cnt,E,faces = smallest
    H = G.copy()
    H.add_edges_from(E)
    assert independent_count(H)==cnt
    min_unlock = sorted((tuple(sorted(q)) for q in minima if not any(r<q for r in minima)),
                        key=lambda w:(len(w),w))
    print(name,"native_fills_up_to_facial_reversal_on_fixed_labels",dict(stats),
          "changed_(targets,low)_histogram",dict(sorted(unlock.items())),
          "minimal_unlock_sets",len(min_unlock),
          "smallest_unlock",min_unlock[0],
          "smallest_unlock_keeping_all_targets",next((w for w in min_unlock if not set(w)&set(T)),None),
          "minimum_unrestricted_maps",cnt,"added_edges",E,"faces_outer_first",faces,flush=True)

run("triple7",nx.from_graph6_bytes(b"FxeHo"),(0,2,4))
G = nx.empty_graph(11)
G.add_edges_from([(0,7),(0,8),(1,2),(1,9),(1,10),(2,9),(2,10),
                  (3,4),(3,8),(3,10),(4,8),(4,10),(5,6),(5,7),
                  (5,9),(6,7),(6,9)])
run("pair11",G,(9,10))
```
