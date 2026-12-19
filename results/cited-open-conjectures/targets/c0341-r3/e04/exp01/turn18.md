```python
from itertools import product
from collections import Counter
import networkx as nx
import numpy as np

# Allow arbitrarily many independent critical-core replacements in a ring.
# A link is a private path or a Wheatstone diamond: terminals 0,1 and
# edges 02,21,03,31,23, each independently replaced by a positive path.
# Enumerate all path parities and lengths, then solve the unbounded ring
# problem by an exact longest-walk fixed point, not by guessing a period.

def run(k):
    g,M = 2*k+3,2*k+1
    # Signature: shortest even/odd terminal distances capped at g, then
    # t[1],t[2],t[3]. Here f(S)=alpha after deleting disallowed terminals,
    # and t[S]=f(S)-f(empty). Score=k*(number of internal vertices)-M*f(0).
    # At equal signatures only the greatest score can matter.
    links = {}
    def offer(sig,score,descriptor):
        if sig not in links or score>links[sig][0]:
            links[sig] = (score,descriptor)
    for L in range(1,g+2):
        sig = (g if L%2 else min(L,g), min(L,g) if L%2 else g,L%2,L%2,1)
        offer(sig,k*(L-1)-M*(L//2),(L,))

    E = [(0,2),(2,1),(0,3),(3,1),(2,3)]
    deg = [2,2,3,3]
    accepted = 0
    for p in product(range(2),repeat=5):
        # Matching optional terminals when gluing: if a shared selected
        # vertex is absent from one local optimum, drop it from the other
        # parts. Subtracting (#parts-1) copies pays for all such drops.
        best = [-100]*4
        for s in range(16):
            val = -sum(deg[v]-1 for v in range(4) if (s>>v)&1)
            for i,(u,v) in enumerate(E):
                a,b = (s>>u)&1,(s>>v)&1
                val += (a*b if a==b else p[i])
            for allowed in range(4):
                if not (s & 3 & ~allowed):
                    best[allowed] = max(best[allowed],val)
        t = tuple(v-best[0] for v in best[1:])
        L = np.array(list(product(*(range(1 if b else 2,g+2,2) for b in p))),np.int16)
        a,b,c,d,e = L.T
        ok = np.ones(len(L),bool)
        for z in (a+c+e,b+d+e,a+b+c+d):
            ok &= (z%2==0)|(z>=g)
        if not ok.any():
            continue
        accepted += int(ok.sum())
        paths = np.stack((a+b,c+d,a+e+d,c+e+b))
        ev = np.minimum(g,np.where(paths%2==0,paths,g).min(axis=0))
        od = np.minimum(g,np.where(paths%2==1,paths,g).min(axis=0))
        score = k*(2+(L-1).sum(axis=1))-M*(best[0]+(L//2).sum(axis=1))
        key = ev*(g+1)+od
        for z in np.unique(key[ok]):
            ix = np.flatnonzero(ok & (key==z))
            i = ix[score[ix].argmax()]
            offer((int(ev[i]),int(od[i]),*t),int(score[i]),tuple(map(int,L[i])))
    # Any path exceeding g+1 can be shortened by two at fixed signature
    # and all girth constraints remain valid; its score improves by one.
    def series(s,q):
        e,o,u,v,w = s
        E,O,U,V,W = q
        f = (0,u,v,w)
        h = (0,U,V,W)
        vals = [max(f[x]+h[y], f[x+2]+h[y+1]-1)
                for x,y in ((0,0),(1,0),(0,2),(1,2))]
        return ((min(g,e+E,o+O),min(g,e+O,o+E),
                 *(a-vals[0] for a in vals[1:])), k-M*vals[0])

    # Precompute the finite transition graph before closing the max-score
    # recurrence. A repeated signature does not imply a repeated score.
    states = list(links)
    ids = {s:i for i,s in enumerate(states)}
    transitions = []
    for i,s in enumerate(states):
        row = {}
        for q,(v,tile) in links.items():
            dest,w = series(s,q)
            if dest not in ids:
                ids[dest] = len(states)
                states.append(dest)
            j = ids[dest]
            if j not in row or v+w>row[j][0]:
                row[j] = v+w,tile
        transitions.append(row)
    best = [None]*len(states)
    traces = [None]*len(states)
    for s,(v,tile) in links.items():
        best[ids[s]],traces[ids[s]] = v,(tile,)
    rounds = 0
    while True:
        rounds += 1
        nxt,paths = best.copy(),traces.copy()
        for i,row in enumerate(transitions):
            if best[i] is None:
                continue
            for j,(w,tile) in row.items():
                z = best[i]+w
                if nxt[j] is None or z>nxt[j]:
                    nxt[j],paths[j] = z,traces[i]+(tile,)
        if nxt==best:
            break
        best,traces = nxt,paths
        if rounds>len(states):
            raise AssertionError(("positive cycle: investigate",k))
    # Verify a Bellman upper certificate on EVERY transition.
    assert all(best[j]>=best[i]+v for i,row in enumerate(transitions)
               for j,(v,_) in row.items())
    winners = [(best[i]+k-M*max(0,s[4]-1),i) for i,s in enumerate(states) if s[1]>=g]
    margin,i = max(winners,key=lambda p:(p[0],-len(traces[p[1]])))
    trace = traces[i]

    # Rebuild the maximizing ring and check alpha from scratch using
    # independent terminal-mask enumeration inside a graph recursion.
    H = nx.Graph()
    H.add_nodes_from(range(len(trace)))
    nextv = len(H)
    for i,tile in enumerate(trace):
        v = (i+1)%len(trace)
        if len(tile)==1:
            endpoints = [(i,v)]
        else:
            local = [i,v,nextv,nextv+1]
            nextv += 2
            endpoints = [(local[u],local[w]) for u,w in E]
        for (u,w),L in zip(endpoints,tile):
            path = [u]+list(range(nextv,nextv+L-1))+[w]
            nextv += L-1
            H.add_edges_from(zip(path,path[1:]))
    assert nx.check_planarity(H)[0] and not list(nx.selfloop_edges(H))
    D = nx.Graph()
    for u,v in H.edges():
        D.add_edges_from([((u,0),(v,1)),((u,1),(v,0))])
    odd = min((ds[(v,1)] for v in H if (v,1) in
               (ds:=nx.single_source_shortest_path_length(D,(v,0)))),default=None)
    def alpha(sub):
        if not sub:
            return 0
        parts = list(nx.connected_components(sub))
        if len(parts)>1:
            return sum(alpha(sub.subgraph(c)) for c in parts)
        v = max(sub,key=sub.degree)
        return max(alpha(sub.subgraph(set(sub)-{v})),
                   1+alpha(sub.subgraph(set(sub)-{v}-set(sub[v]))))
    W,A = len(H),alpha(H)
    assert (odd is None or odd>=g) and k*W-M*A==margin
    print("k",k,"eligible diamond length assignments",accepted,"link signatures",len(links),
          "chain signatures",len(states),"relaxations to certified fixed point",rounds,
          "exact maximum kW-(2k+1)A over arbitrary ring length",margin,
          "witness W,A,odd girth",W,A,odd,"ordered tiles",trace,flush=True)

for k in (2,3,4,5,7,9):
    run(k)
```
