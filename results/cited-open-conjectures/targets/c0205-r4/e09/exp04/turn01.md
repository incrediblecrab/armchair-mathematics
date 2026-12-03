```python
import tempfile
from pathlib import Path
work = Path(tempfile.mkdtemp(prefix="digraph314-"))
print("WORK", work, flush=True)
src = r'''
from itertools import combinations, product
from collections import Counter
import networkx as nx

def tree_key(G, P):
    def rooted(u, parent):
        return ("p" if u in P else "q") + "(" + "".join(sorted(
            rooted(v,u) for v in G[u] if v != parent)) + ")"
    return min(rooted(u,None) for u in G)

types = {}
for m in range(1,9):
    for T in ([nx.empty_graph(1)] if m == 1 else nx.nonisomorphic_trees(m)):
        if m > 1 and m + sum(d == 1 for _,d in T.degree()) > 10:
            continue
        col = nx.bipartite.color(T)
        for side in (0,1):
            P = sorted(u for u in T if col[u] == side)
            Q = sorted(set(T)-set(P))
            if max(len(P),len(Q)) > 4:
                continue
            key = tree_key(T,set(P))
            H = tuple(sorted((Q.index(t),P.index(v)) for t in Q for v in T[t]))
            types[key] = (len(P),len(Q),H)
keys = sorted(types)

def forests(p,q,h):
    def rec(i,a,b,c,parts):
        if c == 0:
            if a == b == 0:
                yield tuple(parts)
            return
        if not c <= a+b <= 8*c or max(a,b)>4*c:
            return
        for j in range(i,len(keys)):
            key=keys[j]
            x,y,_=types[key]
            if x<=a and y<=b:
                yield from rec(j,a-x,b-y,c-1,parts+[key])
    yield from rec(0,p,q,p+q-h,[])

def heavy(parts):
    p=sum(types[key][0] for key in parts)
    i,j,H=0,p,[]
    for key in parts:
        a,b,edges=types[key]
        H.extend((j+t,i+v) for t,v in edges)
        i+=a
        j+=b
    return tuple(sorted(H))

def packing(p,q,l,H):
    # lo,hi refer to |X|. At a head the X's pack; at a tail the Y's pack.
    n=p+q
    inc=[[] for _ in range(n)]
    nbr=[set() for _ in range(n)]
    for e,(t,v) in enumerate(H):
        inc[t].append(e); inc[v].append(e)
        nbr[t].add(v); nbr[v].add(t)
    def leafmin(u,v,side):
        if len(nbr[u])!=1:
            return 2
        if l-2>=3:  # an individual light degree may reach three
            return 3
        others = [w for w in side if w!=u and v not in nbr[w] and len(nbr[w])<=1]
        ok = any(nbr[a]==nbr[b] for a,b in combinations(others,2))
        return 3 if ok else 4
    lo=[leafmin(t,v,range(p,n)) for t,v in H]
    hi=[12-leafmin(v,t,range(p)) for t,v in H]
    while True:
        if any(a>b for a,b in zip(lo,hi)):
            return None
        old=(tuple(lo),tuple(hi))
        caps=[]
        for u,I in enumerate(inc):
            d=len(I)
            side = [lo[e] if u<p else 12-hi[e] for e in I]
            high_min=max(4,d)
            budget = 13+d-high_min
            slack=budget-sum(side)
            if slack<0:
                return None
            caps.append(min((p if u<p else q)-1+d,high_min+slack))
            for e,s in zip(I,side):
                if u<p:
                    hi[e]=min(hi[e],s+slack)
                else:
                    lo[e]=max(lo[e],12-s-slack)
        if sum(caps[:p])<3*p-l+len(H) or sum(caps[p:])<3*q-l+len(H):
            return None
        if old==(tuple(lo),tuple(hi)):
            return lo,hi

def pm(H):
    mates={}
    def aug(t,seen):
        for u,v in H:
            if u!=t or v in seen: continue
            seen.add(v)
            if v not in mates or aug(mates[v],seen):
                mates[v]=t
                return True
        return False
    return all(aug(t,set()) for t in range(7,14))

profiles=[(p,14-p,l,h) for p in (7,6) for l in range(3,13-(14-p))
          for h in range(14-p+l,13)]

def todo(profile):
    p,q,l,h=profile
    for parts in forests(p,q,h):
        H=heavy(parts)
        bds=packing(p,q,l,H)
        if bds is not None:
            yield parts,H,bds
'''
(work/"core.py").write_text(src)
exec(src)

# Enumerate the reserved-perfect-matching construction independently, on seven
# labeled contracted pairs. Tree keys forget labels but retain both colors.
cores=Counter()
for trip in combinations(combinations(range(7),2),3):
    if len(set(sum((tuple(e) for e in trip),())))==3:
        continue  # the only possible cycle is a triangle
    for flips in product(range(2),repeat=3):
        F=nx.Graph()
        F.add_edges_from((7+i,i) for i in range(7))
        for (u,v),f in zip(trip,flips):
            t,w=(v,u) if f else (u,v)
            F.add_edge(7+t,w)
        key=tuple(sorted(tree_key(F.subgraph(C),set(range(7)))
                         for C in nx.connected_components(F)))
        cores[key]+=1
print("PM: (unlabeled cores, labeled contracted constructions)",len(cores),sum(cores.values()))
counts=Counter()
for parts,weight in cores.items():
    stage="component bound"
    if all(key in types for key in parts):
        H=heavy(parts)
        assert pm(H)
        stage="survives" if packing(7,7,3,H) is not None else "packing"
    counts[stage,0]+=1
    counts[stage,1]+=weight
print("PM disjoint outcomes",dict(counts))
for profile in profiles:
    p,q,l,h=profile
    F=list(forests(p,q,h))
    T=list(todo(profile))
    if profile==(7,7,3,10):
        assert {k for k in F if pm(heavy(k))}=={k for k in cores if all(x in types for x in k)}
    print("profile",profile,"after component bound",len(F),"after leaf/packing",len(T),flush=True)
```
