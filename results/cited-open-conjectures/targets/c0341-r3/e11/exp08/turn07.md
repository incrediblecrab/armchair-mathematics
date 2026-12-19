```python
import time
from collections import Counter
from itertools import combinations
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()

# Independently check the path-extension rule by Boolean walk powers in KG(7,3).
masks = [sum(1 << x for x in t) for t in combinations(range(7), 3)]
r = np.array([[(x & y).bit_count() for y in masks] for x in masks])
step = (r == 0).astype(np.int16)
reach = [np.eye(35, dtype=bool)]
for length in range(1, 10):
    reach.append((reach[-1].astype(np.int16) @ step) > 0)
    expected = r <= length//2 if length % 2 else 3-r <= length//2
    assert np.array_equal(reach[-1], expected)

for uy, yv, uz, zv, yz in [(1,1,1,1,7), (1,3,3,1,5), (3,1,1,3,5)]:
    choices = ((reach[uz][:,None,None,:] & reach[zv][None,:,None,:]
                & reach[yz][None,None,:,:]).sum(axis=3))
    valid = reach[uy][:,None,:] & reach[yv][None,:,:]
    assert choices[valid].min() > 0
    print("checked reverse-extension counts", (uy,yv,uz,zv,yz),
          sorted(Counter(map(int, choices[valid])).items()), flush=True)

def edge(a,b):
    return (a,b) if a < b else (b,a)

def boundary(H):
    return [edge(x, H[(k+1)%7]) for k,x in enumerate(H)]

def expand(F,f,y):
    H=F[f]; j=H.index(y); u,v=H[j-1],H[(j+1)%7]
    n=1+max(map(max,F)); P=tuple(range(n+1,n+5))
    return F[:f]+[H[:j]+(n,)+H[j+1:]]+F[f+1:]+[(u,y)+P+(n,), (v,n)+P[::-1]+(y,)]

# Canonize the original oriented FACIAL maps, without suppressing any vertices.
# From a rooted oriented face, visit neighboring faces in boundary order;
# the output explicitly records every face with first-visit vertex numbers.
def key(F):
    deg=Counter(v for H in F for v in H)
    roots=[]; high=()
    for Z in (F,[H[::-1] for H in F]):
        source=[H+H for H in Z]
        opt=[]
        for f,H in enumerate(source):
            D=tuple(deg[x] for x in H)
            for i in range(7):
                t=D[i:i+7]
                if t>high: high=t; roots=[]; opt=[]
                if t==high: opt.append((f,i))
        if opt: roots.append((source,opt))
    ans=None
    for Z,opt in roots:
        entry={(H[j],H[j+1]):(f,j) for f,H in enumerate(Z) for j in range(7)}
        for f,i in opt:
            queue=[(f,i)]; seen={f}; ids={}; code=bytearray()
            for h,j in queue:
                H=Z[h]
                for k in range(j,j+7):
                    v=H[k]
                    if v not in ids: ids[v]=len(ids)
                    code.append(ids[v])
                    g,l=entry[H[k+1],v]
                    if g not in seen: seen.add(g); queue.append((g,l))
            assert len(queue)==len(F)
            b=bytes(code)
            if ans is None or b<ans: ans=b
    return ans

def geometry(F,previous):
    adj={v:set() for H in F for v in H}
    for H in F:
        for u,v in boundary(H): adj[u].add(v); adj[v].add(u)
    cycles=set()
    def visit(P):
        if len(P)==7:
            if P[0] in adj[P[-1]] and P[1]<P[-1]:
                cycles.add(tuple(sorted(boundary(P))))
        else:
            for v in adj[P[-1]]:
                if v>P[0] and v not in P: visit(P+[v])
    for u in adj: visit([u])
    assert all(tuple(sorted(boundary(H))) in cycles for H in F)

    red=[]
    for y in adj:
        if len(adj[y])!=3: continue
        for w in adj[y]:
            P=[y,w]
            while len(adj[P[-1]])==2:
                P.append(next(x for x in adj[P[-1]] if x!=P[-2]))
            z=P[-1]
            if len(P)!=6 or y>=z or len(adj[z])!=3: continue
            common=adj[y]&adj[z]
            if len(common)!=2: continue
            u,v=sorted(common)
            inner=tuple(f for f,H in enumerate(F) if P[2] in H)
            assert len(inner)==2 and all(set(P)<=set(F[f]) for f in inner)
            a,=[f for f,H in enumerate(F) if f not in inner and y in H]
            b,=[f for f,H in enumerate(F) if f not in inner and z in H]
            if a==b: continue
            lower=[tuple(y if x==z else x for x in H)
                   for f,H in enumerate(F) if f not in inner]
            if key(lower) not in previous: continue
            # Replacing either lane in its outside heptagon by the other
            # yields a seven-cycle. Thus two same-lane marks and no other
            # mark on that outside face would leave an old seven-cycle unhit.
            for f,old,new in ((a,y,z),(b,z,y)):
                swapped=tuple(new if x==old else x for x in F[f])
                assert len(set(swapped))==7 and tuple(sorted(boundary(swapped))) in cycles
            red.append((inner,a,b,u,v,tuple(P)))
    return sorted(cycles),red

def targets(F,seq,previous,stats,d):
    cycles,red=geometry(F,previous)
    assert red
    es=sorted({e for H in F for e in boundary(H)})
    idx={e:i+1 for i,e in enumerate(es)}
    flag=[len(es)+i+1 for i in range(len(F))]
    # A Boolean variable for EACH ORIGINAL EDGE: no chain-count encoding.
    clauses=[[idx[e] for e in C] for C in cycles]
    for f,H in enumerate(F):
        E=[idx[e] for e in boundary(H)]
        clauses.extend([[-x,-y,-z] for x,y,z in combinations(E,3)])
        clauses.extend([[flag[f],-x,-y] for x,y in combinations(E,2)])
        clauses.extend([[-flag[f]]+[x for x in E if x!=y] for y in E])
    clauses.extend([[-x,-y,-z] for x,y,z in combinations(flag,3)])
    clauses.extend([[x for x in flag if x!=y] for y in flag])
    with Solver(name='m22',bootstrap_with=clauses) as s:
        assert s.solve()
        pos=set(s.get_model())
        R={e for e in es if idx[e] in pos}
        X={f for f,t in enumerate(flag) if t in pos}
        assert len(X)==2 and len(R)==d+1 and all(R.intersection(C) for C in cycles)
        assert all(len(R.intersection(boundary(H)))==1+(f in X) for f,H in enumerate(F))
        stats['positive_control_bases']+=1
        for pair in combinations(range(len(F)),2):
            cap=set(pair)
            def usable(t):
                inner,a,b,*_=t
                return not cap.intersection(inner) and not {a,b}<=cap
            if any(usable(t) for t in red): continue
            stats['blocked_face_pairs']+=1
            if s.solve(assumptions=[flag[f] for f in pair]):
                stats['blocked_feasible']+=1
                if d>=6:
                    pos=set(s.get_model())
                    print("DISCREPANCY",d,seq,pair,[e for e in es if idx[e] in pos],flush=True)
                    raise RuntimeError("irreducible physical repair exists")
        # For a concrete positive control audit every applicable deletion.
        for inner,a,b,u,v,P in red:
            if X.intersection(inner) or {a,b}<=X: continue
            y,z=P[0],P[-1]
            if b in X: y,z=z,y
            arms=tuple(1+2*(e in R) for e in
                       [edge(u,y),edge(y,v),edge(u,z),edge(z,v)])
            long=5+2*sum(edge(x,t) in R for x,t in zip(P,P[1:]))
            assert (*arms,long) in [(1,1,1,1,7),(1,3,3,1,5),(3,1,1,3,5)]
            lower=[tuple(y if x==z else x for x in H)
                   for f,H in enumerate(F) if f not in inner]
            R0=R.intersection(e for H in lower for e in boundary(H))
            assert len(R0)==d
            assert sorted(len(R0.intersection(boundary(H))) for H in lower)==[1]*(len(lower)-2)+[2,2]
            assert all(F[f] in lower for f in X)
            stats['positive_control_deletions']+=1

F=expand([tuple(range(7)),tuple(reversed(range(7)))],0,0)
cur={key(F):(F,[(0,0)])}
for d in range(3,9):
    prev=cur; cur={}
    for F,seq in prev.values():
        degree=Counter(v for H in F for v in H)
        for f,H in enumerate(F):
            for y in H:
                if degree[y]==2:
                    Z=expand(F,f,y); k=key(Z)
                    if k not in cur: cur[k]=(Z,seq+[(f,y)])
    stats=Counter()
    for F,seq in cur.values(): targets(F,seq,prev,stats,d)
    print("depth",d,"physical facial maps",len(cur),"blocked pairs tested",stats['blocked_face_pairs'],
          "blocked feasible",stats['blocked_feasible'],"positive controls",stats['positive_control_bases'],
          "audited deletions",stats['positive_control_deletions'],"elapsed",
          round(time.monotonic()-start,1),flush=True)
```
