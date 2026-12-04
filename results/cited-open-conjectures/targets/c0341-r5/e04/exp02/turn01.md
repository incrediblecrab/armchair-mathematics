```python
from pathlib import Path
src = r'''
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def pair(u,v): return (u,v) if u<v else (v,u)
paths={}
n=6
for (u,v),d in zip([(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,5),(4,5)], [3,3,3,3,2,2,1,1,2]):
    paths[u,v]=[u,*range(n,n+d-1),v]
    paths[v,u]=paths[u,v][::-1]
    n+=d-1
assert n==17 and paths[4,5]==[4,16,5]
faces=[]
for f in [(0,1,2),(3,4,5),(0,1,4,3),(0,2,5,3),(1,2,5,4)]:
    faces.append(sum((paths[u,v][:-1] for u,v in zip(f,f[1:]+f[:1])),[]))
# Set q=3 for both original edges at vertex 16, at zero cost.
# Removing all optional chords incident to 16 does not affect A0.
base={pair(u,v) for f in faces for u,v in zip(f,f[1:]+f[:1]) if 16 not in (u,v)}
places={}
cross=[]
for i,f in enumerate(faces):
    diagonals=[]
    for a,b in combinations(range(len(f)),2):
        e=pair(f[a],f[b])
        if 16 in e or e in base: continue
        p=(i,a,b)
        places.setdefault(e,[]).append(p)
        for c,d in diagonals:
            if a<c<b<d or c<a<d<b: cross.append((p,(i,c,d)))
        diagonals.append((a,b))
edges=sorted(base|places.keys())
eid={e:i for i,e in enumerate(edges)}
def independent(s):
    return not any(pair(u,v) in base for u,v in combinations(s,2))
sets={j:[s for s in combinations(range(16),j) if independent(s)] for j in (5,6,7,8)}
def cycles(active, q, maxlen):
    adj=[[] for _ in range(16)]
    for e in active:
        u,v=edges[e]; d=1+2*q.get(e,0)
        adj[u].append((v,e,d)); adj[v].append((u,e,d))
    def visit(root,u,seen,es,dist,first):
        for v,e,d in adj[u]:
            nd=dist+d
            if nd>maxlen: continue
            if v==root:
                if nd%2 and first<u: yield tuple(sorted((*es,e)))
            elif v>root and nd<maxlen and not (seen>>v)&1:
                yield from visit(root,v,seen|(1<<v),(*es,e),nd,v if not es else first)
    for r in range(16):
        yield from visit(r,r,1<<r,(),0,-1)

def experiment(a, budget, seconds=100, solver='cadical195', upfront=3):
    start=monotonic(); pool=IDPool(); S=Solver(name=solver)
    x={i:pool.id(('x',i)) for i in range(len(edges))}
    q={i:[pool.id(('q',i,j)) for j in range(1,4)] for i in x}
    pv={p:pool.id(('p',p)) for ps in places.values() for p in ps}
    add=S.add_clause
    for i,e in enumerate(edges):
        if e in base: add([x[i]])
        else:
            ps=[pv[p] for p in places[e]]
            add([-x[i],*ps])
            for p in ps: add([-p,x[i]])
            for p,r in combinations(ps,2): add([-p,-r])
        t=q[i]; add([-t[0],x[i]]); add([-t[1],t[0]]); add([-t[2],t[1]])
    for p,r in cross: add([-pv[p],-pv[r]])
    for s in sets[a+1]:
        add([x[eid[u,v]] for u,v in combinations(s,2) if (u,v) in places])
    for c in CardEnc.atmost([v for t in q.values() for v in t],bound=budget,vpool=pool,encoding=EncType.seqcounter).clauses: add(c)
    known=set()
    def cut(c):
        if c in known: return
        known.add(c)
        guard=[-x[i] for i in c if edges[i] not in base]
        # All maximal patterns of nonnegative allocations summing to need-1.
        rem=(9-len(c))//2-1
        def rec(j,r,ls):
            if j==len(c)-1:
                add(guard+ls+[q[c[j]][r]])
            else:
                for t in range(r+1): rec(j+1,r-t,ls+[q[c[j]][t]])
        rec(0,rem,[])
    for c in cycles(x,{},upfront): cut(c)
    it=0
    while monotonic()-start<seconds:
        S.conf_budget(18000)
        res=S.solve_limited()
        if res is None: continue
        if not res: break
        pos=set(i for i in S.get_model() if i>0)
        active=[i for i in x if x[i] in pos]
        amounts={i:sum(t in pos for t in q[i]) for i in active}
        bad=list(cycles(active,amounts,7)); it+=1
        if not bad:
            chords=[edges[i] for i in active if edges[i] not in base]
            alpha=max(j for j in range(1,a+1) if any(all(eid.get(e) not in active for e in combinations(s,2)) for s in combinations(range(16),j)))
            print('WITNESS',a,budget,'A0',alpha,'chords',chords,'repairs',[(edges[i],v) for i,v in amounts.items() if v],
                  'placements',[p for p in pv if pv[p] in pos],flush=True)
            break
        assert all(c not in known for c in bad)
        for c in bad: cut(c)
    else: res='TIME'
    print('result',a,budget,res,'models',it,'cycle cuts',dict(Counter(map(len,known))),'conflicts',S.accum_stats()['conflicts'],'sec',round(monotonic()-start,2),flush=True)
    S.delete()
    return res
'''
Path('prism_chord_exp.py').write_text(src)
exec(src)
print('faces',faces,'positive base edges',len(base),'optional edges',len(places),'placements',sum(map(len,places.values())),'base independent sets',{j:len(ss) for j,ss in sets.items()},flush=True)
for a,b in [(6,5),(5,12),(4,19)]:
    experiment(a,b,78)
```
