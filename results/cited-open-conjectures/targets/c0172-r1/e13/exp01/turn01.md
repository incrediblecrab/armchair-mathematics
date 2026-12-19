```python
from pathlib import Path
import tempfile, sys
work = Path(tempfile.mkdtemp(prefix="theta14_"))
(work / "theta.py").write_text(r'''
from itertools import combinations, product
from collections import defaultdict, Counter
import numpy as np
from pysat.solvers import Solver

def edge(x,y):
    return (x,y) if x<y else (y,x)

def sides(t):
    return [edge(x,y) for x,y in combinations(t,2)]

def paths(lengths):
    k=2
    P=[]
    for d in lengths:
        P.append([0]+list(range(k,k+d-1))+[1])
        k+=d-1
    return P,k

def cycle(p,q):
    return p+q[-2:0:-1]

# A terminal gets a nonempty cyclic run of edges of the facial walk.
# At each change of run insert the triangle joining both terminals to
# the common core corner. Repeated occurrences of a branch root must
# receive disjoint incident sets of terminals.
def collars(w,start):
    L=len(w)
    for cuts in combinations(range(L),3):
        a,b,c=cuts
        t=[start+(0 if a<=i<b else 1 if b<=i<c else 2) for i in range(L)]
        faces=[]
        used=defaultdict(set)
        for i,x in enumerate(w):
            incident={t[i-1],t[i]}
            if used[x] & incident:
                break
            used[x].update(incident)
            faces.append((x,w[(i+1)%L],t[i]))
            if t[i]!=t[i-1]:
                faces.append((x,t[i-1],t[i]))
        else:
            term=tuple(range(start,start+3))
            yield cuts,faces+[term],term

def geometries(lengths,branches):
    P,k=paths(lengths)
    walks=[cycle(P[i],P[i+1]) for i in (0,1)]
    rim=cycle(P[2],P[0])
    sites=[(j,i) for j in (0,1) for i in range(len(walks[j]))]
    for placement in combinations(sites,branches):
        W=[[],[]]
        core=k
        for j in (0,1):
            for i,v in enumerate(walks[j]):
                W[j].append(v)
                if (j,i) in placement:
                    W[j].extend([core,v])
                    core+=1
        for (u,F,s),(v,H,t) in product(collars(W[0],core),collars(W[1],core+3)):
            yield (lengths,placement,u,v),F+H,[s,t],rim,core

def adjacency(F):
    n=max(max(t) for t in F)+1
    A=[set() for _ in range(n)]
    for t in F:
        for x,y in sides(t):
            A[x].add(y); A[y].add(x)
    return A

def capped(F,rim):
    n=max(max(t) for t in F)+1
    S=F+[(n,rim[i-1],v) for i,v in enumerate(rim)]
    assert len(set(map(lambda t:tuple(sorted(t)),S)))==len(S)
    inc=defaultdict(list)
    links=[defaultdict(set) for _ in range(n+1)]
    for i,t in enumerate(S):
        assert len(set(t))==3
        for j,x in enumerate(t):
            y,z=t[j-1],t[(j+1)%3]
            inc[edge(y,z)].append((i,x))
            links[x][y].add(z); links[x][z].add(y)
    assert all(len(val)==2 for val in inc.values())
    assert n+1-len(inc)+len(S)==2
    for link in links:
        assert link and all(len(s)==2 for s in link.values())
        visited=set()
        todo=[next(iter(link))]
        while todo:
            x=todo.pop()
            if x not in visited:
                visited.add(x); todo.extend(link[x]-visited)
        assert len(visited)==len(link)
    # All constructed faces are attached to a connected theta.
    return S,inc

def flip(F,marked,rim):
    A=adjacency(F)
    S,inc=capped(F,rim)
    eid={e:i+1 for i,e in enumerate(inc)}
    added=defaultdict(list)
    diag={}
    clauses=[]
    for e,((_,u),(_,v)) in inc.items():
        i=eid[e]
        if u==v:
            clauses.append([-i])
        else:
            diag[e]=edge(u,v)
            added[diag[e]].append(i)
    for t in S:
        clauses.extend([-eid[e],-eid[f]] for e,f in combinations(sides(t),2))
    top=len(eid)
    def fresh():
        nonlocal top
        top+=1
        return top
    keep={}
    for e in set(inc)|set(added):
        keep[e]=w=fresh()
        lits=([-eid[e]] if e in inc else [])+added.get(e,[])
        clauses.append([-w]+lits)
        clauses.extend([w,-p] for p in lits)
    T=set(x for t in marked for x in t)
    for t in marked:
        clauses.extend([keep[e]] for e in sides(t))
    for v,N in enumerate(A):
        if v in T: continue
        choices=[]
        for Q in combinations(sorted(N),min(len(N),3)):
            E=[edge(i,j) for i,j in combinations(Q,2)]
            if all(e in keep for e in E):
                q=fresh()
                clauses.extend([-q,keep[e]] for e in E)
                choices.append(q)
        clauses.append(choices)
    with Solver(name='g3',bootstrap_with=clauses) as sol:
        if not sol.solve():
            return None
        pos=set(i for i in sol.get_model() if i>0)
    sel={e for e,i in eid.items() if i in pos}
    assert all(sum(e in sel for e in sides(t))<=1 for t in S)
    new=(set(inc)-sel)|{diag[e] for e in sel}
    assert all(set(sides(t))<=new for t in marked)
    for v,N in enumerate(A):
        if v not in T:
            assert any(all(edge(i,j) in new for i,j in combinations(Q,2))
                       for Q in combinations(N,min(len(N),3)))
    return sorted(sel)

def centered(F,marked):
    A=adjacency(F)
    for t in marked:
        u=len(A)
        A.append(set(t))
        for v in t: A[v].add(u)
    return A

# Exact sum-product on the ACTUAL centered graph. Fix the corners of
# one marked face to 0,1,2: its center demands a rainbow triple, hence
# exactly 24 relabelings. The center itself remains a free variable.
def mapcount(F,marked):
    A=centered(F,marked)
    assert len(A)<32   # every intermediate count is bounded by 4^n
    fixed=dict(zip(marked[0],range(3)))
    free=set(range(len(A)))-fixed.keys()
    factors=[]
    pop=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
    bits=np.array([1,2,4,8],dtype=np.uint8)
    for N in A:
        scope=tuple(sorted(N & free))
        start=0
        for v in N & fixed.keys(): start|=1<<fixed[v]
        seen=np.array(start,dtype=np.uint8)
        for j in range(len(scope)):
            shp=[1]*len(scope); shp[j]=4
            seen=seen|bits.reshape(shp)
        table=(pop[seen]>=min(len(N),3))
        if not np.all(table):
            factors.append((scope,np.asarray(table,dtype=np.uint64)))
    const=24
    while free:
        def cost(i):
            return len(set().union(*(s for s,_ in factors if i in s))),i
        i=min(free,key=cost); free.remove(i)
        bucket=[(s,t) for s,t in factors if i in s]
        if not bucket:
            const*=4; continue
        factors=[(s,t) for s,t in factors if i not in s]
        S=tuple(sorted(set().union(*(s for s,_ in bucket))))
        val=np.uint64(1)
        for s,t in bucket:
            val=val*t.reshape(tuple(4 if x in s else 1 for x in S))
        val=val.sum(axis=S.index(i),dtype=np.uint64)
        factors.append((tuple(x for x in S if x!=i),val))
    for s,t in factors:
        assert not s
        const*=int(t)
    return const
''')
sys.path.insert(0,str(work))
from theta import *
print("WORK",str(work),flush=True)

lengths_list=[(1,2,2),(2,1,2),(2,2,2),(1,2,3),(2,1,3),(2,3,2),(2,2,3),(1,3,3)]
total=Counter()
smallest=None
for lengths in lengths_list:
    for b in (0,1):
        stat=Counter()
        lo=hi=None
        for key,F,M,rim,core in geometries(lengths,b):
            assert set(range(core))==set(range(len(adjacency(F))))-{v for t in M for v in t}
            stat["tested"]+=1
            if flip(F,M,rim) is not None:
                stat["certified"]+=1
                continue
            c=mapcount(F,M)
            stat["counted"]+=1
            stat["zero"]+=int(c==0)
            lo=c if lo is None else min(lo,c)
            hi=c if hi is None else max(hi,c)
            if smallest is None or c<smallest[0]:
                smallest=(c,key,F,[F.index(t) for t in M],rim)
        total.update(stat)
        print(lengths,b,dict(stat),"count range",lo,hi,flush=True)
print("TOTAL",dict(total),"minimum uncertified example",smallest,flush=True)
```
