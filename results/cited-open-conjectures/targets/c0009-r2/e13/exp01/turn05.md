```python
from itertools import combinations
from hashlib import sha256
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# Independent fixed-profile encoding. F(u,v,t) now requires the FIRST
# TWO vertices to be exactly u,v, unlike the endpoint ranks in turn 4.
# There are no seed assumptions, no skip inequalities and no X variables.
G = nx.from_graph6_bytes(b"GhI[aS")
start = monotonic()

def instance(k, cap=13):
    w = [c for c,m in enumerate((5,5,5,5,2,k,8-k,2)) for _ in range(m)]
    n = len(w)
    nv = 1
    clauses = [[1]]
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    def add(*ls):
        if 1 in ls: return
        q = set(ls) - {-1}
        if not any(-x in q for x in q):
            clauses.append(sorted(q, key=lambda x:(abs(x),x)))
    O = {}
    for u,v in combinations(range(n),2):
        O[u,v] = 1 if w[u]==w[v] else fresh()
        O[v,u] = -O[u,v]
    for u,v,z in combinations(range(n),3):
        add(-O[u,v],-O[v,z], O[u,z])
        add( O[u,v], O[v,z],-O[u,z])
    F = {}
    red = lambda u,v: not G.has_edge(w[u],w[v])
    for u in range(n):
        for v in range(n):
            if u==v or not red(u,v): continue
            F[u,v,2] = 1
            for t in range(3,cap+1):
                F[u,v,t] = fresh()
                add(-F[u,v,t],F[u,v,t-1])
            F[u,v,cap+1] = -1
            if w[u]==w[v]:
                add(F[u,v,abs(u-v)+1])
    for u,v in combinations(range(n),2):
        if not red(u,v): continue
        for z in range(n):
            if z in (u,v) or not (red(u,z) or red(v,z)): continue
            a,b = O[u,z],O[z,v]
            if a==-b: continue
            if a==b: inside = 1
            elif abs(a)==1: inside = a*b
            elif abs(b)==1: inside = b*a
            else:
                inside = fresh()
                add(-a,-b,inside)
                add(a,b,inside)
            for i,j in ((u,v),(v,u)):
                if red(j,z):
                    for t in range(2,cap+1):
                        add(-inside,-F[j,z,t],F[i,j,t+1])
    return w,O,nv,clauses

def verify(w):
    n=len(w)
    # Exact longest traversal with a prescribed single starting endpoint.
    def greatest(v):
        r=[[1]*n for _ in v];l=[[1]*n for _ in v]
        for d in range(1,n):
            for i in range(n-d):
                j=i+d
                r[i][j]=max((1+l[h][j-1] for h in range(i,j)
                             if not G.has_edge(v[h],v[j])),default=1)
                l[i][j]=max((1+r[i+1][h] for h in range(i+1,j+1)
                             if not G.has_edge(v[i],v[h])),default=1)
        return max(map(max,r))
    return (greatest(w[::-1]),greatest(w),
            sum(G.has_edge(a,b) and G.has_edge(b,c) and G.has_edge(c,a)
                for a,b,c in combinations(w,3)))

def rup(clauses, proof, deadline):
    # Ignore deletion steps: retaining extra clauses preserves every RUP
    # implication. Never call solve() on the independent propagation engine.
    h=sha256(); additions=0; last_empty=False
    with Solver(name='m22', bootstrap_with=clauses) as ck:
        for idx,line in enumerate(proof):
            if idx%4096==0 and monotonic()>deadline:
                return ('checker cutoff', additions)
            if line.startswith('d'): continue
            row=list(map(int,line.split()))
            assert row and row[-1]==0
            c=row[:-1]
            conflict = not ck.propagate(assumptions=[-x for x in c])[0]
            if not conflict:
                return ('non-RUP addition',idx,c[:12])
            additions+=1
            h.update((' '.join(map(str,row))+'\n').encode())
            last_empty=not c
            if last_empty: break
            ck.add_clause(c)
        if not last_empty:
            if ck.propagate()[0]: return ('no terminal conflict',additions)
            additions+=1;h.update(b'0\n')
    return ('RUP verified',additions,h.hexdigest())

for k in (3,4):
    w,O,nv,clauses=instance(k)
    print("profile",k,"variables",nv,"clauses",len(clauses),flush=True)
    with Solver(name='g4', bootstrap_with=clauses, with_proof=True) as sol:
        timer=Timer(85,sol.interrupt)
        timer.start()
        try:
            result=sol.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("unseeded status",result,"conflicts",sol.accum_stats()['conflicts'],
              "seconds",round(monotonic()-start,1),flush=True)
        if result is False:
            proof=sol.get_proof()
            print("proof lines",len(proof),
                  rup(clauses,proof,min(start+267,monotonic()+34)),flush=True)
            del proof
        elif result is True:
            pos={x for x in sol.get_model() if x>0}
            def val(l):
                return l in pos if l>0 else -l not in pos
            perm=sorted(range(32),key=lambda j:sum(val(O[i,j]) for i in range(32) if i!=j))
            z=[w[i] for i in perm]
            rr=verify(z)
            print("WITNESS",''.join(map(str,z)),"least/greatest ranks and blue triangles /4960",rr,flush=True)
            assert max(rr[:2])<=13 and rr[2]==0
```
