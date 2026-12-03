```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Choose a factor minimizing (number of cycles, sorted list of lengths)
# lexicographically. This still gives all the previously used no-merge clauses.
# NEW: A segment can neither be moved to another cycle nor be joined to it
# by a spanning path if the cycle left behind has length < min(m,n).
def instance(m,n):
    pool=IDPool()
    C,D=tuple(range(m)),tuple(range(m,m+n))
    V=C+D
    e={(u,v):pool.id(('e',u,v)) for u in V for v in V if u!=v}
    eq={(u,v):pool.id(('eq',u,v)) for u,v in combinations(V,2)}
    col=[[pool.id(('col',u,i)) for i in range(5)] for u in V]
    cl=[]
    order=(0,m)+tuple(u for u in V if u not in (0,m))
    for k,u in enumerate(order):
        cl.append(col[u])
        cl.extend([-a,-b] for a,b in combinations(col[u],2))
        for i in range(1,5):
            cl.append([-col[u][i]]+[col[v][i-1] for v in order[:k]])
    for row in zip(*col):
        cl.extend(CardEnc.atmost(list(row),5,vpool=pool,encoding=EncType.seqcounter).clauses)
    for (u,v),z in eq.items():
        a,b=e[u,v],e[v,u]
        cl.extend([[a,b,z],[-a,-b],[-a,-z],[-b,-z]])
        for i,j in zip(col[u],col[v]):
            cl.extend([[-i,-j,z],[-z,-i,j],[-z,i,-j]])
    for u,v,w in combinations(V,3):
        a,b,c=eq[u,v],eq[u,w],eq[v,w]
        cl.extend([[-a,-b,c],[-a,-c,b],[-b,-c,a]])
    s,p={},{}
    for A in (C,D):
        for i,u in enumerate(A):
            s[u],p[u]=A[(i+1)%len(A)],A[i-1]
            cl.append([e[u,s[u]]])
    hp={}
    for A in (C,D):
        for u in A:
            for v in A:
                h=hp[u,v]=pool.id(('hp',u,v))
                if u==v:
                    cl.append([h])
                    continue
                w=s[u]
                while w!=v:
                    cl.append([-e[u,s[w]],-e[w,s[v]],h])
                    w=s[w]
    for A,B in ((C,D),(D,C)):
        for u,w in combinations(A,2):
            z=pool.id(('twopath',u,w))
            for v in B:
                cl.extend([[-e[u,s[v]],-e[v,s[w]],z],
                           [-e[w,s[v]],-e[v,s[u]],-z]])
        for u in A:
            T={}
            for v in B:
                t=T[v]=pool.id(('through',u,v))
                for b in B:
                    cl.append([-e[u,s[b]],-hp[b,v],t])
                cl.append([-e[u,s[v]],-e[v,s[u]]])
            for w in A:
                k=pool.id(('bridge',u,w))
                for v in B:
                    cl.append([-T[v],-e[v,s[w]],k])
                cl.append([-k,-hp[w,u]])
                # Bridge from u via all of B to s[w]. Close it by following
                # A from s[w] to u. The remaining interval s[u]..w has L
                # vertices and closes with w->s[u]. These two cycles improve
                # the global sorted length list precisely when L<min(m,n).
                L=(w-u)%len(A)
                if 3<=L<min(m,n):
                    cl.append([-k,-e[w,s[u]]])
    cl.extend([[e[0,m]],[e[s[0],p[m]]]])
    bs=[]
    for y in D:
        for x in C:
            b=pool.id(('bad',y,x))
            a,z=e[y,x],e[s[y],p[x]]
            cl.extend([[-b,a],[-b,z],[-a,-z,b]])
            bs.append(b)
    cl.append(bs)
    return cl,e,V

def ham(E,V):
    V=tuple(V)
    T=set(V)
    E={uv:z for uv,z in E.items() if uv[0] in T and uv[1] in T}
    cl=[]
    for u in V:
        for j in (0,1):
            row=[z for uv,z in E.items() if uv[j]==u]
            cl.append(row)
            cl.extend([-a,-b] for a,b in combinations(row,2))
    with Solver(name='m22',bootstrap_with=cl) as so:
        while so.solve():
            M=set(so.get_model())
            f={u:v for (u,v),z in E.items() if z in M}
            left=set(V)
            paths=[]
            while left:
                a=min(left)
                path=[]
                while a in left:
                    left.remove(a)
                    path.append(a)
                    a=f[a]
                paths.append(path)
            if len(paths)==1:
                return paths[0]
            for path in paths:
                so.add_clause([-E[u,f[u]] for u in path])
    return None

def improvement(E,V,m):
    H=ham(E,V)
    if H: return [H]
    # Generate every shorter cycle, once by its least vertex.
    def extend(P):
        if len(P)>=3 and (P[-1],P[0]) in E:
            H=ham(E,[v for v in V if v not in P])
            if H: return [P,H]
        if len(P)+1<m:
            for w in V:
                if w>P[0] and w not in P and (P[-1],w) in E:
                    F=extend(P+[w])
                    if F: return F
        return None
    if m>3:
        for u in V:
            F=extend([u])
            if F: return F
    return None

def exact(m,n,budget):
    cl,e,V=instance(m,n)
    cnt=Counter()
    start=monotonic()
    # No assumptions. Every proof is for the unconditional input CNF.
    with Solver(name='g4',bootstrap_with=cl,with_proof=True) as so:
        while True:
            so.conf_budget(budget)
            ok=so.solve_limited()
            if ok is None or monotonic()-start>24:
                return 'pending',dict(cnt),so.accum_stats()['conflicts']
            if ok is False:
                proof=so.get_proof()
                break
            M=set(so.get_model())
            E={uv:z for uv,z in e.items() if z in M}
            F=improvement(E,V,m)
            if not F: return 'locally minimal witness',dict(cnt),sorted(E)
            flat=sum(F,[])
            assert len(flat)==len(set(flat))==len(V) and set(flat)==set(V)
            assert len(F)==1 or len(F)==2 and min(map(len,F))<m
            block=[-e[u,v] for H in F for u,v in zip(H,H[1:]+H[:1])]
            assert all(-a in M for a in block)
            cl.append(block)
            so.add_clause(block)
            cnt[len(F)]+=1
    adds=0
    with Solver(name='m22',bootstrap_with=cl) as ck:
        for line in proof:
            if line.startswith('d '): continue
            row=list(map(int,line.split()))
            assert row.pop()==0
            assert not ck.propagate(assumptions=[-a for a in row])[0],(m,n,adds,row)
            ck.add_clause(row)
            adds+=1
        assert not ck.propagate()[0],(m,n,'no terminal contradiction')
    return 'RUP',dict(cnt),adds

pending=[(8,17),(12,13),(10,12),(4,21),(5,13),(5,14),(5,15),(5,16),(5,17),
         (5,20),(6,12),(6,13),(6,14),(6,15),(6,16),(6,19),(7,10),(7,11),
         (7,12),(7,13),(7,14),(7,15),(7,18),(8,9),(8,10),(8,11),(8,12),
         (8,13),(8,14),(9,9),(9,10),(9,11),(9,12),(9,13),(9,16),(10,10),
         (10,11),(10,15),(11,11),(11,14)]
start=monotonic()
done=[]
for m,n in [(3,3),(12,13),(8,17)]+[p for p in pending if p not in [(12,13),(8,17)]]:
    res=exact(m,n,85000 if m+n==25 else 55000)
    if res[0]=='RUP': done.append((m,n))
    print((m,n),str(res)[:700],"seconds",round(monotonic()-start,1),flush=True)
    if res[0]=='locally minimal witness' or monotonic()-start>220: break
print("certified this run",done,"remaining",[p for p in pending if p not in done])
```
