```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def pair(m,n):
    pool=IDPool()
    C=tuple(range(m))
    D=tuple(range(m,m+n))
    V=C+D
    s,p={},{}
    for A in (C,D):
        for i,u in enumerate(A):
            s[u],p[u]=A[(i+1)%len(A)],A[i-1]
    cl=[]
    e={(u,v):pool.id(('arc',u,v)) for u in V for v in V if u!=v}
    col=[[pool.id(('color',u,j)) for j in range(5)] for u in V]
    order=(0,m)+tuple(i for i in V if i not in (0,m))
    for k,u in enumerate(order):
        cl.append(col[u])
        cl.extend([-a,-b] for a,b in combinations(col[u],2))
        for j in range(1,5):
            cl.append([-col[u][j]]+[col[z][j-1] for z in order[:k]])
    for row in zip(*col):
        cl.extend(CardEnc.atmost(list(row),5,vpool=pool,encoding=EncType.seqcounter).clauses)
    for u,v in combinations(V,2):
        a,b=e[u,v],e[v,u]
        f=pool.id(('eq',u,v))
        cl.extend([[a,b,f],[-a,-b],[-a,-f],[-b,-f]])
        for i,j in zip(col[u],col[v]):
            cl.extend([[-i,-j,f],[-f,-i,j],[-f,i,-j]])
    for x in V:
        cl.append([e[x,s[x]]])
    # In the cut graph H, u -> v denotes the original arc u -> succ(v).
    # Opposite 2-paths via the other side give an alternating 4-segment merge.
    for A,B in ((C,D),(D,C)):
        for u,w in combinations(A,2):
            z=pool.id(('twopath',u,w))
            for v in B:
                cl.extend([[-e[u,s[v]],-e[v,s[w]],z],
                           [-e[w,s[v]],-e[v,s[u]],-z]])
    hp={}
    for A in (C,D):
        for u in A:
            for v in A:
                h=hp[u,v]=pool.id(('path',u,v))
                if u==v:
                    cl.append([h])
                else:
                    w=s[u]
                    while w!=v:
                        cl.append([-e[u,s[w]],-e[w,s[v]],h])
                        w=s[w]
    for u in C:
        for v in D:
            z=pool.id(('through',u,v))
            for w in D:
                cl.append([-e[u,s[w]],-hp[w,v],z])
            for w in C:
                cl.append([-z,-e[v,s[w]],-hp[w,u]])
            cl.append([-e[u,s[v]],-e[v,s[u]]])
    cl.extend([[e[0,m]],[e[s[0],p[m]]]])
    bs=[]
    for y in D:
        for x in C:
            b=pool.id(('bad',y,x))
            a,z=e[y,x],e[s[y],p[x]]
            cl.extend([[-b,a],[-b,z],[-a,-z,b]])
            bs.append(b)
    cl.append(bs)
    return cl,e,V,bs

def ham(e,M,V):
    E={uv:z for uv,z in e.items() if z in M}
    cl=[]
    for u in V:
        for j in (0,1):
            row=[z for uv,z in E.items() if uv[j]==u]
            cl.append(row)
            cl.extend([-a,-b] for a,b in combinations(row,2))
    with Solver(name='m22',bootstrap_with=cl) as so:
        while so.solve():
            m=set(so.get_model())
            f={u:v for (u,v),z in E.items() if z in m}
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

def exact(m,n,seconds):
    cl,e,V,bs=pair(m,n)
    start=monotonic()
    blocks=0
    with Solver(name='g4',bootstrap_with=cl,with_proof=True) as so:
        # A single selector assumption fixes both rotations of the second bad
        # arc. Each UNSAT assumption then becomes false at propagation level zero.
        for i,b in enumerate(bs+[None]):
            while True:
                so.conf_budget(18000)
                sat=so.solve_limited(assumptions=[] if b is None else [b])
                if monotonic()-start>seconds:
                    return 'pending',i,blocks,so.accum_stats()['conflicts']
                if sat is None:
                    continue
                if sat is False:
                    break
                M=set(so.get_model())
                H=ham(e,M,V)
                if H is None:
                    return 'unmergeable',i,blocks,sorted(uv for uv,z in e.items() if z in M)
                assert len(H)==len(set(H))==len(V) and set(H)==set(V)
                block=[-e[u,v] for u,v in zip(H,H[1:]+H[:1])]
                assert all(-a in M for a in block)
                so.add_clause(block)
                cl.append(block)
                blocks+=1
        proof=so.get_proof()
    adds=0
    with Solver(name='m22',bootstrap_with=cl) as ck:
        for line in proof:
            if line.startswith('d '):
                continue
            row=list(map(int,line.split()))
            assert row.pop()==0
            assert not ck.propagate(assumptions=[-a for a in row])[0],(m,n,adds,row)
            ck.add_clause(row)
            adds+=1
        assert not ck.propagate()[0],(m,n,'no terminal contradiction')
    return 'RUP',len(bs),blocks,adds

pending=[(8,17),(12,13),(10,12),(4,21),(5,13),(5,14),(5,15),(5,16),(5,17),
         (5,20),(6,12),(6,13),(6,14),(6,15),(6,16),(6,19),(7,10),(7,11),
         (7,12),(7,13),(7,14),(7,15),(7,18),(8,9),(8,10),(8,11),(8,12),
         (8,13),(8,14),(9,9),(9,10),(9,11),(9,12),(9,13),(9,16),(10,10),
         (10,11),(10,15),(11,11),(11,14)]
start=monotonic()
done=[]
for m,n in [(3,3),(8,17),(12,13)]+sorted(p for p in pending if p not in [(8,17),(12,13)]):
    out=exact(m,n,10 if m+n==25 else 6)
    if out[0]=='RUP':
        done.append((m,n))
    print((m,n),str(out)[:600],"elapsed",round(monotonic()-start,1),flush=True)
    if out[0]=='unmergeable' or monotonic()-start>220:
        break
print("certified this run:",done,"still pending:",[p for p in pending if p not in done])
```
