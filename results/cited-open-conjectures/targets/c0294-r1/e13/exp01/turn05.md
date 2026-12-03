```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def pair_test(m,n,budget=40000):
    N=m+n
    C,D=tuple(range(m)),tuple(range(m,N))
    pool=IDPool()
    var=pool.id
    cl=[]
    e={(u,v):var(('e',u,v)) for u in range(N) for v in range(N) if u!=v}
    col=[[var(('c',u,i)) for i in range(5)] for u in range(N)]
    # Name colors by first appearance, with the two anchored vertices first.
    order=[0,m]+[u for u in range(N) if u not in (0,m)]
    for j,u in enumerate(order):
        cl.append(col[u])
        cl.extend([-a,-b] for a,b in combinations(col[u],2))
        for i in range(1,5):
            cl.append([-col[u][i]]+[col[v][i-1] for v in order[:j]])
    for i in range(5):
        cl.extend(CardEnc.atmost([cu[i] for cu in col],5,vpool=pool,
                                 encoding=EncType.seqcounter).clauses)
    for u,v in combinations(range(N),2):
        a,b=e[u,v],e[v,u]
        z=var(('eq',u,v))
        cl.extend([[a,b,z],[-a,-b],[-a,-z],[-b,-z]])
        for i in range(5):
            x,y=col[u][i],col[v][i]
            cl.extend([[-x,-y,z],[-z,-x,y],[-z,x,-y]])
    s,p={},{}
    hp={}
    for A in (C,D):
        for j,u in enumerate(A):
            s[u],p[u]=A[(j+1)%len(A)],A[j-1]
            cl.append([e[u,s[u]]])
        for u in A:
            for v in A:
                h=hp[u,v]=var(('path',u,v))
                if u==v:
                    cl.append([h])
                else:
                    # Path from s[u] to v:
                    # [s[u]..w] [s[v]..u] [s[w]..v].
                    w=s[u]
                    while w!=v:
                        cl.append([-e[u,s[w]],-e[w,s[v]],h])
                        w=s[w]
    # Two spanning paths with compatible cross arcs merge the cycles.
    for u in C:
        for v in D:
            z=var(('throughD',u,v))
            for w in D:
                cl.append([-e[u,s[w]],-hp[w,v],z])
            for w in C:
                cl.append([-z,-e[v,s[w]],-hp[w,u]])
    # Cut both cycles twice, then alternate their four segments.
    for x,z in combinations(C,2):
        for y in D:
            for w in D:
                if y!=w:
                    cl.append([-e[y,x],-e[p[z],s[y]],-e[w,z],-e[p[x],s[w]]])
    # A bad arc and its shifted mate must point the same way, since the
    # opposite mate would immediately merge the cycles. Rotate the first.
    cl.extend([[e[0,m]],[e[s[0],p[m]]]])
    bs=[]
    for y in D:
        for x in C:
            b=var(('bad',y,x))
            bs.append(b)
            cl.extend([[-b,e[y,x]],[-b,e[s[y],p[x]]]])
    cl.append(bs)
    return cl,e,(C,D)

def hamilton(e,model,V):
    arcs={uv:z for uv,z in e.items() if z in model}
    cls=[]
    for u in V:
        for j in (0,1):
            row=[z for uv,z in arcs.items() if uv[j]==u]
            cls.append(row)
            cls.extend([-a,-b] for a,b in combinations(row,2))
    with Solver(name='m22',bootstrap_with=cls) as so:
        while so.solve():
            M=set(so.get_model())
            f={u:v for (u,v),z in arcs.items() if z in M}
            unseen=set(V)
            pieces=[]
            while unseen:
                a=min(unseen)
                P=[]
                while a in unseen:
                    unseen.remove(a)
                    P.append(a)
                    a=f[a]
                pieces.append(P)
            if len(pieces)==1:
                return pieces[0]
            for P in pieces:
                so.add_clause([-arcs[u,f[u]] for u in P])
    return None

def exact(m,n,budget):
    cl,e,(C,D)=pair_test(m,n)
    cnt=0
    start=monotonic()
    with Solver(name='g4',bootstrap_with=cl,with_proof=True) as so:
        while True:
            so.conf_budget(budget)
            ok=so.solve_limited()
            if ok is None or monotonic()-start>35:
                return 'pending',cnt,so.accum_stats()['conflicts']
            if ok is False:
                proof=so.get_proof()
                break
            M=set(so.get_model())
            H=hamilton(e,M,C+D)
            if H is None:
                return 'unmergeable',cnt,sorted(uv for uv,z in e.items() if z in M)
            assert len(H)==len(set(H))==m+n and set(H)==set(C+D)
            block=[-e[u,v] for u,v in zip(H,H[1:]+H[:1])]
            assert all(-z in M for z in block)
            so.add_clause(block)
            cl.append(block)
            cnt+=1
    adds=0
    with Solver(name='m22',bootstrap_with=cl) as ck:
        for line in proof:
            if line.startswith('d '):
                continue
            row=list(map(int,line.split()))
            assert row.pop()==0
            assert not ck.propagate(assumptions=[-a for a in row])[0],(m,n,row)
            ck.add_clause(row)
            adds+=1
        assert not ck.propagate()[0],(m,n,'missing contradiction')
    return 'RUP',cnt,adds

pairs=[p for p in combinations_with_replacement(range(3,23),2)
       if sum(p)<=22 or sum(p)==25]
probes=[(3,3),(3,22),(8,17),(12,13),(10,12),(7,8)]
order=probes+[p for p in pairs if p not in probes]
start=monotonic()
counts=Counter()
pending=[]
for i,(m,n) in enumerate(order):
    result=exact(m,n,60000 if i<len(probes) else 22000)
    status,b,r=result
    counts[status]+=1
    counts['verified_blocks']+=b if status=='RUP' else 0
    counts['verified_RUP_additions']+=r if status=='RUP' else 0
    if status!='RUP':
        pending.append((m,n))
    if i<len(probes) or i%12==11 or status=='unmergeable':
        print((m,n),str(result)[:1500],"cumulative",dict(counts),
              "seconds",round(monotonic()-start,1),flush=True)
    if status=='unmergeable' or monotonic()-start>220:
        break
print("pending among attempted:",pending,"unattempted:",order[i+1:],
      "totals:",dict(counts),flush=True)
```
