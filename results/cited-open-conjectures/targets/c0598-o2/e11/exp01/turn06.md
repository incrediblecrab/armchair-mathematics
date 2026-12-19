```python
import itertools, time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Independent census branch: label a maximum-degree vertex 0, its
# antineighborhood B next, and its d neighbors last. No resistant
# deletion chain is assumed. At d=9, B must be exactly an induced C4.
def branch(B, d, budget=16000, wall=135):
    tic=time.monotonic()
    n=14; b=len(B); S=list(range(b+1,n))
    assert len(S)==d
    pool=IDPool()
    def var(*name): return pool.id(name)
    one=var("true")
    clauses=[[one]]
    def add(*ls):
        if one in ls:return
        z=set(ls);z.discard(-one)
        if any(-l in z for l in z):return
        clauses.append(list(z))
    def eqand(a,b):
        if a==one:return b
        if b==one or a==b:return a
        if a==-one or b==-one or a==-b:return -one
        a,b=sorted((a,b)); k=var("and",a,b)
        if k not in gates:
            gates.add(k);add(-k,a);add(-k,b);add(k,-a,-b)
        return k
    gates=set()
    X=[[0]*n for _ in range(n)]
    for i in range(n):
        X[i][i]=one
        for j in range(i):
            if j==0: z=one if i in S else -one
            elif i<=b:z=one if B.has_edge(j-1,i-1) else -one
            else:z=var("edge",j,i)
            X[i][j]=X[j][i]=z
    for i in range(n):
        row=[X[i][j] for j in range(n) if i!=j]
        cap=d-row.count(one);free=[x for x in row if abs(x)!=one]
        if cap<0:return "degree impossible"
        if len(free)>cap:
            clauses.extend(CardEnc.atmost(free,cap,vpool=pool,encoding=EncType.seqcounter).clauses)
        for j in range(n):
            if i!=j:
                add(*(eqand(X[i][k],-X[j][k]) for k in range(n) if k not in (i,j)))
    # Lex minimum under every transposition of two vertices in S,
    # reading strict upper-triangular edge bits in row-major order.
    for i,j in itertools.combinations(S,2):
        prefix=one
        for k in range(n):
            if k in (i,j):continue
            a,c=X[i][k],X[j][k]
            if a==c:continue
            add(-prefix,-a,c)
            t=var("lex",i,j,k)
            add(-prefix,a,c,t);add(-prefix,-a,-c,t)
            prefix=t
    # W[i,j,r] is a post-reply safe state in a closed evasion set.
    # Requiring at least one such r for each pair is necessary and
    # sufficient for c(H)>2; the empty choice W=0 cannot satisfy it.
    pairs=list(itertools.combinations_with_replacement(range(n),2))
    W={};P={};Z={}
    for i,j in pairs:
        row=[]
        for r in range(n):
            w=-one
            if one not in (X[i][r],X[j][r]):
                w=var("W",i,j,r)
                add(-w,-X[i][r]);add(-w,-X[j][r]);row.append(w)
            W[i,j,r]=W[j,i,r]=w
        add(*row)
    for i,j in pairs:
        for r in range(n):
            p=var("reply",i,j,r)
            P[i,j,r]=P[j,i,r]=p
            add(-p,*(eqand(X[r][s],W[i,j,s]) for s in range(n)))
    for a,j,r in itertools.product(range(n),repeat=3):
        z=var("half",a,j,r);Z[a,j,r]=z
        for t in range(n):
            add(-z,-X[j][t],P[a,t,r])
    for i,j in pairs:
        for r in range(n):
            w=W[i,j,r]
            if w==-one:continue
            for a in range(n):
                add(-w,-X[i][a],Z[a,j,r])
    def paths(A):
        def rec(p,avail):
            if len(p)==6:
                if p[0]<p[-1]:yield p
                return
            last=p[-1];m=A[last]&avail
            while m:
                z=m&-m;m^=z
                yield from rec(p+(z.bit_length()-1,),avail&~A[last]&~z)
        for i in range(n):
            yield from rec((i,),((1<<n)-1)^(1<<i))
    counts=Counter();answers=[]
    # Preload every P6 obstruction involving >=3 fixed vertices.
    # The remaining obstructions are separated exactly from models.
    seen=set()
    for sub in itertools.combinations(range(n),6):
        if sum(i<=b for i in sub)<3:continue
        pos=range(6)
        for p in itertools.permutations(sub):
            if p[0]>p[-1]:continue
            z=[]
            for l in range(5):
                a=X[p[l]][p[l+1]]
                if a==-one:break
                if a!=one:z.append(-a)
            else:
                for l in pos:
                    for m in range(l+2,6):
                        a=X[p[l]][p[m]]
                        if a==one:break
                        if a!=-one:z.append(a)
                    else:continue
                    break
                else:seen.add(tuple(sorted(z)))
    clauses.extend(seen)
    print("B",nx.to_graph6_bytes(B,header=False).strip(),"d",d,
          "vars",pool.top,"clauses",len(clauses),"preloaded P6",len(seen),
          "setup seconds",round(time.monotonic()-tic,2),flush=True)
    with Solver(name="cadical195",bootstrap_with=clauses) as sol:
        while time.monotonic()-tic<wall:
            sol.conf_budget(budget)
            ans=sol.solve_limited()
            if ans is None:
                counts["budget stops"]+=1
                print("progress",dict(counts),sol.accum_stats()["conflicts"],
                      "seconds",round(time.monotonic()-tic,1),flush=True)
                continue
            if not ans:
                print("EXHAUSTED",d,"results",answers,"stats",dict(counts),
                      "seconds",round(time.monotonic()-tic,1),flush=True)
                return True
            T=set(sol.get_model())
            A=[sum(1<<j for j in range(n) if i!=j and X[i][j] in T) for i in range(n)]
            ps=list(paths(A))
            if ps:
                counts["P6 models"]+=1
                for p in ps:
                    sol.add_clause([(-1 if m==l+1 else 1)*X[p[l]][p[m]]
                                    for l in range(6) for m in range(l+1,6)])
                continue
            G=nx.empty_graph(n)
            G.add_edges_from((i,j) for i in range(n) for j in range(i) if A[i]>>j&1)
            code=nx.to_graph6_bytes(G,header=False).strip().decode()
            answers.append(code)
            print("core",code,flush=True)
            sol.add_clause([-x if x in T else x for i in range(n) for x in X[i][:i] if abs(x)!=one])
    print("INCOMPLETE",d,answers,dict(counts),flush=True)
    return False

branch(nx.cycle_graph(4),9,wall=95)
# At d=8 a C5 antineighborhood is one further independent case.
branch(nx.cycle_graph(5),8,wall=105)
```
