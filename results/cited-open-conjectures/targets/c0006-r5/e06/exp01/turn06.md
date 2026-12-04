```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

E = {(0,1),(0,2),(0,6),(1,3),(1,4),(2,3),(2,7),(3,5),(4,5),(4,7),(5,6),(6,7)}
def run(weights):
    W = tuple(map(int,weights))
    N = sum(W)
    t0 = monotonic()
    slack = sum(W[i]*W[j] for i,j in E)-210
    S = Solver(name="cadical195")
    nv = 0
    def var():
        nonlocal nv
        nv += 1
        return nv
    def add(*c): S.add_clause(c)
    def atmost(xs,k):
        nonlocal nv
        cnf=CardEnc.atmost(xs,k,top_id=nv,encoding=EncType.seqcounter)
        nv=max(nv,cnf.nv)
        S.append_formula(cnf.clauses)
    def OR(xs):
        if len(xs)==1: return xs[0]
        v=var()
        for x in xs: add(-x,v)
        add(-v,*xs)
        return v
    def AND(x,y):
        v=var()
        add(-v,x); add(-v,y); add(-x,-y,v)
        return v
    P=[[var() for t in W] for i in range(N)]
    for row in P:
        add(*row)
        for x,y in combinations(row,2): add(-x,-y)
    for t,w in enumerate(W):
        atmost([row[t] for row in P],w)
    adj=[[b for b in range(8) if tuple(sorted((a,b))) in E] for a in range(8)]
    neigh=[[OR([row[u] for u in adj[t]]) for t in range(8)] for row in P]
    f={}
    for i,j in combinations(range(N),2):
        v=var()
        f[i,j]=v
        for t in range(8):
            for h,k in ((i,j),(j,i)):
                add(-P[h][t],-neigh[k][t],-v)
                add(-P[h][t],neigh[k][t],v)

    misses=[]
    line_counts=[]
    for step in range(1,13):
        nxt={}
        groups={}
        for i,j in f:
            groups.setdefault(j if step%2 else i,[]).append((i,j))
        assert len(groups)==N-step
        for line in groups.values():
            line.sort(reverse=not(step%2))
            seen=None
            for ij in line:
                x=f[ij]
                if seen is not None:
                    if step==12: add(-seen,-x)
                    else: nxt[ij]=AND(seen,x)
                    seen=OR([seen,x])
                else:
                    seen=x
            misses.append(-seen)
        line_counts.append(len(groups))
        f=nxt
    atmost(misses,slack)
    S.conf_budget(65000)
    ans=S.solve_limited()
    print(weights,"edges",210+slack,"eligible lines",sum(line_counts),
          "max missing",slack,"answer",ans,"conflicts",S.accum_stats()["conflicts"],
          "elapsed",round(monotonic()-t0,2),flush=True)
    if ans:
        model=set(S.get_model())
        word=[next(t for t,x in enumerate(row) if x in model) for row in P]
        red=lambda i,j: word[j] in adj[word[i]]
        tri=sum(red(i,j) and red(i,k) and red(j,k) for i,j,k in combinations(range(N),3))
        dp={(i,j):1 for i,j in combinations(range(N),2) if not red(i,j)}
        for length in range(3,15):
            dp={(i,j):sum(dp.get((i,h) if length%2 else (h,j),0) for h in range(i+1,j))
                for i,j in dp}
        print("word","".join(map(str,word)),"triangles",tri,"left AP14",sum(dp.values()))
        assert tri==sum(dp.values())==0
        print("red upper adjacency, 1-based",[[j+1 for j in range(i+1,N) if red(i,j)] for i in range(N)])
    S.delete()

for w in ("12665526","12664536","11663646","11662656"):
    run(w)
```
