```python
from functools import cache
from itertools import combinations_with_replacement
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import ITotalizer

# Project the global problem onto t consecutive sectors. For the alpha
# constraint restore every external edge; for cycle constraints ignore every
# external edge. Both changes relax the same global decision problem.
def v(r,i): return 9*r+i%9
E=[]; owner=[]
for i in range(9):
    u,m,p,q=[v(r,i) for r in range(4)]
    w,b,c=v(0,i+1),v(2,i+1),v(3,i+1)
    for x,y in [(u,m),(u,p),(u,q),(m,p),(m,q),(p,36),(q,37),
                (p,b),(q,c),(m,w),(m,b),(m,c)]:
        E.append(tuple(sorted((x,y))))
        owner.append(i)
assert len(set(E))==108
eid={e:j for j,e in enumerate(E)}
ALL=(1<<38)-1
A=[0]*38
def bits(b):
    while b:
        x=b&-b
        yield x.bit_length()-1
        b-=x
for x,y in E:
    A[x]|=1<<y
    A[y]|=1<<x
@cache
def hm(m):
    if not m: return 0
    u=min(bits(m),key=lambda j:(A[j]&m).bit_count())
    return 1+max(hm(m&~(A[j]|1<<j)) for j in bits((A[u]&m)|1<<u))
assert hm(ALL)==13
C=[]
def dfs(path,b):
    u=path[-1]
    if len(path) in (3,5,7) and path[1]<u and A[u]>>path[0]&1:
        C.append(tuple(eid[min(i,j),max(i,j)]
                       for i,j in zip(path,path[1:]+path[:1])))
    if len(path)<7:
        for i in bits(A[u]&~b&(-2<<path[0])):
            dfs(path+[i],b|1<<i)
for i in range(38): dfs([i],1<<i)
assert len(C)==2412

def makecuts(n):
    inner=set(range(n))
    port=sorted({i for j in inner for i in E[j]})
    outside=ALL^sum(1<<i for i in port)
    fixed=[0]*38
    for j,(u,w) in enumerate(E):
        if j not in inner:
            fixed[u]|=1<<w
            fixed[w]|=1<<u
    incident=[[] for i in port]
    for j in inner:
        u,w=E[j]
        incident[port.index(w)].append((1<<u,1<<j))
    cuts={}
    # U = exactly the selected vertices among the ports. All interactions
    # with nonports are fixed; optimize their extension in the host exactly.
    def rec(k,U,avail,F):
        if k==len(port):
            val=U.bit_count()+hm(avail)-1
            if val>=13:
                cuts[F]=max(cuts.get(F,0),min(16,val))
            return
        rec(k+1,U,avail,F)
        u=port[k]
        if not fixed[u]&U:
            f=F
            for b,e in incident[k]:
                if U&b: f|=e
            rec(k+1,U|1<<u,avail&~A[u],f)
    rec(0,0,outside,0)
    assert 0 not in cuts
    return cuts

def solve_tile(t,a,cuts,duration):
    n=12*t
    pool=IDPool(start_from=n+1)
    R=113-7*a
    maxb=t*R//9  # some t-window of every global solution meets this budget
    s=Solver(name="cadical195")
    # Keep only minimal clauses when convenient. Removing a clause here is
    # sound only if an already present clause subsumes it.
    small={}
    added=0
    for f,level in sorted(cuts.items(),key=lambda z:z[0].bit_count()):
        if level<a: continue
        if any(f&g==g for g in small): continue
        s.add_clause([1+j for j in bits(f)])
        added+=1
        if len(small)<350: small[f]=1
    L={}
    ts=[]
    for j in range(n):
        prev=0
        for h in range(3):
            if h>=maxb:
                L[j,h]=j+1
                continue
            z,x=pool.id(),pool.id()
            ts.append(x)
            for cl in [[-x,j+1],[-z,j+1],[-z,-x],[-(j+1),x,z]]:
                s.add_clause(cl)
            if prev: s.add_clause([-x,prev])
            prev=x
            L[j,h]=z
    for c in C:
        if max(c)>=n: continue
        b=(7-len(c))//2
        if maxb<=b:
            s.add_clause([-1-j for j in c])
        else:
            for z in combinations_with_replacement(range(len(c)),b):
                s.add_clause([-L[j,z.count(i)] for i,j in enumerate(c)])
    tot=None
    if ts:
        tot=ITotalizer(lits=ts,ubound=maxb,top_id=pool.top)
        s.append_formula(tot.cnf.clauses)
    start=monotonic()
    lo,hi=0,maxb+1
    while lo<hi:
        # First establish whether even the averaged budget is impossible.
        mid=maxb if (lo,hi)==(0,maxb+1) else (lo+hi)//2
        ass=[-tot.rhs[mid]] if tot else []
        r=None
        while r is None and monotonic()-start<duration:
            s.conf_budget(3000)
            r=s.solve_limited(assumptions=ass)
        if r is None: break
        if r:
            M=set(s.get_model())
            cost=sum(x in M for x in ts)
            assert cost<=mid
            hi=min(hi,cost)
        else:
            lo=mid+1
    print("window,alpha,averaged budget,exact local minimum or interval,clauses:",
          t,a,maxb,(">"+str(maxb) if lo>maxb else
                    str(lo) if lo==hi else f"[{lo},{hi if hi<=maxb else 'unknown'}]"),
          added,flush=True)
    s.delete()
    if tot: tot.delete()

for t in (2,3,4):
    cuts=makecuts(12*t)
    print("window",t,"distinct projected IS constraints",len(cuts),flush=True)
    for a in (13,14,15,16): solve_tile(t,a,cuts,15)
```
