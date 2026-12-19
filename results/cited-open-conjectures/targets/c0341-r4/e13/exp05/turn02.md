```python
import os, sys, ast
work="/tmp/odd-lift-sc3noc7r"
sys.path.insert(0,work)
src=r'''
from liftlab import *
from fractions import Fraction
from math import lcm, gcd
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from pysat.solvers import Solver

def cyclemap(G,h):
    ps=chains(G)
    vs=sorted({p[i] for p in ps for i in (0,-1)})
    ids={v:j*h+1 for j,v in enumerate(vs)}
    with Solver(name="g3") as sat:
        for v in vs:
            block=list(range(ids[v],ids[v]+h))
            sat.add_clause(block)
            for a,b in it.combinations(block,2): sat.add_clause([-a,-b])
        sat.add_clause([ids[max(vs,key=lambda v:G.degree(v))]])
        for p in ps:
            u,v,L=p[0],p[-1],len(p)-1
            allow={(2*j-L)%h for j in range(L+1)}
            for a in range(h):
                sat.add_clause([-(ids[u]+a)]+[ids[v]+(a+d)%h for d in sorted(allow)])
        if not sat.solve(): return None
        model=set(sat.get_model())
    m={v:next(i for i in range(h) if ids[v]+i in model) for v in vs}
    for p in ps:
        u,v,L=p[0],p[-1],len(p)-1
        j=next(j for j in range(L+1) if (m[u]+2*j-L)%h==m[v])
        for t,x in enumerate(p[1:-1],1):
            m[x]=(m[u]+2*min(j,t)-t)%h
    assert all((m[a]-m[b])%h in (1,h-1) for a,b in G.edges())
    return m

def orientations(G,F,m):
    masks=[sum(1<<((m[v]+2*i)%13) for i in range(6)) for v in range(len(G))]
    common=[masks[a]&masks[b] for a,b in F]
    assert all(s.bit_count()<=1 for s in common)
    assert all(not(masks[a]&masks[b]) for a,b in G.edges() if edge(a,b) not in F)
    # Choose the endpoint losing the common color independently for each hit.
    # Cache identical charged-color patterns when the intersection is empty.
    active=[(e,s) for e,s in zip(F,common) if s]
    worst=0
    for z in range(1<<len(active)):
        out=masks[:]; charge=defaultdict(int)
        for j,((a,b),s) in enumerate(active):
            u=(b if z>>j&1 else a)
            out[u]&=~s; charge[u]+=1
        assert all(not(out[a]&out[b]) for a,b in G.edges())
        assert all(out[v].bit_count()>=6-charge[v] for v in charge)
        worst=max(worst,sum(6-p.bit_count() for p in out))
    return len(active),1<<len(F),worst

def frac(G):
    # A distribution on independent sets is represented by consistent
    # distributions on elimination bags. The bag-intersection tree is exact.
    g=G.copy()
    bags=[]
    while g:
        v=min(g,key=lambda x:(g.degree(x),x))
        s=sorted(g[v]); bags.append([v]+s)
        g.add_edges_from(it.combinations(s,2)); g.remove_node(v)
    order={b[0]:i for i,b in enumerate(bags)}
    states=[]; starts=[]; N=0
    for b in bags:
        forbid=[(1<<i)|(1<<j) for i in range(len(b)) for j in range(i)
                if G.has_edge(b[i],b[j])]
        st=[z for z in range(1<<len(b)) if not any(z&f==f for f in forbid)]
        starts.append(N); states.append(st); N+=len(st)
    rows=[]; rhs=[]
    def add(expr,t):
        rows.append(expr); rhs.append(t)
    demand=[]
    for i,b in enumerate(bags):
        base=starts[i]; st=states[i]
        demand.append(len(rows))
        add([(base+j,1) for j,z in enumerate(st) if z&1]+[(N,-1)],0)
        if len(b)==1:
            add([(base+j,1) for j in range(len(st))],1)
            continue
        p=min(order[u] for u in b[1:])
        assert p>i
        proj=[bags[p].index(u) for u in b[1:]]
        groups=defaultdict(list)
        for j,z in enumerate(st): groups[z>>1].append((base+j,1))
        for j,z in enumerate(states[p]):
            a=sum(((z>>k)&1)<<r for r,k in enumerate(proj))
            groups[a].append((starts[p]+j,-1))
        for group in groups.values(): add(group,0)
    ri=[];ci=[];da=[]
    for i,row in enumerate(rows):
        for j,d in row: ri.append(i);ci.append(j);da.append(d)
    M=coo_matrix((da,(ri,ci)),shape=(len(rows),N+1)).tocsr()
    c=np.zeros(N+1);c[-1]=-1
    sol=linprog(c,A_eq=M,b_eq=rhs,method="highs-ds",
                options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
    assert sol.success,sol.message
    # A candidate denominator is only accepted after integer verification of
    # EVERY marginal equation and normalization, not merely the objective.
    primal=None
    for lim in (500,10000,1000000):
        xs=[Fraction(float(x)).limit_denominator(lim) for x in sol.x]
        den=lcm(*(x.denominator for x in xs))
        nums=[x.numerator*(den//x.denominator) for x in xs]
        if min(nums)>=0 and all(sum(d*nums[j] for j,d in row)==t*den for row,t in zip(rows,rhs)):
            primal=1/xs[-1],den
            break
    dual=None
    for lim in (500,10000,1000000):
        ds=[Fraction(abs(float(sol.eqlin.marginals[j]))).limit_denominator(lim) for j in demand]
        den=lcm(*(x.denominator for x in ds))
        w=[0]*len(G)
        for b,x in zip(bags,ds): w[b[0]]=x.numerator*(den//x.denominator)
        if not any(w): continue
        d=gcd(*w); w=[v//d for v in w]
        A=Price(G)(w)
        dual=(Fraction(sum(w),A),w,A)
        if primal and dual[0]==primal[0]: break
    return primal,dual,max(map(len,bags)),N

def prescribed(G,F,w,price=None):
    C=sum(min(w[a],w[b]) for a,b in F)
    A=(price or Price(G))(w)
    return sum(w),A,C,6*sum(w)-13*A-C
'''
with open(os.path.join(work,"liftcert.py"),"x") as f: f.write(src)
from liftcert import *
with open(os.path.join(work,"sample.txt")) as f: samples=ast.literal_eval(f.read())
for par,F in samples:
    G,fs=double(*par); L=lift(G,F)
    m=cyclemap(L,13)
    print("seed",par,"old orientation certificates (active,covered,worst total loss)",
          orientations(G,F,m) if m else "not mapped",flush=True)
    ub,lb,width,N=frac(L)
    r,w,A=lb
    old=w[:len(G)]
    print("expanded verified UB and bag denominator",ub,"verified LB",r,
          "uniform lower",Fraction(147,68),"bag size/states",width,N,
          "expanded dual (W,A)",(sum(w),A),"projected old (W,A,C,margin)",
          prescribed(G,F,old),flush=True)
```

