```python
import itertools as it
from collections import defaultdict, deque
from fractions import Fraction
from math import lcm, gcd
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from pysat.solvers import Solver

def control():
    G=nx.cycle_graph(4); fs=[]
    for i in range(2):
        w,x=i,i+2
        a,b,y,c,d,z=range(len(G),len(G)+6)
        G.add_nodes_from((a,b,y,c,d,z)); P={}
        for u,v,h in [(x,a,1),(x,b,1),(y,a,1),(y,b,1),(a,b,11),(y,c,1),
                      (y,d,1),(z,c,1),(z,d,1),(c,d,11),(z,w,7)]:
            p=[u,*range(len(G),len(G)+h-1),v]
            nx.add_path(G,p); P[u,v]=p; P[v,u]=p[::-1]
        for t in [(x,a,b),(y,b,a),(y,c,d),(z,d,c)]:
            fs.append(sum((P[u,v][:-1] for u,v in zip(t,t[1:]+t[:1])),[]))
        for h,j,mid in [(c,a,(w+1)%4),(d,b,(w-1)%4)]:
            t=[w,z,h,y,j,x]
            fs.append(sum((P[u,v][:-1] for u,v in zip(t,t[1:])),[])+[x,mid])
    return G,fs

def double(par):
    i,j,s,d=par
    H,fs=control()
    mp={v:fs[i][(s+d*t)%13] for t,v in enumerate(fs[j])}
    for v in H:
        if v not in mp: mp[v]=len(H)+len(mp)-13
    return nx.compose(H,nx.relabel_nodes(H,mp))

def lift(G,F):
    L=G.copy()
    for u,v in F:
        a=len(L); L.remove_edge(u,v); nx.add_path(L,[u,a,a+1,v])
    return L

def oddg(G):
    D=nx.Graph()
    for a,b in G.edges():
        D.add_edges_from([((a,0),(b,1)),((b,0),(a,1))])
    inf=2*len(G)+1
    m=min(nx.single_source_shortest_path_length(D,(v,0)).get((v,1),inf) for v in G)
    return None if m==inf else m

def cyclemap(G,h):
    seen=set(); paths=[]
    branch=sorted(v for v in G if G.degree(v)!=2)
    for u in branch:
        for v in G[u]:
            if (u,v) in seen: continue
            p=[u,v]
            while G.degree(p[-1])==2:
                p.append(next(x for x in G[p[-1]] if x!=p[-2]))
            for a,b in zip(p,p[1:]): seen.update([(a,b),(b,a)])
            paths.append(p)
    assert len(seen)==2*G.number_of_edges()
    ids={v:j*h+1 for j,v in enumerate(branch)}
    with Solver(name='g3') as S:
        for v in branch:
            B=range(ids[v],ids[v]+h); S.add_clause(list(B))
            for a,b in it.combinations(B,2): S.add_clause([-a,-b])
        S.add_clause([ids[max(branch,key=lambda v:G.degree(v))]])
        for p in paths:
            u,v,L=p[0],p[-1],len(p)-1
            allow=sorted({(2*j-L)%h for j in range(L+1)})
            for a in range(h):
                S.add_clause([-(ids[u]+a)]+[ids[v]+(a+d)%h for d in allow])
        if not S.solve(): return None
        model=set(S.get_model())
    m={v:next(i for i in range(h) if ids[v]+i in model) for v in branch}
    for p in paths:
        u,v,L=p[0],p[-1],len(p)-1
        j=next(j for j in range(L+1) if (m[u]+2*j-L)%h==m[v])
        for t,x in enumerate(p[1:-1],1): m[x]=(m[u]+2*min(j,t)-t)%h
    assert all((m[a]-m[b])%h in (1,h-1) for a,b in G.edges())
    return m

def elimination(G):
    g=G.copy(); bags=[]
    while g:
        v=min(g,key=lambda x:(g.degree(x),x))
        s=sorted(g[v]); bags.append([v]+s)
        g.add_edges_from(it.combinations(s,2)); g.remove_node(v)
    return bags

def price(G,w):
    bags=elimination(G); ix={b[0]:i for i,b in enumerate(bags)}
    pending=defaultdict(list)
    for i,b in enumerate(bags):
        pos={v:j for j,v in enumerate(b)}
        f=sum(1<<j for j,v in enumerate(b) if G.has_edge(b[0],v))
        val=[0]*(1<<len(b))
        for s,t in pending.pop(i,[]):
            proj=[pos[v] for v in s]
            for z in range(len(val)):
                val[z]+=t[sum(((z>>k)&1)<<j for j,k in enumerate(proj))]
        ans=[a if ((2*m)&f) else max(a,w[b[0]]+val[2*m+1])
             for m,a in enumerate(val[::2])]
        if len(b)>1: pending[min(ix[v] for v in b[1:])].append((b[1:],ans))
        else:
            assert i==len(bags)-1
            return ans[0]

def frac(G):
    bags=elimination(G); order={b[0]:i for i,b in enumerate(bags)}
    states=[]; starts=[]; N=0
    for b in bags:
        forbid=[(1<<i)|(1<<j) for i in range(len(b)) for j in range(i)
                if G.has_edge(b[i],b[j])]
        st=[z for z in range(1<<len(b)) if not any(z&f==f for f in forbid)]
        starts.append(N); states.append(st); N+=len(st)
    rows=[]; rhs=[]; demand=[]
    def add(expr,t): rows.append(expr); rhs.append(t)
    for i,b in enumerate(bags):
        base=starts[i]; st=states[i]; demand.append(len(rows))
        add([(base+j,1) for j,z in enumerate(st) if z&1]+[(N,-1)],0)
        if len(b)==1:
            add([(base+j,1) for j in range(len(st))],1); continue
        p=min(order[u] for u in b[1:]); assert p>i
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
    obj=np.zeros(N+1);obj[-1]=-1
    sol=linprog(obj,A_eq=M,b_eq=rhs,method="highs-ds",
                options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
    assert sol.success,sol.message
    primal=None
    for lim in (500,10000,1000000):
        xs=[Fraction(float(x)).limit_denominator(lim) for x in sol.x]
        den=lcm(*(x.denominator for x in xs))
        nums=[x.numerator*(den//x.denominator) for x in xs]
        if min(nums)>=0 and all(sum(d*nums[j] for j,d in row)==t*den for row,t in zip(rows,rhs)):
            primal=1/xs[-1],den; break
    dual=None
    for lim in (500,10000,1000000):
        ds=[Fraction(abs(float(sol.eqlin.marginals[j]))).limit_denominator(lim) for j in demand]
        den=lcm(*(x.denominator for x in ds)); w=[0]*len(G)
        for b,x in zip(bags,ds): w[b[0]]=x.numerator*(den//x.denominator)
        if not any(w): continue
        d=gcd(*w); w=[v//d for v in w]; A=price(G,w)
        dual=(Fraction(sum(w),A),w,A)
        if primal and dual[0]==primal[0]: break
    return primal,dual

samples=[
((3,1,2,-1),((1,67),(2,5),(4,6),(7,20),(29,73),(36,42),(39,52),(68,71),(69,70),(72,74),(91,97),(94,107))),
((3,3,2,1),((1,67),(2,4),(5,6),(6,8),(7,9),(36,42),(39,52),(70,73),(72,74),(91,97),(93,95),(94,96))),
((2,3,9,1),((0,3),(1,2),(4,10),(26,27),(28,74),(36,42),(39,52),(70,72),(71,92),(73,74),(91,93),(94,107))),
((0,3,7,1),((2,5),(3,36),(4,6),(7,20),(37,38),(39,52),(68,69),(70,71),(71,91),(72,75),(92,93),(94,107))),
((2,1,10,-1),((2,5),(3,36),(4,6),(6,8),(7,9),(37,38),(39,52),(68,69),(70,71),(72,75),(91,97),(94,107)))]
for par,F in samples:
    G=double(par); L=lift(G,F); R=G.copy(); R.remove_edges_from(F)
    assert nx.check_planarity(L)[0] and oddg(L)==15 and oddg(R)==35
    assert price(G,[1]*len(G))==56
    m=cyclemap(L,13)
    if m:
        masks=[sum(1<<((m[v]+2*i)%13) for i in range(6)) for v in G]
        # Graph iteration need not be vertex-number order.
        masks={v:sum(1<<((m[v]+2*i)%13) for i in range(6)) for v in G}
        common=[masks[a]&masks[b] for a,b in F]
        assert all(s.bit_count()<=1 for s in common)
        assert all(not(masks[a]&masks[b]) for a,b in R.edges())
        for z in range(1<<len(F)):
            out=masks.copy(); charge=defaultdict(int)
            for j,((a,b),s) in enumerate(zip(F,common)):
                u=b if z>>j&1 else a
                out[u]&=~s; charge[u]+=1
            assert all(not(out[a]&out[b]) for a,b in G.edges())
            assert all(out[v].bit_count()>=6-charge[v] for v in G)
        print(par,"C13 map; all 4096 charge orientations certified; active",sum(bool(s) for s in common),flush=True)
    else: print(par,"no C13 map",flush=True)
    ub,(lb,w,A)=frac(L)
    old=w[:len(G)]; C=sum(min(old[a],old[b]) for a,b in F)
    Ao=price(G,old); W=sum(old)
    print("verified expanded UB,den",ub,"LB,W,A",lb,sum(w),A,
          "projected old (W,A,C,margin)",(W,Ao,C,6*W-13*Ao-C),flush=True)
    if 6*W-13*Ao>C or 6*sum(w)>13*A: print("WEIGHTS",w,flush=True)
print("Jones q,lower m=5(n-2A),upper m=floor(5(n-2)/3),faces,min hit,max winning hit:")
for q in (5,6,7):
    n,A=3*q+2,q+1
    lo=5*(n-2*A); hi=5*(n-2)//3
    assert lo==hi
    f=lo-n+2
    print(q,lo,hi,f,(f+1)//2,2*n-5*A-1)
```
