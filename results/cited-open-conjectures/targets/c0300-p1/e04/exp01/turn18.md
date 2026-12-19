```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
from time import monotonic

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog
from scipy.sparse import block_diag, csc_matrix, hstack

start = monotonic()

# Directly test the remaining consecutive-pentagon mixed cut against every
# rooted triangle-free cubic polyhedron of order 20 with its root removed.
# All these joins have 22 branch vertices. Measure how much room the right
# piece can leave simultaneously in the three exact extension inequalities.

def faces(R):
    done, fs = set(), []
    for u,row in enumerate(R):
        for v in row:
            if (u,v) in done:
                continue
            x,y = u,v
            f = []
            while (x,y) not in done:
                done.add((x,y))
                f.append((x,y))
                x,y = y,R[y][(R[y].index(x)+1)%3]
            assert (x,y)==(u,v)
            fs.append(f)
    assert len(fs)==2+len(R)//2
    return fs

def rootcode(R,u,v,sgn):
    ids=[-1]*len(R)
    order,anchor=[u],[v]
    ids[u]=0
    code=bytearray()
    for j,x in enumerate(order):
        pos=R[x].index(anchor[j])
        for k in range(3):
            y=R[x][(pos+sgn*k)%3]
            if ids[y]<0:
                ids[y]=len(order)
                order.append(y)
                anchor.append(x)
            code.append(ids[y])
    return bytes(code)

def canonical(R):
    fs=faces(R)
    length={e:len(f) for f in fs for e in f}
    sums=[sum(length[u,v] for v in R[u]) for u in range(len(R))]
    best=None
    roots=[]
    for u,row in enumerate(R):
        for v in row:
            a,b=length[u,v],length[v,u]
            for sign,x,y in ((1,a,b),(-1,b,a)):
                tag=x,y,sums[u]-a-b,sums[v]-a-b
                if best is None or tag<best:
                    best,roots=tag,[]
                if tag==best:
                    roots.append((u,v,sign))
    return min(rootcode(R,*r) for r in roots)

def expand(R,e,f):
    u,v=e
    x,y=f
    s,t=len(R),len(R)+1
    Q=[list(row) for row in R]
    for a,b,w in ((u,v,s),(v,u,s),(x,y,t),(y,x,t)):
        Q[a][R[a].index(b)]=w
    Q.extend(((u,t,v),(x,s,y)))
    return tuple(map(tuple,Q))

_,emb=nx.check_planarity(nx.complete_graph(4))
level=[tuple(tuple(emb.neighbors_cw_order(v)) for v in range(4))]
for n,expected in ((6,1),(8,2),(10,5),(12,14),(14,50),(16,233),(18,1249),(20,7595)):
    nxt={}
    for R in level:
        for f in faces(R):
            for e,h in combinations(f,2):
                Q=expand(R,e,h)
                key=canonical(Q)
                if key not in nxt:
                    nxt[key]=Q
    assert len(nxt)==expected
    level=list(nxt.values())
caps=[R for R in level if all(len(f)>3 for f in faces(R))
      and all(not (set(R[u]) & set(R[v])) for u in range(20) for v in R[u])]
print("cubic polyhedra order 20",len(level),"triangle-free",len(caps),
      "generation seconds",round(monotonic()-start,1),flush=True)

def sat83(G):
    def var(v,c):
        return 1+8*v+c
    with Solver(name="g4") as s:
        for v in G:
            for C in combinations(range(8),6):
                s.add_clause([var(v,c) for c in C])
        for u,v in G.edges:
            for c in range(8):
                s.add_clause([-var(u,c),-var(v,c)])
        u,v=next(iter(G.edges))
        for x,C in ((u,range(3)),(v,range(3,6))):
            for c in range(8):
                s.add_clause([var(x,c) if c in C else -var(x,c)])
        s.conf_budget(50000)
        if s.solve_limited() is not True:
            return False
        pos=set(k for k in s.get_model() if k>0)
        triples={v:set([c for c in range(8) if var(v,c) in pos][:3]) for v in G}
        assert all(len(q)==3 for q in triples.values())
        assert all(not triples[u]&triples[v] for u,v in G.edges)
        return True

def local(G,T):
    tb=sum(1<<v for v in T)
    cols=set()
    for C in nx.find_cliques(nx.complement(G)):
        I=sum(1<<v for v in C)
        top=I&tb
        sub=top
        while True:
            cols.add((I&~tb)|sub)
            if not sub:
                break
            sub=(sub-1)&top
    cols=sorted(cols)
    masks=np.array([sum(((I>>v)&1)<<i for i,v in enumerate(T)) for I in cols])
    vertices=sorted(G)
    inc=np.array([[I>>v&1 for I in cols] for v in vertices],dtype=int)
    return vertices,cols,masks,inc

def integer(xs):
    vals=[F(float(z)).limit_denominator(10**7) for z in xs]
    den=lcm(*(q.denominator for q in vals))
    return den,[q.numerator*(den//q.denominator) for q in vals]

def margin(G,T,data):
    vs,cols,m,inc=data
    rows=[vs.index(t) for t in T]
    interior=[i for i in range(len(vs)) if i not in rows]
    E=np.vstack((np.ones(len(cols),dtype=int),inc[rows]))
    B=np.vstack((-inc[interior],*((m & s)==s for s in (3,5,7)))).astype(int)
    d=np.array([8,3,3,3])
    b=np.array([-3]*len(interior)+[2,2,1])
    last=np.array([0]*len(interior)+[1,1,1])
    sol=linprog(np.r_[np.zeros(len(cols)),-1],A_eq=np.c_[E,np.zeros(len(d))],b_eq=d,
                A_ub=np.c_[B,last],b_ub=b,bounds=[(0,None)]*len(cols)+[(None,None)],
                method="highs-ds")
    assert sol.success,sol.message
    js=np.flatnonzero(sol.x[:-1]>0)
    den,w=integer(list(sol.x[js])+[sol.x[-1]])
    delta=w.pop()
    ww=np.array(w,dtype=object)
    assert min(w)>=0 and list(E[:,js]@ww)==[int(z)*den for z in d]
    assert all(v+int(a)*delta<=int(z)*den for v,a,z in zip(B[:,js]@ww,last,b))
    for j in js:
        assert all(not ((cols[j]>>u)&(cols[j]>>v)&1) for u,v in G.edges)
    yd,y=integer(-np.r_[sol.eqlin.marginals,sol.ineqlin.marginals])
    ye=np.array(y[:len(d)],dtype=object)
    yu=np.array(y[len(d):],dtype=object)
    assert min(yu)>=0 and yu@last==yd and min(ye@E+yu@B)>=0
    val=F(delta,den)
    assert F(int(ye@d+yu@b),yd)==val
    return val,den,[(cols[j],k) for j,k in zip(js,w) if k]

def counterexample(G,T,R):
    C=nx.cycle_graph(5)
    L=local(C,(1,0,2))
    pairs=[(s,t) for s in range(8) for t in range(8) if s&t==0]
    cou=csc_matrix((-np.ones(54),([r for s,t in pairs for r in (s,t+8)],
                                  np.repeat(range(27),2))),shape=(16,27))
    MM=[csc_matrix((np.ones(len(D[1])),(D[2],range(len(D[1])))),shape=(8,len(D[1])))
        for D in (L,R)]
    nv=len(L[1])+len(R[1])
    ub=hstack([-block_diag((L[3],R[3])),csc_matrix((len(G)+5,27))],format="csc")
    sol=linprog(np.r_[np.zeros(nv),np.ones(27)],A_ub=ub,b_ub=-np.ones(len(G)+5),
                A_eq=hstack([block_diag(MM),cou],format="csc"),b_eq=np.zeros(16),method="highs-ds")
    assert sol.success
    _,w=integer(-sol.ineqlin.marginals)
    div=gcd(*w)
    w=[k//div for k in w]
    A=[]
    for D,weights in ((L,w[:5]),(R,w[5:])):
        S=[None]*8
        for I,m in zip(D[1],D[2]):
            z=sum(k for v,k in zip(D[0],weights) if I>>v&1)
            S[m]=z if S[m] is None else max(S[m],z)
        A.append(S)
    opt=max(A[0][s]+A[1][t] for s,t in pairs if A[0][s] is not None and A[1][t] is not None)
    idx={v:5+i for i,v in enumerate(R[0])}
    J=nx.compose(C,nx.relabel_nodes(G,idx))
    J.add_edges_from((v,idx[t]) for v,t in zip((1,0,2),T))
    assert nx.check_planarity(J)[0] and max(dict(J.degree()).values())==3
    assert not any(nx.triangles(J).values()) and nx.number_of_selfloops(J)==0
    assert 8*opt<3*sum(w)
    print("COUNTEREXAMPLE edges",sorted(J.edges()),"weights",w,"mask maxima",A,
          "A,W,D",opt,sum(w),3*sum(w)-8*opt,flush=True)
    raise SystemExit

hist=Counter()
patterns=Counter()
example=None
processed=sat_skips=0
for R in caps:
    if monotonic()-start>257:
        break
    H=nx.Graph()
    H.add_nodes_from(range(20))
    H.add_edges_from((u,v) for u in H for v in R[u])
    assert nx.check_planarity(H)[0] and not any(nx.triangles(H).values())
    cap_colored=sat83(H)
    seen=set()
    for v in H:
        G=H.copy()
        G.remove_node(v)
        for a in R[v]:
            code=min(rootcode(R,v,a,sgn) for sgn in (-1,1))
            if code in seen:
                continue
            seen.add(code)
            if not cap_colored and not sat83(G):
                sat_skips+=1
                continue
            b,c=sorted(set(R[v])-{a})
            T=(a,b,c)
            assert all(G.degree(t)==2 for t in T) and not G.subgraph(T).number_of_edges()
            pattern=(sum(bool(set(G[a])&set(G[t])) for t in (b,c)),bool(set(G[b])&set(G[c])))
            data=local(G,T)
            val,den,sets0=margin(G,T,data)
            if val<0:
                counterexample(G,T,data)
            hist[val]+=1
            patterns[pattern,val]+=1
            rank=(val,len(sets0),den)
            if example is None or rank<example[0]:
                example=(rank,nx.to_graph6_bytes(H,header=False).strip().decode(),
                         v,T,pattern,sets0)
    processed+=1
print("processed caps",processed,"of",len(caps),"SAT uncertified rooted cases",sat_skips)
print("exact simultaneous margin histogram, in eighths",dict(sorted(hist.items())))
print("by (# close middle-end pairs, close end-end pair), margin",
      dict(sorted(patterns.items())))
print("worst example (rank=(margin,support size,den), cap graph6, removed vertex,"
      " neighbors=(middle,end,end), pattern, independent bitmasks with multiplicities/8den)",
      example,"elapsed",round(monotonic()-start,1))
```
