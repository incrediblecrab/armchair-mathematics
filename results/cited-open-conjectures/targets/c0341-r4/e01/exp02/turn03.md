```python
import itertools as it, math, random, time
from collections import Counter, deque
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

def edge(u,v): return tuple(sorted((u,v)))
rim={(0,1),(1,2),(2,3),(0,3)}
def core(n):
    if n=="I":
        H=nx.icosahedral_graph()
        u,v=min(edge(*e) for e in H.edges())
        a,b=sorted(nx.common_neighbors(H,u,v))
        H.remove_edge(u,v)
    else:
        H=nx.line_graph(nx.cubical_graph())
        H=nx.relabel_nodes(H,{e:edge(*e) for e in H})
        S=next(S for S in it.combinations(sorted(H),4)
               if sorted(d for _,d in H.subgraph(S).degree())==[2]*4)
        u=min(S); a,b=sorted(H.subgraph(S)[u]); v=next(x for x in S if x not in (u,a,b))
    seq=[u,a,v,b]+sorted(set(H)-{u,a,v,b})
    return sorted(edge(seq.index(i),seq.index(j)) for i,j in H.edges())
cores={n:core(n) for n in ("I","C")}
m=np.array([i for i in range(4096) if all(not ((i>>u)&(i>>v)&1) for u,v in rim)])
assert len(m)==1792
V=np.array([(m>>i)&1 for i in range(12)])
E={(u,v):V[u]*V[v] for u,v in it.combinations(range(12),2)}
A=np.vstack([np.ones(len(m),int),V])
D=E[0,2]-E[1,3]

def draw(n,k,seed,style):
    rng=random.Random(seed); g=2*k+3
    d=np.full((24,24),1000000,dtype=int); np.fill_diagonal(d,0)
    def path(u,v,w):
        for p in (0,1):
            i,j=2*u+p,2*v+(p^(w%2))
            t=d[:,i,None]+w+d[None,j,:]
            np.minimum(d,np.minimum(t,t.T),out=d)
    x={}
    for u,v in sorted(rim):
        path(u,v,1); x[u,v]=k+1
    es=[e for e in cores[n] if e not in rim]; rng.shuffle(es)
    if style>=3:
        es.sort(key=lambda e:(not bool(set(e)&{0,2}),bool(set(e)&{1,3})))
    for u,v in es:
        lo=max(1,(g-int(d[2*u,2*v+1])+1)//2)
        hi=min(k+1,int(d[2*u,2*v])//2)
        assert lo<=hi
        if style%3==0: s=rng.randint(lo,hi)
        elif style%3==1: s=rng.choice([lo,hi])
        else: s=max(lo,min(hi,round(rng.gauss(g/3,g/10))))
        x[u,v]=s
        path(u,v,2*s); path(u,v,g-2*s)
    return x

def expanded(routes,double):
    q=20 if double else 12; G=[[] for _ in range(q)]
    def join(u,v): G[u].append(v); G[v].append(u)
    for side in range(1+int(double)):
        def f(u): return u if not side else (u+1)%4 if u<4 else u+8
        for (u,v),ls in routes.items():
            if side and (u,v) in rim: continue
            for L in ls:
                prev=f(u)
                for _ in range(L-1):
                    h=len(G); G.append([]); join(prev,h); prev=h
                join(prev,f(v))
    # A shortest odd cycle meets a junction; BFS is on the expanded, unweighted graph.
    best=math.inf
    for root in range(q):
        dist=[-1]*(2*len(G)); dist[2*root]=0; todo=deque([2*root])
        while todo:
            i=todo.popleft(); nd=dist[i]+1
            if nd>=best: break
            for v in G[i//2]:
                j=2*v+1-i%2
                if j==2*root+1: best=nd; break
                if dist[j]<0: dist[j]=nd; todo.append(j)
    return len(G),sum(map(len,G))//2,best

for n,es in cores.items():
    sk=nx.Graph(); sk.add_edges_from(es)
    def twist(u): return (u+1)%4 if u<4 else u+8
    sk.add_edges_from((twist(u),twist(v)) for u,v in es)
    assert nx.check_planarity(sk)[0]
    print(n,"core edges",es,flush=True)

def integers(vec):
    vv=[Q(float(t)).limit_denominator(10**6) for t in vec]
    den=math.lcm(*(t.denominator for t in vv))
    return np.array([int(t*den) for t in vv],dtype=object),den

def interval(k,routes):
    use=np.ones(len(m),bool); H=[]; b=[]
    for e,ls in routes.items():
        for l in ls:
            if l==1: use &= E[e]==0
            elif l%2 and l//2<k: H.append(E[e]); b.append(l//2)
            elif not l%2 and l//2<k: H.append(-E[e]); b.append(l//2-k)
    F=A[:,use]; H=np.array(H,int).reshape(-1,len(m))[:,use]
    rhs=np.array([2*k+1]+[k]*12); b=np.array(b,int); obj=D[use]
    ff,hh=csr_matrix(F),csr_matrix(H)
    def solve(c,ff,hh):
        return linprog(c,A_eq=ff,b_eq=rhs,A_ub=hh,b_ub=b,method="highs-ds")
    out=[]
    for sign in (1,-1):
        c=sign*obj; r=solve(c,ff,hh); relaxed=False
        if r.status==2:
            relaxed=True
            F=np.column_stack([F,np.zeros(len(rhs),int)])
            H=np.column_stack([H,-np.ones(len(b),int)])
            c=np.r_[np.zeros(len(obj),int),1]
            r=solve(c,csr_matrix(F),csr_matrix(H))
        assert r.success,r.message
        idx=np.flatnonzero(r.x>1e-9); w,den=integers(r.x[idx])
        assert min(w)>=0 and np.array_equal(F[:,idx]@w,rhs.astype(object)*den)
        assert np.all(H[:,idx]@w<=b.astype(object)*den)
        val=Q(int(c[idx]@w),den)
        # |D|<=1 follows from the unit rim. Other optima require an exact LP dual.
        if relaxed or val!=-1:
            yz,d=integers(np.r_[r.eqlin.marginals,r.ineqlin.marginals])
            y,z=yz[:13],yz[13:]
            assert np.all(z<=0) and np.all(y@F+z@H<=d*c.astype(object))
            assert Q(int(y@rhs+z@b),d)==val
        if relaxed:
            assert val>0
            return ("infeasible",val)
        out.append(sign*val)
    return tuple(out)

start=time.monotonic(); counts=Counter(); singles=Counter(); distinct=set(); unusual=[]
cases=it.product(range(20),range(6),(2,4,8,15),("I","C"))
for rep,style,k,n in cases:
    if time.monotonic()-start>235: break
    seed=100000*rep+1000*k+10*style+int(n=="I")
    x=draw(n,k,seed,style); g=2*k+3
    routes={e:([1] if e in rim else [2*s,g-2*s]) for e,s in x.items()}
    N,M,og=expanded(routes,True); assert og==g
    ans=interval(k,routes); key=tuple(map(str,ans))
    counts[n,k,key]+=1
    distinct.add((n,k,tuple(x[e] for e in cores[n])))
    if key!=("-1","1") and len(unusual)<5:
        unusual.append((n,k,style,seed,N,M,og,key,tuple(x[e] for e in cores[n])))
    if ans[0]=="infeasible" or not ans[0]<=0<=ans[1]:
        print("HIT double",n,k,N,M,og,sorted(routes.items()),key,flush=True); break
    if n=="I" and rep<2 and style in (0,1,3):
        single={e:[min(ls)] for e,ls in routes.items()}
        single[0,2]=[2,2*k+1]
        nn,mm,gg=expanded(single,False); assert gg==g
        aa=interval(k,single); singles[k,tuple(map(str,aa))]+=1
        if aa[0]=="infeasible":
            print("HIT restored",k,nn,mm,gg,sorted(single.items()),aa,flush=True); break
print("distinct labelled doubles",len(distinct),"counts",sorted(counts.items()))
print("first nonmaximal",unusual)
print("restored single-route I counts",sorted(singles.items()))
```
