```python
import tempfile, pathlib, sys
work = pathlib.Path(tempfile.mkdtemp(prefix="squarecap_", dir=".")).resolve()
(work / "caps.py").write_text(r'''
import itertools as it, math
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix
from collections import deque

def edge(u,v): return tuple(sorted((u,v)))
R = {(0,1),(1,2),(2,3),(0,3)}
P = list(it.combinations(range(12),2))
pi = {e:i for i,e in enumerate(P)}
T = list(it.combinations(range(12),3))
def core(name):
    if name=="I":
        H=nx.icosahedral_graph()
        u,v=min(edge(*e) for e in H.edges())
        a,b=sorted(nx.common_neighbors(H,u,v))
        rim=[u,a,v,b]
        H.remove_edge(u,v)
    else:
        H=nx.Graph()
        H.add_nodes_from(sorted(edge(*e) for e in nx.cubical_graph().edges()))
        H.add_edges_from((a,b) for a,b in it.combinations(H.nodes(),2) if set(a)&set(b))
        S=next(S for S in it.combinations(sorted(H),4) if sorted(d for _,d in H.subgraph(S).degree())==[2]*4)
        u=min(S); a,b=sorted(H.subgraph(S)[u]); v=next(x for x in S if x not in (u,a,b))
        rim=[u,a,v,b]
    seq=rim+sorted(set(H)-set(rim))
    return sorted(edge(seq.index(u),seq.index(v)) for u,v in H.edges())
cores={n:core(n) for n in ("I","C")}
masks=np.array([i for i in range(4096) if all((i & ((1<<u)|(1<<v))) != ((1<<u)|(1<<v)) for u,v in R)])
V=np.array([(masks>>i)&1 for i in range(12)])
E=np.array([V[u]*V[v] for u,v in P])
A=np.vstack([np.ones(len(masks),int),V])
D=E[pi[0,2]]-E[pi[1,3]]
assert len(masks)==1792

# x_uv = half the length of the even route. Triangle inequalities and
# perimeter <=g on the completed metric guarantee all odd circuit inequalities.
B=[]; upper=[]
for a,b,c in T:
    inds=[pi[a,b],pi[a,c],pi[b,c]]
    for h in range(4):
        row=np.zeros(len(P),int)
        row[inds]=1 if h==3 else -1
        if h<3: row[inds[h]]=1
        B.append(row); upper.append(int(h==3))
B=csr_matrix(B); upper=np.array(upper)
def sample(n,k,seed,faceprob=1.0):
    edges=cores[n]; g=2*k+3; rng=np.random.default_rng(seed)
    lo=np.zeros(len(P)); hi=np.full(len(P),g/2)
    integ=np.zeros(len(P),int); cost=np.zeros(len(P))
    for e in edges:
        j=pi[e]; lo[j]=1; hi[j]=k+1; integ[j]=1; cost[j]=rng.normal()
        if e in R: lo[j]=hi[j]
    lb=np.full(len(upper),-np.inf)
    for i,(a,b,c) in enumerate(T):
        if all(e in edges for e in [(a,b),(a,c),(b,c)]) and rng.random()<faceprob:
            lb[4*i+3]=g
    res=milp(cost,integrality=integ,bounds=Bounds(lo,hi),
             constraints=LinearConstraint(B,lb,g*upper),
             options={"time_limit":5.0,"mip_rel_gap":0.0})
    if res.x is None: return None
    return {e:round(res.x[pi[e]]) for e in edges}

def lengths(k,x,mode="both"):
    g=2*k+3
    return {e:([1] if e in R else
               [2*s,g-2*s] if mode=="both" else
               [min(2*s,g-2*s)] if mode=="short" else [g-2*s])
            for e,s in x.items()}
def actual(routes,double):
    G=nx.Graph(); fresh=20 if double else 12
    for side in range(1+int(double)):
        def vertex(u): return u if side==0 else (u+1)%4 if u<4 else u+8
        for (u,v),ls in routes.items():
            for L in ls:
                assert L>=1
                path=[vertex(u),*range(fresh,fresh+L-1),vertex(v)]
                fresh+=L-1
                nx.add_path(G,path)
    assert nx.check_planarity(G)[0] and nx.number_of_selfloops(G)==0
    # Every cycle contains an original vertex; all other vertices lie on open ears.
    best=math.inf
    for root in range(20 if double else 12):
        dist={(root,0):0}; q=deque([(root,0)])
        while q:
            u,p=q.popleft(); d=dist[u,p]+1
            if d>=best: continue
            for v in G[u]:
                t=(v,1-p)
                if t in dist: continue
                if t==(root,1): best=d; break
                dist[t]=d; q.append(t)
    return len(G),G.number_of_edges(),best

def rows(k,routes):
    H=[]; b=[]
    for e,ls in routes.items():
        if e in R: continue
        for l in ls:
            if l%2:
                if l//2<k: H.append(E[pi[e]]); b.append(l//2)
            else:
                if l//2<k: H.append(-E[pi[e]]); b.append(l//2-k)
    return np.array(H,dtype=int).reshape(-1,len(masks)),np.array(b,int)

def ratvec(y):
    f=[Q(float(t)).limit_denominator(10**6) for t in y]
    den=math.lcm(*(t.denominator for t in f))
    vals=[int(t*den) for t in f]
    dtype=object if den.bit_length()+max([abs(v).bit_length() for v in vals]+[0])+15>61 else np.int64
    return np.array(vals,dtype=dtype),den

def opt(k,routes,sign):
    H,b=rows(k,routes); F=A; rhs=np.array([2*k+1]+[k]*12)
    c=sign*D
    def solve(): return linprog(c,A_ub=csr_matrix(H),b_ub=b,A_eq=csr_matrix(F),b_eq=rhs,method="highs-ds")
    r=solve(); relaxed=False
    if r.status==2:
        # Positive common additive slack proves the cap itself impossible.
        relaxed=True
        H=np.column_stack([H,-np.ones(len(b),int)])
        F=np.column_stack([A,np.zeros(len(rhs),int)])
        c=np.r_[np.zeros(len(masks),int),1]; r=solve()
    assert r.success,r.message
    idx=np.flatnonzero(r.x>1e-8)
    w,den=ratvec(r.x[idx])
    assert min(w)>=0 and np.array_equal(F[:,idx]@w,rhs*den) and np.all(H[:,idx]@w<=b*den)
    value=Q(int(c[idx]@w),den)
    lam,d=ratvec(np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    y=lam[:len(rhs)]; z=lam[len(rhs):]
    assert np.all(z<=0) and np.all(y@F+z@H<=d*c) and Q(int(y@rhs+z@b),d)==value
    if relaxed: assert value>0
    return ("infeasible" if relaxed else "ok"),value if relaxed else sign*value

def interval(k,routes):
    status,l=opt(k,routes,1)
    if status!="ok": return status,l
    return l,opt(k,routes,-1)[1]
''')
sys.path.insert(0,str(work))
import caps as c
from collections import Counter
print("MODULE",str(work),flush=True)
for n in ("I","C"):
    for k in (2,3,5,9):
        counts=Counter(); orders=set()
        for seed in range(5):
            x=c.sample(n,k,seed)
            if x is None:
                counts["no metric found"]+=1; continue
            routes=c.lengths(k,x)
            N,M,g=c.actual(routes,True)
            assert g==2*k+3
            ans=c.interval(k,routes)
            counts[str(tuple(map(str,ans)))]+=1; orders.add((N,M))
            if ans[0]=="infeasible" or not ans[0]<=0<=ans[1]:
                print("HIT",n,k,seed,sorted(x.items()),ans,flush=True)
        print(n,k,"all triangular perimeters tight; exact intervals",dict(counts),"double (n,m)",sorted(orders),flush=True)
```
