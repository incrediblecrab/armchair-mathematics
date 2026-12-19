```python
from itertools import combinations as cb
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
import gzip, time
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool

t0=time.monotonic()
cert=Path(mkdtemp(prefix="ap6-core-orders-",dir="."))
print("certificates",cert,flush=True)

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def adj(n,m):
    g=[0]*n
    for k,(i,j) in enumerate(cb(range(n),2)):
        if m>>k&1:
            g[i]|=1<<j
            g[j]|=1<<i
    return tuple(g)

def mask(g):
    return sum(1<<k for k,(i,j) in enumerate(cb(range(len(g)),2)) if g[i]>>j&1)

def nxg(g):
    G=nx.Graph()
    G.add_nodes_from(range(len(g)))
    G.add_edges_from((i,j) for i,j in cb(range(len(g)),2) if g[i]>>j&1)
    return G

def attach(T,J,W):
    n=len(T); A=(1<<n)-1
    g=list(T)+[r<<n for r in J]
    for j,w in enumerate(W):
        g[n+j]|=A^w
        for i in bits(A^w): g[i]|=1<<(n+j)
    return tuple(g)

def floor_red(n):
    return (n-4)*(n-5)//2 if n>=6 else 0

def direct(g,order,k):
    n=len(g); V=range(n)
    red={(i,j) for i,j in cb(V,2) if g[order[i]]>>order[j]&1}
    K=sum(all(p in red for p in cb(u,2)) for u in cb(V,k))
    A=sum(all(p not in red for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
          for a,b,c,d,e,f in cb(V,6))
    return len(red),K,A,sum(1<<d for d,p in enumerate(cb(V,2)) if p in red)

# For fixed colours let lt be a transitive tournament. These are the
# strict L,S,F tests on that order. Each auxiliary is used in the
# monotone direction, so the implications suffice: an AP forces a
# conflict; without an AP the true witness predicates give a model.
def ordercnf(g):
    n=len(g); V=range(n); P=IDPool()
    lt=[[0]*n for _ in V]; C=[]
    for i,j in cb(V,2):
        lt[i][j]=P.id(); lt[j][i]=-lt[i][j]
    for i,j,k in cb(V,3):
        C.extend([[-lt[i][j],-lt[j][k],lt[i][k]],
                  [lt[i][j],lt[j][k],-lt[i][k]]])
    for i,j in cb(V,2):
        if not (g[i]^g[j])&~((1<<i)|(1<<j)):
            C.append([lt[i][j]])
    N=[tuple(bits(((1<<n)-1)^g[i]^(1<<i))) for i in V]
    L={}; S={}
    for i in V:
        for j in N[i]:
            L[i,j]=P.id(); S[i,j]=P.id()
            for z in N[i]:
                if z!=j:
                    C.extend([[-lt[z][j],L[i,j]],
                              [-lt[i][z],-lt[z][j],S[i,j]]])
    for b in V:
        for e in N[b]:
            F=P.id()
            for f in N[b]:
                if f!=e: C.append([-lt[e][f],-L[f,b],F])
            for c in N[e]:
                if c!=b: C.append([-lt[b][e],-F,-lt[b][c],-S[c,e]])
    return P.top,C,lt

def ordertest(label,g,k,budget):
    nv,C,lt=ordercnf(g)
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(budget)
        ans=s.solve_limited()
        if ans is True:
            m=set(s.get_model())
            order=sorted(range(len(g)),key=lambda i:sum(lt[j][i] in m for j in range(len(g)) if j!=i))
            e,K,A,M=direct(g,order,k)
            assert K==A==0
            return "SAT",(e,hex(M),order)
        if ans is None:
            return "UNKNOWN",s.accum_stats()["conflicts"]
        proof=s.get_proof() or []
    if not proof or proof[-1].strip()!="0": proof=list(proof)+["0"]
    adds=0
    with Solver(name="g3",bootstrap_with=C) as v:
        for line in proof:
            if line.startswith("d "): continue
            c=list(map(int,line.split())); assert c.pop()==0
            ok,_=v.propagate(assumptions=[-x for x in c])
            assert not ok,(label,adds,line)
            v.add_clause(c); adds+=1
    cnftext="p cnf %d %d\n"%(nv,len(C))+"".join(" ".join(map(str,c))+" 0\n" for c in C)
    text="\n".join(proof)+"\n"
    for ext,data in [("cnf",cnftext),("drup",text)]:
        (cert/(label+"."+ext+".gz")).write_bytes(gzip.compress(data.encode(),mtime=0))
    return "UNSAT",(adds,sha256(text.encode()).hexdigest()[:16])

# Before using any 95-edge unordered core in a 210-edge extension,
# test whether the core itself admits an order. Reconstruct the 25
# d=12 classes directly: two exceptional J vertices split a 7-set,
# whose five-vertex complement in T must be independent in red.
T=adj(12,2428119340757182272); J=(2,1,0,0,0,0); full=4095
cores=[adj(18,0x5000cdfbdbcde3bff7f77f3bf8bc1ffc037bc1)]
reps=[]; counts=Counter()
for U in cb(range(12),5):
    u=sum(1<<i for i in U)
    if any(T[i]&u for i in U): continue
    for k in (2,3):
        for V in cb(bits(full^u),k):
            x=sum(1<<i for i in V); y=full^u^x
            if y.bit_count()==5 and not any(T[i]&y for i in bits(y)): continue
            g=attach(T,J,(x,y,0,0,0,0))
            Q=nxg(g)
            if any(nx.is_isomorphic(Q,R) for R in reps): continue
            reps.append(Q); cores.append(g); counts[k]+=1
print("regenerated d=12 cores",dict(counts),"total with d=11",len(cores),flush=True)
assert len(cores)==26

summary=Counter(); viable=[]
for i,g in enumerate(cores):
    ans,data=ordertest("core95_%02d"%i,g,30000)
    summary[ans]+=1
    if ans!="UNSAT": viable.append((i,hex(mask(g)),ans,data))
    print("95-core",i,ans,data,flush=True)
print("95-core order census",dict(summary),"remaining",[(i,m,s) for i,m,s,_ in viable],flush=True)

# The logged 25-vertex near miss was tested at its given order; check
# every order of its fixed unordered graph, not just reinsertions.
M=0xac6ddbb66dfbbdb7b696ffefbedf15bfaf9a25f3ffefbbfdf77af9ff7ffba07f3d0c
g=adj(25,(M<<24)|0xffddc0)
print("near-miss red maximum degree",max(r.bit_count() for r in g),flush=True)
print("near-miss all orders",ordertest("near_miss",g,5,60000),flush=True)

# Census all degree-18 outer profiles at the remaining edge counts.
# Record non-saturated profiles too: reducing an unblocked red edge
# from a 211-edge witness need not leave a red-maximal 210-edge graph.
@lru_cache(None)
def comps(t,n):
    if n==1: return ((t,),)
    return tuple((i,)+u for i in range(t+1) for u in comps(t-i,n-1))

profiles={e:[] for e in (210,211,212,213)}
for H in nx.graph_atlas_g():
    if len(H)!=6: continue
    H=nx.convert_node_labels_to_integers(H)
    g=tuple(sum(1<<j for j in H[i]) for i in range(6))
    deg=tuple(r.bit_count() for r in g); h=sum(deg)//2
    checks=[]; req=[]
    for t in range(1,64):
        U=tuple(bits(t)); k=len(U)
        eh=sum((g[i]&t).bit_count() for i in U)//2
        if eh<floor_red(k+1): break
        checks.append((U,18*k+eh-max(floor_red(18+k),floor_red(19+k)-18)))
        if 2*eh!=k*(k-1): continue
        if k>=5: break
        common=sum((g[j]&t)==t for j in range(6))
        req.append((U,18+common-(0,18,12,5,0)[k]))
    else:
        autos=[tuple(p[i] for i in range(6)) for p in
              nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter()]
        redpairs=list(H.edges())
        for e,ps in profiles.items():
            for a in range(91,96):
                slack=126+a-h-e
                if slack<0: continue
                for z in comps(slack,6):
                    w=tuple(x+y for x,y in zip(deg,z))
                    if any(sum(w[i] for i in U)<b for U,b in req): continue
                    if any(sum(w[i] for i in U)>a+b for U,b in checks): continue
                    if any(tuple(w[i] for i in p)<w for p in autos): continue
                    zero=all(deg[i] or not w[i] for i in range(6))
                    lower=max((18-w[i]-w[j] for i,j in redpairs),default=0)
                    ps.append((a,mask(g),w,zero,lower))
for e,ps in sorted(profiles.items(),reverse=True):
    print("outer",e,"all profiles",len(ps),"isolate-compatible",sum(p[3] for p in ps),
          "(a, guaranteed common red side in A):",sorted(Counter((a,b) for a,_,_,_,b in ps).items()),
          flush=True)
    if e==210:
        print("210 isolate-compatible by (a,common side)",
              sorted(Counter((a,b) for a,_,_,sat,b in ps if sat).items()),flush=True)
print("elapsed",round(time.monotonic()-t0,2),flush=True)
```
