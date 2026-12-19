```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import time, math, random, collections
from fractions import Fraction as F
import numpy as np
import networkx as nx
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix

# Adversarial length optimization: a dual certificate remains valid under
# any vertex switching if its vertex multipliers are switched along with it.
# Optimize each interaction-sensitive dual over all 4096 switches, independent
# lengths on its support, and 3 <= k <= 64. Re-solve at the new profile.
t0 = time.monotonic()
rng = random.Random(331798)
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
u,v = np.array(E).T
aut = np.array([[ix[tuple(sorted((f[a],f[b])))] for a,b in E]
                for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()])
cycles = []
def dfs(s,path,used):
    a = path[-1]
    for b in G[a]:
        if b==s and len(path)>=3 and path[1]<a:
            cycles.append([ix[tuple(sorted(e))] for e in zip(path,path[1:]+[s])])
        elif b>s and not (used>>b & 1):
            dfs(s,path+[b],used | (1<<b))
for s in G:
    dfs(s,[s],1<<s)
C = np.zeros((len(cycles),30),dtype=np.int16)
for i,c in enumerate(cycles):
    C[i,c]=1
at = [np.flatnonzero(C[:,e]) for e in range(30)]
M = ((np.arange(4096)[None,:] >> np.arange(12)[:,None]) & 1).astype(np.int8)
S = 1-2*M
xor = M[u]^M[v]
O = M[u]*M[v]
anti = [next(b for b,d in nx.single_source_shortest_path_length(G,a).items() if d==3)
        for a in range(12)]
antiedge = [ix[tuple(sorted((anti[a],anti[b])))] for a,b in E]
dist = nx.single_source_shortest_path_length(G,0)
layers = [tuple(sorted((dist[a],dist[b]))) for a,b in E]

def tighten(k,L,style):
    L = L.copy()
    p = L%2
    sums = C@L
    odd = sums%2==1
    if not odd.any(): return
    g = 2*k+3
    assert min(sums[odd])>=g
    floors = [2-p]
    if style%3:
        mid = np.array([rng.randint(1,max(2,g*2//3)) if style%3==1 else (g+2)//3
                        for _ in E])
        floors.insert(0,mid+((p-mid)%2))
    order = list(range(30))
    for lo in floors:
        rng.shuffle(order)
        for e in order:
            delta = int(L[e]-lo[e])
            if delta<=0: continue
            j = at[e]
            jo = j[odd[j]]
            if len(jo): delta=min(delta,int(sums[jo].min())-g)
            if delta:
                L[e]-=delta
                sums[j]-=delta
    assert min(sums[odd])>=g and min(L)>=1
    return L,int(sums.min()),int(sums[odd].min())

def rational(xs):
    fs = [F(float(x)).limit_denominator(10**7) for x in xs]
    d = math.lcm(*(x.denominator for x in fs))
    return np.array([x.numerator*(d//x.denominator) for x in fs],dtype=object),d

def exact(L,og):
    # max total palette mass T, surplus normalized to one, so chi=2T/(T-1).
    # D_e indicates failure to realize the edge parity in a single mask.
    p = L%2
    D = xor ^ p[:,None]
    allowed = np.flatnonzero(~np.any(O[L==1],axis=0))
    n = len(allowed)
    r = linprog(-np.ones(n),A_eq=S[:,allowed],b_eq=np.ones(12),
                A_ub=D[:,allowed],b_ub=L,bounds=(0,None),method="highs-ds")
    assert r.success,r.message
    idx = np.flatnonzero(r.x>1e-10)
    x,d = rational(r.x[idx])
    ids = allowed[idx]
    assert min(x)>=0 and np.all(S[:,ids]@x==d) and np.all(D[:,ids]@x<=L.astype(object)*d)
    T = F(sum(x),d)
    y,h = rational(-np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    z,w = y[:12],y[12:]
    assert min(w)>=0 and np.all(z@S[:,allowed]+w@D[:,allowed]>=h)
    assert F(sum(z)+w@L,h)==T<=og
    if T==og: return T,None
    # Compute a low-weight unrestricted dual at the certified optimum. If
    # reconstruction fails, exactly extend the reduced dual on unit edges.
    A = np.vstack((S,D)).T
    cost = np.r_[np.zeros(12),np.ones(30)]
    rr = linprog(cost,A_ub=-A,b_ub=-np.ones(4096),A_eq=[np.r_[np.ones(12),L]],
                 b_eq=[float(T)],bounds=[(None,None)]*12+[(0,None)]*30,method="highs-ds")
    good = False
    if rr.success:
        q,j = rational(rr.x)
        good = min(q[12:])>=0 and F(sum(q[:12])+q[12:]@L,j)==T and np.all(A@q>=j)
    if not good:
        q = y.copy()*2
        j = h*2
        for e in np.flatnonzero(L==1):
            bad = O[e]!=0
            deficit = j-min((A[bad]@q))
            if deficit>0:
                add = (int(deficit)+3)//4
                q[u[e]]-=add
                q[v[e]]-=add
                q[12+e]+=2*add
        assert min(q[12:])>=0 and np.all(A@q>=j) and F(sum(q[:12])+q[12:]@L,j)==T
    return T,(q,j,ids,x,d)

def optimize_switches(p,q,h,klo,khi):
    z,w = q[:12],q[12:]
    I = np.flatnonzero(w)
    n = len(I)
    # Variables [k, switch[12], lengths[n], half-length auxiliaries[n]].
    N = 13+2*n
    lo = np.zeros(N)
    hi = np.full(N,np.inf)
    lo[0],hi[0] = klo,khi
    hi[1:13]=1
    lo[13:13+n]=1
    hi[13:13+n]=2*khi+1
    hi[13+n:]=khi+1
    obj = np.zeros(N)
    obj[0]=-2*h
    obj[1:13]=np.asarray(-2*z,dtype=float)
    obj[13:13+n]=np.asarray(w[I],dtype=float)
    eq = np.zeros((n,N))
    cap = np.zeros((n,N))
    for i,e in enumerate(I):
        eq[i,13+i]=1
        eq[i,13+n+i]=-2
        eq[i,1+u[e]]=-1
        eq[i,1+v[e]]=1
        cap[i,0]=-2
        cap[i,13+i]=1
    # Every odd cycle using a zero-price edge can be made eligible by
    # initially giving that edge its parity cap.
    active = np.ones(30,dtype=np.int16)
    active[I]=0
    use = ((C@p)%2==1) & (C@active==0)
    cc = C[use][:,I]
    rows = np.zeros((len(cc),N))
    rows[:,0]=-2
    rows[:,13:13+n]=cc
    cons = [LinearConstraint(csr_matrix(eq),p[I],p[I]),LinearConstraint(csr_matrix(cap),-np.inf,1),
            LinearConstraint(csr_matrix(rows),3,np.inf)]
    integer = np.ones(N)
    integer[13:13+n]=0
    r = milp(obj,integrality=integer,bounds=Bounds(lo,hi),constraints=cons,
             options={"time_limit":1.8,"mip_rel_gap":0.0})
    if r.x is None: return
    X = np.rint(r.x).astype(int)
    k = X[0]
    sw = X[1:13]
    pp = p^sw[u]^sw[v]
    L = 2*k+pp
    L[I]=X[13:13+n]
    if min(L)<1 or np.any(L>2*k+pp) or np.any(L%2!=pp): return
    sums = C@L
    if not np.any(sums%2) or min(sums[sums%2==1])<2*k+3: return
    switched = np.r_[(1-2*sw)*z,w]
    upper = F(sum(switched[:12])+w@L,h)
    assert np.all(switched[:12]@S+w@(xor ^ pp[:,None])>=h)
    return k,L,upper,switched,h

baseL = np.array([2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1])
agenda = [(2,baseL,0,"seed")]
seen,dual_seen=set(),set()
stats = collections.Counter()
best = None
best_adv = None
for t in range(8000):
    if time.monotonic()-t0>249: break
    if agenda:
        k,L,style,origin = agenda.pop()
    else:
        k = rng.choice([2,3,3,4,5,7,10,19,40])
        kind = rng.randrange(6)
        p = np.array([rng.randrange(2) for _ in E])
        if kind==1: p[:]=1
        if kind==2: p[:]=0; p[rng.sample(range(30),rng.randint(1,5))]=1
        if kind==3: p=p[np.minimum(np.arange(30),antiedge)]
        if kind==4:
            g = {l:rng.randrange(2) for l in set(layers)}
            p = np.array([g[l] for l in layers])
        if kind==5:
            p = baseL%2
            for e in rng.sample(range(30),rng.randrange(5)): p[e]^=1
        if rng.randrange(4):
            sw=np.array([rng.randrange(2) for _ in range(12)])
            p ^= sw[u]^sw[v]
        L=2*k+p
        style=rng.randrange(3)
        origin="fresh"
    obj=tighten(k,L,style)
    if obj is None: continue
    L,girth,og=obj
    key=(k,min(map(bytes,L.astype(np.uint8)[aut])))
    if key in seen: continue
    seen.add(key)
    T,cert=exact(L,og)
    stats["certified_"+origin]+=1
    gap=T-(2*k+1)
    if k>=3 and (best is None or gap<best[0]):
        best=(gap,k,T,girth,og,L.tolist())
        print("best T-(2k+1), k,T,girth,og,L",best,flush=True)
    if cert is None: continue
    q,h,ids,x,d=cert
    stats["noncycle_"+origin]+=1
    if gap<0:
        print("COUNTEREXAMPLE",k,L.tolist(),"odd girth",og,"T",T,"chi",2*T/(T-1),
              "dual z,w,h",q.tolist(),h,"primal",list(zip(ids.tolist(),x.tolist())),d,flush=True)
        break
    fp=(tuple(L%2),tuple(F(a,h) for a in q))
    if fp in dual_seen: continue
    dual_seen.add(fp)
    stats["switch_MILPs"]+=1
    opt=optimize_switches(L%2,q,h,3,64)
    if opt is None: continue
    kk,LL,U,qq,hh=opt
    stats["switch_exact_upper"]+=1
    advgap=U-(2*kk+1)
    if best_adv is None or advgap<best_adv[0]:
        best_adv=(advgap,kk,U,LL.tolist(),qq.tolist(),hh)
        print("best switch-optimized verified dual gap",best_adv,flush=True)
    if advgap<0:
        sums=C@LL
        print("COUNTEREXAMPLE by exact dual alone",best_adv,"odd girth",min(sums[sums%2==1]),flush=True)
        break
    if origin!="descent" or advgap<gap:
        for i in range(2):
            agenda.append((kk,LL,rng.randrange(3),"descent"))
print("certified search counts",dict(stats),"best exact optimum",best,"best exact dual gap",best_adv,flush=True)
```
