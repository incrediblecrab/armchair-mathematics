```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time
from fractions import Fraction as Q
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Find the exact worst fractional ratio in the adjacent-face neighborhoods,
# not just feasibility at 7. Use primal laws to cover multiple profiles,
# but reprice all 4096 masks for every claimed optimal dual.
start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
L0 = (2,4,3,1,5,7,7,1,1,5,1,1,7,5,3,4,4,7,1,5,1,1,1,5,3,5,1,1,1,3)
cycles = []
def dfs(s,path):
    for v in G[path[-1]]:
        if v==s and len(path)>=3 and path[1]<path[-1]:
            cycles.append(tuple(ix[tuple(sorted(e))] for e in zip(path,path[1:]+[s])))
        elif len(path)<7 and v>s and v not in path:
            dfs(s,path+[v])
for s in G:
    dfs(s,[s])
faces = [c for c in cycles if len(c)==3]
shape = (10,)*5
grid = np.indices(shape,dtype=np.int16)+1
subsum = [np.zeros(shape,dtype=np.int16)]
for j in range(1,32):
    b = j & -j
    subsum.append(subsum[j^b]+grid[b.bit_length()-1])

profiles = {L0}
eligible = frontier = 0
for shared in range(30):
    F = sorted(set.union(*(set(c) for c in faces if shared in c)))
    where = {e:i for i,e in enumerate(F)}
    mins = {}
    for c in cycles:
        j = sum(1<<where[e] for e in c if e in where)
        d = sum(L0[e] for e in c if e not in where)
        if d+j.bit_count()<=7:
            mins[j,d%2] = min(d,mins.get((j,d%2),100))
    ok = np.ones(shape,dtype=bool)
    for (j,p),d in mins.items():
        a = subsum[j]+d
        ok &= (a>=9) | ((a&1)==0)
    minimal = ok.copy()
    for i in range(5):
        d = [slice(None)]*5
        s = d.copy()
        d[i],s[i] = slice(2,None),slice(None,-2)
        minimal[tuple(d)] &= ~ok[tuple(s)]
    for coords in np.argwhere(minimal):
        L = list(L0)
        for e,a in zip(F,coords):
            L[e] = int(a)+1
        profiles.add(tuple(L))
    eligible += int(ok.sum())
    frontier += int(minimal.sum())

Ls = np.array(sorted(profiles,key=lambda l:(sum(l),l)),dtype=int)
Ps = Ls%2
masks = np.arange(4096)
bits = (masks[:,None]>>np.arange(12))&1
S = 1-2*bits
B = np.column_stack([bits[:,u]^bits[:,v] for u,v in E])
covered = np.zeros(len(Ls),dtype=bool)
goal = Q(15,2)
best = L0
base_mass = {440:1,575:3,1174:1,1186:1,1214:2,1344:1,1456:2,1472:2,
             2368:3,2573:1,2575:2,2625:3,695:4,3400:4}
z0 = [0,-1,-1,0,-1,-1,-2,-1,-1,-1,-1,-2]
w0 = [2*int(e in (5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29)) for e in range(30)]
def exact_dual(L,Z,W):
    assert min(W)>=0
    score = S@np.array(Z,dtype=object)+(B^(np.array(L)%2))@np.array(W,dtype=object)
    d = int(min(score))
    if d<=0:
        return None
    return Q(sum(Z)+sum(int(l)*w for l,w in zip(L,W)),d)

assert exact_dual(L0,z0,w0)==goal
def check_law(L,ids,n,h):
    n = np.asarray(n,dtype=object)
    assert h>0 and min(n)>=0 and all(S[ids].T@n==h)
    total = sum(n)
    bdist = B[ids].T@n
    assert all((total-b if l%2 else b)<=int(l)*h for l,b in zip(L,bdist))
    return Q(total,h),bdist

laws = 0
def cover(L,ids,n,h):
    global laws
    t,bdist = check_law(L,ids,n,h)
    assert t>=goal
    # Mix with the single empty mask at T=1 to reach exactly goal.
    f = (goal-1)/(t-1)
    def ceil(a):
        return -(-a.numerator//a.denominator)
    even = np.array([ceil(f*Q(v,h)) for v in bdist])
    odd = np.array([ceil(1+f*(t-1-Q(v,h))) for v in bdist])
    covered[:] |= np.all(Ls>=np.where(Ps,odd,even),axis=1)
    laws += 1

cover(L0,list(base_mass),list(base_mass.values()),4)
rng = np.random.default_rng(20261204)
seed = np.unique(np.r_[0,list(base_mass),rng.choice(4096,96,replace=False)])
recent = []
lp_calls = 0
def integers(values):
    f = [Q(float(v)).limit_denominator(1000000) for v in values]
    h = lcm(*(v.denominator for v in f))
    return [int(h*v) for v in f],h

def solve(L):
    global lp_calls
    D = B^(L%2)
    cols = np.unique(np.concatenate([seed]+recent))
    while True:
        r = linprog(-np.ones(len(cols)),A_eq=S[cols].T,b_eq=np.ones(12),
                    A_ub=D[cols].T,b_ub=L,method="highs-ds")
        lp_calls += 1
        if not r.success:
            raise RuntimeError(r.message)
        z,w = -r.eqlin.marginals,-r.ineqlin.marginals
        score = S@z+D@w
        viol = np.flatnonzero(score<1-1e-8)
        if -r.fun>=float(goal)-1e-8 or not len(viol):
            sel = r.x>1e-9
            ids = cols[sel]
            n,h = integers(r.x[sel])
            t,_ = check_law(L,ids,n,h)
            if t>=goal:
                return ids,n,h,t,None
            if not len(viol):
                zw,_ = integers(np.r_[z,w])
                Z,W = zw[:12],zw[12:]
                assert exact_dual(L,Z,W)==t
                return ids,n,h,t,(Z,W)
        add = np.r_[viol[np.argsort(score[viol])[:36]],
                    rng.choice(viol,min(24,len(viol)),replace=False)]
        new = np.union1d(cols,add)
        assert len(new)>len(cols)
        cols = new

def expanded_certificate(L,Z,W):
    H = nx.Graph()
    H.add_nodes_from(G.nodes())
    term = [2*z for z in Z]
    for e,((u,v),l) in enumerate(zip(E,L)):
        nx.add_path(H,[u]+[(e,j) for j in range(1,int(l))]+[v])
        term[u] += W[e]
        term[v] += W[e]
    term = [max(0,t) for t in term]
    internal = [2*w for w in W]
    weightsum = sum(term)+sum((int(l)-1)*w for l,w in zip(L,internal))
    A = 0
    # Independent path DP, including direct edges and forbidden endpoints.
    for b in bits:
        if any(l==1 and b[u] and b[v] for (u,v),l in zip(E,L)):
            continue
        a = sum(t*int(x) for t,x in zip(term,b))
        for (u,v),l,w in zip(E,L,internal):
            if l==1:
                continue
            no,yes = (0,None) if not b[u] else (None,0)
            for _ in range(int(l)-1):
                no,yes = max(t for t in (no,yes) if t is not None),None if no is None else no+w
            a += no if b[v] else max(t for t in (no,yes) if t is not None)
        A = max(A,a)
    lift = nx.Graph()
    for u,v in H.edges():
        for p in (0,1):
            lift.add_edge((u,p),(v,1-p))
    og = min(nx.shortest_path_length(lift,(u,0),(u,1)) for u in H)
    assert nx.check_planarity(H)[0] and og>=9
    return term,internal,weightsum,A,og

print("eligible patch-indexed",eligible,"minimal patch-indexed",frontier,
      "distinct minimal profiles plus reference",len(Ls),
      "covered by base law alone",int(covered.sum()),flush=True)
steps = 0
while not covered.all() and time.monotonic()-start<250:
    i = int(np.flatnonzero(~covered)[0])
    L = Ls[i]
    ids,n,h,t,dual = solve(L)
    if t<goal:
        goal,best = t,tuple(map(int,L))
        Z,W = dual
        cert = expanded_certificate(L,Z,W)
        print("NEW EXACT WORST",best,"T",str(t),"chi",str(2*t/(t-1)),
              "mask masses",list(zip(map(int,ids),n)),"denominator",h,
              "Z,W",Z,W,"terminal/internal/total/A/odd-girth",cert,flush=True)
        if t<7:
            assert 3*cert[2]>7*cert[3]
            break
    cover(L,ids,n,h)
    assert covered[i]
    recent = (recent+[ids])[-8:]
    steps += 1
    if steps%100==0:
        print("pricing progress",steps,int(covered.sum()),"/",len(Ls),"worst T",goal,flush=True)

print("COMPLETE" if covered.all() else "PARTIAL","covered",int(covered.sum()),"/",len(Ls),
      "exact laws",laws,"restricted LP calls",lp_calls,"worst certified example T",str(goal),
      "chi",str(2*goal/(goal-1)),"lengths",best,"seconds",round(time.monotonic()-start,2))
```
