```python
import os
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools
from fractions import Fraction
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ei = {e:i for i,e in enumerate(E)}
L0 = np.array([2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1])
L0[[2,5,6,12,14,15,17,24,29]] += 2
P = L0 % 2
cycles = []
def dfs(s, path, seen):
    for v in G[path[-1]]:
        if v == s and len(path) >= 3 and path[1] < path[-1]:
            cycles.append(tuple(ei[tuple(sorted((a,b)))] for a,b in zip(path, path[1:]+[s])))
        elif v > s and not (seen >> v & 1):
            dfs(s, path+[v], seen | (1 << v))
for s in sorted(G):
    dfs(s, [s], 1 << s)

bits = ((np.arange(4096)[:,None] >> np.arange(12)) & 1).astype(int)
S = 1 - 2*bits
B = np.column_stack([bits[:,u] ^ bits[:,v] for u,v in E])
D0 = B ^ P
z0 = np.array([0,-1,-1,0,-1,-1,-2,-1,-1,-1,-1,-2])
w0 = np.zeros(30, dtype=int)
w0[[5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29]] = 2
mass = np.zeros(4096, dtype=int)
for m,n in {440:1,575:3,1174:1,1186:1,1214:2,1344:1,1456:2,1472:2,
            2368:3,2573:1,2575:2,2625:3,695:4,3400:4}.items():
    mass[m] = n
assert np.all(mass @ S == 4) and np.all(mass @ D0 <= 4*L0)
dmin = int((S @ z0 + D0 @ w0).min())
T = Fraction(int(mass.sum()),4)
assert dmin*T == int(z0.sum() + L0 @ w0)
def og(L):
    lens = [sum(int(L[e]) for e in c) for c in cycles]
    return min((a for a in lens if a%2), default=float("inf"))
print("base lengths", L0.tolist(), "core cycles", len(cycles), "odd girth", og(L0),
      "min mask score", dmin, "T", T, "chi_f", 2*T/(T-1), flush=True)

def certificate(L, z, w):
    D = B ^ (L%2)
    for den in (100, 10000, 1000000):
        zz = [Fraction(float(t)).limit_denominator(den) for t in z]
        ww = [max(Fraction(0),Fraction(float(t)).limit_denominator(den)) for t in w]
        h = lcm(*(x.denominator for x in zz+ww))
        Z = [int(x*h) for x in zz]
        W = [int(x*h) for x in ww]
        score = S @ np.array(Z,dtype=object) + D @ np.array(W,dtype=object)
        gap = 7*min(score) - sum(Z) - sum(int(l)*w for l,w in zip(L,W))
        if gap <= 0:
            continue
        terminal = [2*x for x in Z]
        for (u,v),w in zip(E,W):
            terminal[u] += w
            terminal[v] += w
        terminal = list(map(lambda x:max(0,x),terminal))
        internal = [2*x for x in W]
        total = sum(terminal) + sum((int(l)-1)*w for l,w in zip(L,internal))
        A = 0
        for m,b in enumerate(bits):
            if any(l==1 and b[u] and b[v] for (u,v),l in zip(E,L)):
                continue
            a = sum(t*int(x) for t,x in zip(terminal,b))
            for e,((u,v),l) in enumerate(zip(E,L)):
                n = (int(l)-int(b[u])-int(b[v])-int(D[m,e]))//2
                a += n*internal[e]
            A = max(A,a)
        H = nx.Graph()
        H.add_nodes_from(G.nodes())
        for e,((u,v),l) in enumerate(zip(E,L)):
            nx.add_path(H,[u]+[(e,j) for j in range(1,int(l))]+[v])
        # A shortest odd closed walk is a shortest odd cycle.
        lift = nx.Graph()
        for u,v in H.edges():
            for p in (0,1):
                lift.add_edge((u,p),(v,1-p))
        expanded_og = min(nx.shortest_path_length(lift,(v,0),(v,1)) for v in H)
        assert expanded_og == og(L) >= 9 and nx.check_planarity(H)[0] and 3*total > 7*A
        print("EXACT HIT", L.tolist(), "terminal weights", terminal, "weight per internal vertex",
              internal, "W,A", total,A, "odd girth",expanded_og, flush=True)
        return True
    return False

def run(free, seconds):
    free = set(free)
    opts = [[l for l in range(1,11) if e in free or l%2 == P[e]] for e in range(30)]
    pairs = [(e,l) for e in range(30) for l in opts[e]]
    n = len(pairs)
    y = {el:i for i,el in enumerate(pairs)}
    w = {el:n+i for i,el in enumerate(pairs)}
    ep = sorted({(e,l%2) for e,l in pairs})
    a = {key:2*n+i for i,key in enumerate(ep)}
    off = 2*n+len(ep)
    zp = np.arange(off,off+12); zn = zp+12
    cost = off+24; delta = cost+1; N = delta+1
    lo = np.zeros(N); hi = np.ones(N); hi[cost]=10; hi[delta]=8
    integ = np.zeros(N); integ[:n]=1
    rr=[]; cc=[]; vv=[]; lb=[]; ub=[]
    def row(terms, lower=-np.inf, upper=np.inf):
        r=len(lb)
        for i,v in terms:
            if v:
                rr.append(r); cc.append(i); vv.append(v)
        lb.append(lower); ub.append(upper)
    for e in range(30):
        row([(y[e,l],1) for l in opts[e]],1,1)
    for el in pairs:
        row([(w[el],1),(y[el],-1)],upper=0)
    for e,p in ep:
        row([(a[e,p],1)]+[(w[e,l],-1) for l in opts[e] if l%2==p],0,0)
    row([(cost,1)]+[(w[e,l],-l) for e,l in pairs],0,0)
    row([(i,1) for i in list(zp)+list(zn)+list(a.values())], upper=1)
    ng=0
    for C in cycles:
        if len(C)>7:
            continue
        F=[e for e in C if e in free]
        for px in itertools.product((0,1),repeat=len(F)):
            pf=dict(zip(F,px))
            pp=[pf.get(e,int(P[e])) for e in C]
            if sum(pp)%2!=1 or sum(2-p for p in pp)>7:
                continue
            row([(y[e,l],l+(9-len(C))*int(e in free and l%2!=p))
                 for e,p in zip(C,pp) for l in opts[e]],lower=9)
            ng+=1
    for m in range(4096):
        coeff=7*S[m]-1
        row(list(zip(zp,coeff))+list(zip(zn,-coeff))+
            [(a[e,p],7*(int(B[m,e])^p)) for e,p in ep]+[(cost,-1),(delta,-1)],lower=0)
    A=coo_matrix((vv,(rr,cc)),shape=(len(lb),N)).tocsc()
    c=np.zeros(N); c[delta]=-1
    print("search free parity edges",sorted(free),"odd-cycle rows",ng,"MILP size",A.shape,flush=True)
    res=milp(c,integrality=integ,bounds=Bounds(lo,hi),constraints=LinearConstraint(A,lb,ub),
             options={"time_limit":seconds,"mip_rel_gap":0.0})
    bound=getattr(res,"mip_dual_bound",None)
    print("status",res.status,res.message,"incumbent delta",None if res.fun is None else -res.fun,
          "numerical upper bound",None if bound is None else -bound,flush=True)
    if res.x is not None and res.x[delta]>1e-8:
        x=res.x
        L=np.array([max(opts[e],key=lambda l:x[y[e,l]]) for e in range(30)])
        print("positive incumbent exact verification", certificate(L,x[zp]-x[zn],
              [x[w[e,l]] for e,l in enumerate(L)]),flush=True)

run([],40)
faces=[c for c in cycles if len(c)==3 and 5 in c]
assert len(faces)==2
run(set(faces[0]) | set(faces[1]),40)
```
