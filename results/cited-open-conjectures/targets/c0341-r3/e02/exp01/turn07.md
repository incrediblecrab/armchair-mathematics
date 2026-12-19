```python
import os
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools as it
import time
from fractions import Fraction as Q
from math import gcd, lcm
from functools import reduce
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix

# Search globally in all 30 lengths. Alternate exact unrestricted dual
# pricing with integer length optimization, restarting and perturbing to
# escape flat dual faces. This is a witness search, not an exhaustion.
start = time.monotonic()
rng = np.random.default_rng(795317)
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
L0 = np.array([2,4,3,1,5,7,7,1,1,5,1,1,7,5,3,4,4,7,1,5,1,1,1,5,3,5,1,1,1,3])
F = [5,7,8,10,11]
cycles = []
def dfs(s,path):
    for v in G[path[-1]]:
        if v==s and len(path)>=3 and path[1]<path[-1]:
            cycles.append(tuple(ix[tuple(sorted(e))] for e in zip(path,path[1:]+[s])))
        elif v>s and v not in path:
            dfs(s,path+[v])
for s in G:
    dfs(s,[s])
C = np.zeros((len(cycles),30),dtype=np.int16)
for i,c in enumerate(cycles):
    C[i,list(c)] = 1
short = C[C.sum(axis=1)<=7]
bits = (np.arange(4096)[:,None]>>np.arange(12))&1
S = 1-2*bits
B = np.column_stack([bits[:,u]^bits[:,v] for u,v in E])
reference_ids = [440,575,1174,1186,1214,1344,1456,1472,2368,2573,2575,2625,695,3400]
seed = np.unique(np.r_[0,reference_ids,rng.choice(4096,110,replace=False)])
domains = []
for f in range(32):
    P = L0%2
    P[F] ^= [(f>>j)&1 for j in range(5)]
    b = 2-P
    base_len = short@b
    use = (base_len%2==1)&(base_len<=7)
    a = short[use]
    g = (9-base_len[use])//2
    domains.append((P,b,B^P,a,g,LinearConstraint(csr_matrix(a),g,np.inf)))
recent = [[] for _ in domains]
def ints(v):
    fs = [Q(float(x)).limit_denominator(100000) for x in v]
    h = lcm(*(x.denominator for x in fs))
    return [int(h*x) for x in fs],h

def dot(A,v):
    # Prove the int64 accumulation cannot overflow before using it.
    return A@np.array(v,dtype=np.int64 if sum(map(abs,v))<2**62 else object)

def price(f,L):
    P,b,D,a,g,con = domains[f]
    assert np.array_equal(L%2,P) and np.all(a@((L-b)//2)>=g)
    cols = np.unique(np.concatenate([seed]+recent[f]))
    for j in range(60):
        r = linprog(-np.ones(len(cols)),A_eq=S[cols].T,b_eq=np.ones(12),
                    A_ub=D[cols].T,b_ub=L,method="highs-ds")
        if not r.success:
            raise RuntimeError(r.message)
        z,w = -r.eqlin.marginals,-r.ineqlin.marginals
        score = S@z+D@w
        viol = np.flatnonzero(score<1-1e-8)
        if not len(viol):
            ids = cols[r.x>1e-9]
            n,h = ints(r.x[r.x>1e-9])
            zw,_ = ints(np.r_[z,w])
            Z,W = zw[:12],zw[12:]
            assert min(n)>=0 and min(W)>=0
            assert np.all(dot(S[ids].T,n)==h) and all(v<=int(l)*h for v,l in zip(dot(D[ids].T,n),L))
            T = Q(sum(n),h)
            d = min(int(s)+int(e) for s,e in zip(dot(S,Z),dot(D,W)))
            U = sum(Z)+sum(int(l)*w for l,w in zip(L,W))
            assert d>0 and Q(U,d)==T
            recent[f] = (recent[f]+[ids])[-5:]
            return T,Z,W,ids,n,h
        add = np.r_[viol[np.argsort(score[viol])[:48]],
                    rng.choice(viol,min(24,len(viol)),replace=False)]
        cols = np.union1d(cols,add)
    raise RuntimeError("pricing did not converge")

def independent_certificate(L,Z,W):
    term = [2*z for z in Z]
    for (u,v),w in zip(E,W):
        term[u] += w
        term[v] += w
    term = [max(0,t) for t in term]
    internal = [2*w for w in W]
    scale = reduce(gcd,term+internal)
    term = [v//scale for v in term]
    internal = [v//scale for v in internal]
    total = sum(term)+sum((int(l)-1)*w for l,w in zip(L,internal))
    A = 0
    for m in bits.tolist():
        if any(l==1 and m[u] and m[v] for (u,v),l in zip(E,L)):
            continue
        val = sum(t*x for t,x in zip(term,m))
        for (u,v),l,w in zip(E,L,internal):
            if l==1:
                continue
            # For fixed endpoints the remaining allowed internals form one path.
            k = max(0,int(l)-1-m[u]-m[v])
            val += w*((k+1)//2)
        A = max(A,val)
    H = nx.Graph()
    H.add_nodes_from(G)
    for i,((u,v),l) in enumerate(zip(E,L)):
        nx.add_path(H,[u]+[(i,j) for j in range(1,int(l))]+[v])
    assert nx.check_planarity(H)[0]
    lift = nx.Graph()
    for u,v in H.edges():
        for p in (0,1):
            lift.add_edge((u,p),(v,1-p))
    og = min(nx.shortest_path_length(lift,(v,0),(v,1)) for v in H)
    lens = C@L
    assert og==min(lens[lens%2==1]) and og>=9
    return term,internal,total,A,og

initial = price(0,L0)
T,Z,W,ids,n,h = initial
cert = independent_certificate(L0,Z,W)
assert Q(cert[2],cert[3])==2*T/(T-1)
print("reference exact T",T,"chi",Q(cert[2],cert[3]),"terminal weights",cert[0],
      "per-internal weights",cert[1],"W,A,expanded odd girth",cert[2:],flush=True)

best = T
bestL = tuple(L0.tolist())
bank = [[] for _ in domains]
bank[0] = [(T,tuple(W),bestL)]
seen = {(0,bestL)}
mins = [None]*32
mins[0] = T
counts = Counter()
counts[0] = 1
ties = Counter()
support = set()
attempts = 0
timeouts = 0
while time.monotonic()-start<246:
    # Each epoch visits every released parity pattern once.
    for f0 in rng.permutation(32):
        f = int(f0)
        if time.monotonic()-start>=246:
            break
        P,b,D,a,g,con = domains[f]
        attempts += 1
        if rng.random()<0.20:
            guide = None
        else:
            src = bank[f] if bank[f] and rng.random()<0.65 else bank[int(rng.choice([i for i in range(32) if bank[i]]))]
            guide = src[int(rng.integers(len(src)))]
        noise = rng.exponential(1,size=30)+0.01
        if guide is None:
            cost = noise
        else:
            w = np.array(guide[1],dtype=float)
            w /= max(1,w.max())
            amp = float(rng.choice([0.0005,0.015,0.08,0.3,1.0]))
            # Bias alternately toward a new support and toward the difficult
            # length distribution; no edge length or dual weight is fixed.
            if rng.random()<0.5:
                noise *= np.array(guide[2])**-1.6
            cost = w+amp*noise
        r = milp(cost,integrality=np.ones(30),bounds=Bounds(np.zeros(30),np.where(P,3,2)),
                 constraints=con,options={"time_limit":0.30,"mip_rel_gap":0.0})
        if r.status==1:
            timeouts += 1
        if r.x is None:
            continue
        q = np.rint(r.x).astype(int)
        assert np.all((q>=0)&(q<=np.where(P,3,2))) and np.all(a@q>=g)
        L = b+2*q
        key = tuple(L.tolist())
        if (f,key) in seen:
            continue
        seen.add((f,key))
        t,Z,W,ids,n,h = price(f,L)
        counts[f] += 1
        mins[f] = t if mins[f] is None else min(mins[f],t)
        support.add(tuple(i for i,w in enumerate(W) if w))
        if t==best:
            ties[f] += 1
        if t<best:
            best,bestL = t,key
            cert = independent_certificate(L,Z,W)
            assert Q(cert[2],cert[3])==2*t/(t-1)
            print("NEW WORST pattern",f,"lengths",key,"T",str(t),"chi",str(2*t/(t-1)),
                  "masses",list(zip(map(int,ids),n)),"denominator",h,
                  "term/per-internal/W/A/odd-girth",cert,flush=True)
        item = (t,tuple(W),key)
        if all(z[1]!=item[1] for z in bank[f]):
            bank[f].append(item)
            bank[f].sort()
            if len(bank[f])>12:
                bank[f].pop(int(rng.integers(5,13)))
        if t<7:
            assert 3*cert[2]>7*cert[3]
            break
    if best<7:
        break
print("distinct exactly priced",sum(counts.values()),"length MILP attempts",attempts,
      "proposal timeouts",timeouts,"distinct repriced dual supports",len(support),
      "best T,chi",str(best),str(2*best/(best-1)),"lengths",bestL,flush=True)
print("pattern : number priced, exact minimum T",
      [(f,counts[f],str(mins[f])) for f in range(32)],flush=True)
```
