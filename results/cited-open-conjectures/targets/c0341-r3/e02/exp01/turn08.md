```python
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k] = "1"

import itertools as it
import time
from fractions import Fraction as Q
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Exact Hamming balls: the changed edges need not share a face, a vertex,
# or a parity. Search for the worst ratio, not just a (7:3)-coloring.
start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
L0 = np.array([2,4,3,1,5,7,7,1,1,5,1,1,7,5,3,4,4,7,1,5,1,1,1,5,3,5,1,1,1,3])
cycles = []
def dfs(s,path):
    for v in G[path[-1]]:
        if v==s and len(path)>=3 and path[1]<path[-1]:
            cycles.append(tuple(ix[tuple(sorted(e))] for e in zip(path,path[1:]+[s])))
        elif len(path)<7 and v>s and v not in path:
            dfs(s,path+[v])
for s in G:
    dfs(s,[s])
C = np.zeros((len(cycles),30),dtype=np.int16)
for i,c in enumerate(cycles):
    C[i,list(c)] = 1
C0 = C @ L0
assert all(l>=9 or l%2==0 for l in C0)
bits = (np.arange(4096)[:,None]>>np.arange(12))&1
S = 1-2*bits
B = np.column_stack([bits[:,u]^bits[:,v] for u,v in E])
Sf = S.astype(float)
goal = Q(15,2)
best = tuple(map(int,L0))
old = {440:1,575:3,1174:1,1186:1,1214:2,1344:1,1456:2,1472:2,
       2368:3,2573:1,2575:2,2625:3,695:4,3400:4}
rng = np.random.default_rng(864209)
seed = np.unique(np.r_[0,list(old),rng.choice(4096,96,replace=False)])
recent = []
good = [[0]*8 for _ in E]
laws = calls = 0

def ints(a):
    f = [Q(float(v)).limit_denominator(1000000) for v in a]
    h = lcm(*(x.denominator for x in f))
    return [int(h*x) for x in f],h

def dot(A,v):
    return A@np.array(v,dtype=np.int64 if sum(map(abs,v))<2**62 else object)

def save(L,ids,n,h):
    global laws
    assert min(n)>=0 and h>0 and all(dot(S[ids].T,n)==h)
    t = Q(sum(n),h)
    assert t>=goal
    b = [Q(int(x),h) for x in dot(B[ids].T,n)]
    assert all((t-v if l%2 else v)<=int(l) for v,l in zip(b,L))
    # Mix with the empty mask down to exactly goal, preserving Sx=1.
    f = (goal-1)/(t-1)
    bit = 1<<laws
    for e,v in enumerate(b):
        even,odd = f*v,1+f*(t-1-v)
        for l in range(1,8):
            if (odd if l%2 else even)<=l:
                good[e][l] |= bit
    laws += 1
save(L0,list(old),list(old.values()),4)

def expanded(L,Z,W):
    term = [2*z for z in Z]
    for (u,v),w in zip(E,W):
        term[u] += w
        term[v] += w
    term = [max(0,z) for z in term]
    internal = [2*w for w in W]
    total = sum(term)+sum((int(l)-1)*w for l,w in zip(L,internal))
    A = 0
    for b in bits.tolist():
        if any(l==1 and b[u] and b[v] for (u,v),l in zip(E,L)):
            continue
        val = sum(t*x for t,x in zip(term,b))
        for (u,v),l,w in zip(E,L,internal):
            val += w*((max(0,int(l)-1-b[u]-b[v])+1)//2)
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
    assert og>=9
    return term,internal,total,A,og

def price(L):
    global calls,goal,best,recent
    D = B^(L%2)
    Df = D.astype(float)
    cols = np.unique(np.concatenate([seed]+recent))
    while True:
        r = linprog(-np.ones(len(cols)),A_eq=Sf[cols].T,b_eq=np.ones(12),
                    A_ub=Df[cols].T,b_ub=L,method="highs-ds")
        calls += 1
        assert r.success,r.message
        z,w = -r.eqlin.marginals,-r.ineqlin.marginals
        score = Sf@z+Df@w
        viol = np.flatnonzero(score<1-1e-8)
        if -r.fun>=float(goal)-1e-8 or not len(viol):
            ids = cols[r.x>1e-9]
            n,h = ints(r.x[r.x>1e-9])
            t = Q(sum(n),h)
            if t>=goal or not len(viol):
                if t<goal:
                    zw,_ = ints(np.r_[z,w])
                    Z,W = zw[:12],zw[12:]
                    assert min(W)>=0
                    d = min(int(s)+int(e) for s,e in zip(dot(S,Z),dot(D,W)))
                    assert d>0 and Q(sum(Z)+sum(int(l)*w for l,w in zip(L,W)),d)==t
                    cert = expanded(L,Z,W)
                    assert Q(cert[2],cert[3])==2*t/(t-1)
                    goal,best = t,tuple(map(int,L))
                    print("NEW EXACT WORST",best,"T",str(goal),"masses",list(zip(map(int,ids),n)),
                          "denominator",h,"terminal/internal/W/A/odd-girth",cert,flush=True)
                save(L,ids,n,h)
                recent = (recent+[ids])[-6:]
                return
        assert len(viol)
        cols = np.union1d(cols,np.r_[viol[np.argsort(score[viol])[:40]],
                                     rng.choice(viol,min(24,len(viol)),replace=False)])

z0 = [0,-1,-1,0,-1,-1,-2,-1,-1,-1,-1,-2]
w0 = [2*int(e in (5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29)) for e in range(30)]
d0 = min(dot(S,z0)+dot(B^(L0%2),w0))
assert Q(int(sum(z0)+L0@w0),int(d0))==goal

def sweep(radius):
    # Every length 8 or 10 can be shortened to 6 and 9 to 7 without
    # creating an odd cycle below 9 (a core cycle has at least 3 edges).
    # Subdividing back by pairs preserves every fractional upper bound.
    r = radius
    shape = (7,)*r
    grid = np.indices(shape,dtype=np.int16)+1
    subsum = [np.zeros(shape,dtype=np.int16)]
    for j in range(1,1<<r):
        bit = j&-j
        subsum.append(subsum[j^bit]+grid[bit.bit_length()-1])
    parity = np.arange(1<<r,dtype=np.int16)
    sizes = np.array([int(j).bit_count() for j in parity])
    pow2 = 1<<np.arange(r,dtype=np.int16)
    cut = []
    for i in range(r):
        a,b = [slice(None)]*r,[slice(None)]*r
        a[i],b[i] = slice(2,None),slice(None,-2)
        cut.append((tuple(a),tuple(b)))
    subsets = list(it.combinations(range(30),r))
    order = rng.permutation(len(subsets))
    front = checked = solve = eligible = 0
    for index in order:
        if time.monotonic()-start>252 or goal<7:
            break
        F = subsets[index]
        # Minimum fixed outside length for each used subset and parity.
        cf = C[:,F]
        js = cf.T.T @ pow2
        fixed = C0-cf@L0[list(F)]
        mins = np.full(2<<r,100,dtype=np.int16)
        np.minimum.at(mins,2*js+(fixed%2),fixed)
        ok = np.ones(shape,dtype=bool)
        for key in np.flatnonzero(mins+np.repeat(sizes,2)<=7):
            a = subsum[key//2]+mins[key]
            ok &= (a>=9)|((a%2)==0)
        minimal = ok.copy()
        for dst,src in cut:
            minimal[dst] &= ~ok[src]
        eligible += int(ok.sum())
        coords = np.argwhere(minimal)+1
        front += len(coords)
        common = (1<<laws)-1
        for e,l in enumerate(L0):
            if e not in F:
                common &= good[e][l]
        for ls in coords.tolist():
            mask = common
            for e,l in zip(F,ls):
                mask &= good[e][l]
                if not mask:
                    break
            if mask:
                continue
            L = L0.copy()
            L[list(F)] = ls
            price(L)
            newbit = 1<<(laws-1)
            assert all(newbit & good[e][l] for e,l in enumerate(L))
            common |= newbit
            solve += 1
            if goal<7:
                break
        checked += 1
        if checked%5000==0:
            print("progress",r,checked,"/",len(subsets),"laws",laws,"T",str(goal),flush=True)
    full = checked==len(subsets) and goal>=7
    print("radius",r,"COMPLETE" if full else "PARTIAL","supports",checked,"/",len(subsets),
          "eligible capped support-indexed",eligible,"minimal support-indexed",front,
          "new exact laws",solve,"worst observed T",str(goal),"seconds",round(time.monotonic()-start,2),flush=True)
    return full

for r in (2,3,4,5):
    if not sweep(r):
        break
print("exact laws",laws,"LP calls",calls,"chi of worst witness",str(2*goal/(goal-1)),
      "lengths",best,flush=True)
```
