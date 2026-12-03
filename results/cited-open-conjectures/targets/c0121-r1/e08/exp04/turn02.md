```python
from itertools import product
from functools import cache
from collections import defaultdict, Counter
from fractions import Fraction
from math import comb, gcd, lcm, prod
from time import monotonic
import numpy as np
import sympy as sp
from scipy.optimize import linprog

start = monotonic()
T = ((0,3),(3,6),(6,9),(0,9),(0,6),(0,2),(3,5),(6,8),(9,11))
arcs = ((1,4),(4,7),(1,7),(7,10),(1,10),(1,3),(4,6),(7,9),(0,10))
mult = (1,1,4,1,2,1,1,1,1)
alpha = [(q,-1,-3,2,3,-8,-3,-5,-3) for q in (-3,-2,-1)]
zero = (0,)*9
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def pack(e): return sum(int(a) << (12*i) for i,a in enumerate(e))

@cache
def arc(a,b):
    if b-a in (1,11): return {zero:1}
    if (a,b) in T:
        return {tuple(int(t==(a,b)) for t in T):1}
    j,(u,v) = next((j,t) for j,t in enumerate(T)
                   if a<t[0]<b<t[1] or t[0]<a<t[1]<b)
    i,k,l,h = sorted((a,b,u,v))
    out = Counter()
    for A,B in [((i,k),(l,h)),((i,h),(k,l))]:
        for x,c in arc(*A).items():
            for y,d in arc(*B).items():
                out[tuple(x[t]+y[t]-(t==j) for t in range(9))] += c*d
    return dict(out)

P = [arc(*ab) for ab in arcs]
V = [np.array(sorted(p),dtype=np.int64) for p in P]
assert all(set(p.values())=={1} for p in P)
def primitive(vec):
    den = lcm(*(v.denominator for v in vec))
    w = tuple(int(v*den) for v in vec)
    g = gcd(*w) or 1
    return tuple(i//g for i in w)

# Only Q exponents in one of these three affine subspaces can be queried.
ker = sp.Matrix(np.vstack([v-v[0] for v in V[:3]]).tolist()).nullspace()
normals = [primitive([Fraction(a) for a in b]) for b in ker]
def proj(e): return tuple(dot(w,e) for w in normals)
def plus(x,y): return tuple(a+b for a,b in zip(x,y))
targetproj = set(map(proj,alpha))
ids = [i for i in (5,6,7,8,3,4,0,1,2) for _ in range(mult[i])]
groups = []
for i in ids:
    G = defaultdict(list)
    for e,c in P[i].items(): G[proj(e)].append((pack(e),c))
    groups.append(G)
good = [None]*(len(ids)+1)
good[-1] = targetproj
for k in reversed(range(len(ids))):
    good[k] = {tuple(a-b for a,b in zip(t,u)) for t in good[k+1] for u in groups[k]}
Q = {proj(zero):{0:1}}
for k,G in enumerate(groups):
    new = {}
    for t,row in Q.items():
        for u,B in G.items():
            key = plus(t,u)
            if key not in good[k+1]: continue
            dst = new.setdefault(key,{})
            for d,c in B:
                for e,h in row.items():
                    x = e+d
                    dst[x] = dst.get(x,0)+h*c
    Q = new
Q = {e:c for row in Q.values() for e,c in row.items()}
ap = list(map(pack,alpha))
assert [Q[a] for a in ap]==[37800,56700,56700]
print("route rank, relevant Q support, base triple:",9-len(ker),len(Q),[Q[a] for a in ap],flush=True)

# Optimize an integer-certified truncation budget. A floating LP proposes
# witnesses only; every exclusion and every retained inequality is checked exactly.
base = []
for i,v in enumerate(V):
    for e in v:
        a = np.zeros(19,dtype=int); a[:9]=e; a[9+i]=-1; base.append(a)
for a in alpha:
    base.append(np.array([*(-x for x in a),*mult,-1],dtype=int))
base = np.array(base)
obj = [0]*18+[1]
def normal_lp(ds, demand):
    deps = np.zeros((len(ds),19),dtype=int); deps[:,:9]=-ds
    out = linprog(obj,A_ub=np.vstack((base,deps)),
                  b_ub=np.r_[np.zeros(len(base)),-demand],
                  bounds=(None,None),method="highs")
    if not out.success:
        assert out.status==2
        return None
    w = primitive([Fraction(float(x)).limit_denominator(10000) for x in out.x[:9]])
    costs = tuple(map(int,ds@np.array(w,dtype=np.int64)))
    assert min(costs)>=0 and all(g>0 for g,b in zip(costs,demand) if b)
    B = sum(n*max(map(int,v@w)) for n,v in zip(mult,V))-min(dot(a,w) for a in alpha)
    g = gcd(*costs)
    return B//g,tuple(c//g for c in costs)

keys = list(product(*(range(len(v)) for v in V[:3])))
def vertexsum(k): return tuple(sum(V[i][j] for i,j in enumerate(k)))
sums = Counter(map(vertexsum,keys))
profiles = []
duplicates = infeasible = 0
for key in keys:
    if sums[vertexsum(key)]>1:
        duplicates += 1
        continue
    Ds = [v[j]-np.delete(v,j,axis=0) for v,j in zip(V,key)]
    ds = np.vstack(Ds)
    guard = normal_lp(ds,np.ones(len(ds),dtype=int))
    if guard is None:
        res = linprog(np.zeros(len(ds)),A_eq=np.vstack((ds.T,np.ones(len(ds)))),
                      b_eq=[0]*9+[1],bounds=(0,None),method="highs")
        assert res.success
        y = primitive([Fraction(float(x)).limit_denominator(10000) for x in res.x])
        assert min(y)>=0 and max(y)>0 and all(dot(y,col)==0 for col in ds.T)
        infeasible += 1
    else:
        profiles.append((guard[0]//min(guard[1]),key,Ds,guard))
profiles.sort(key=lambda t:(t[0],t[1]))
print("all choices, duplicate-sum exclusions, exact dual exclusions, exposed:",
      len(keys),duplicates,infeasible,len(profiles),
      "total count bounds:",dict(sorted(Counter(t[0] for t in profiles).items())),flush=True)

def midpoint(LCR):
    sizes = [len(c) for c in LCR]
    deg = [max(max(t[i] for t in c) for c in LCR) for i in range(3)]
    def values(c):
        arr = np.zeros(tuple(n+1 for n in deg),dtype=object)
        for t,h in c.items(): arr[t]=h
        for axis,n in enumerate(deg):
            mat = np.array([[comb(a,b) if b<=a else 0 for b in range(n+1)]
                            for a in range(2*n+1)],dtype=object)
            arr = np.moveaxis(np.tensordot(mat,arr,axes=(1,axis)),0,axis)
        return arr
    L,C,R = map(values,LCR)
    tab = C*C-L*R
    assert tab[0,0,0]==56700**2-37800*56700
    for axis in range(3):
        v = np.moveaxis(tab,axis,0)
        for k in range(1,len(v)): v[k:] = v[k:]-v[k-1:-1]
    neg = np.argwhere(tab<0)
    return sizes,int(np.sum(tab>0)),len(neg),int(tab.min()),deg

def run(item):
    limit,key,Ds,g0 = item
    ds = np.vstack(Ds)
    lens = list(map(len,Ds))
    parts = np.split(np.arange(len(ds)),np.cumsum(lens)[:-1])
    guards = {g0}
    demands = list(np.eye(len(ds),dtype=int))
    for part in parts:
        d = np.zeros(len(ds),dtype=int); d[part]=1; demands.append(d)
    for d in demands:
        guards.add(normal_lp(ds,d))

    # Mixed-radix encoding tests all nonnegative defect costs in one operation.
    bits = bias = mask = 0
    inc = [0]*len(ds)
    caps = [limit]*3
    for B,costs in sorted(guards):
        g = 1<<max(B,max(costs)).bit_length()
        mask |= g<<bits
        bias |= (g-1-B)<<bits
        for j,c in enumerate(costs): inc[j] += c<<bits
        bits += g.bit_length()
        for i,part in enumerate(parts):
            c = min(costs[j] for j in part)
            if c: caps[i]=min(caps[i],B//c)
    moves = [[(pack(ds[j])<<bits)+inc[j] for j in part] for part in parts]
    assert 2*(max(abs(x) for a in alpha for x in a)+limit*int(abs(ds).max())
              +sum(n*int(abs(v).max()) for n,v in zip(mult,V)))<4096

    # f_i(e)=f_{i+1}(e)+u_i sum_d f_i(e+d); its terminal value is Q[alpha+e].
    # A digit at u^N counts ordered choices, hence multiplies prod binom(t_i,N_i).
    width = (prod(len(p)**n for p,n in zip(P,mult))*max(lens)**limit).bit_length()+1
    step = [3*width*(caps[1]+1)*(caps[2]+1),3*width*(caps[2]+1),3*width]
    digitmask = (1<<width)-1
    memo = [{},{},{}]
    def F(i,e):
        if i==3:
            d=e>>bits
            return sum(Q.get(a+d,0)<<(s*width) for s,a in enumerate(ap))
        if e in memo[i]: return memo[i][e]
        val = F(i+1,e)
        sub = 0
        for delta in moves[i]:
            h=e+delta
            if (h&mask)==0: sub += F(i,h)
        val += sub<<step[i]
        memo[i][e]=val
        return val
    val = F(0,bias)
    states = tuple(map(len,memo))
    for row in memo: row.clear()
    cs = [{},{},{}]
    for N in product(*(range(n+1) for n in caps)):
        v = val>>dot(step,N)
        for s in range(3):
            h = v&digitmask; v >>= width
            if h: cs[s][N]=h
    assert [c[(0,0,0)] for c in cs]==[37800,56700,56700]
    return cs,states

stats = []
for index,item in enumerate(profiles):
    if monotonic()-start>270:
        print("time cutoff at index",index,flush=True)
        break
    cs,states = run(item)
    sizes,pos,neg,mn,deg = midpoint(cs)
    stats.append((item[1],sizes,pos,neg,mn,deg))
    if neg or index%10==0 or index==len(profiles)-1:
        print("index/key/sizes/positive/negative/min/degrees/states/time:",
              index,*stats[-1],states,round(monotonic()-start,1),flush=True)
print("completed, positive terms total, negative terms total, negative keys:",
      len(stats),sum(s[2] for s in stats),sum(s[3] for s in stats),
      [s[0] for s in stats if s[3]],flush=True)
```
