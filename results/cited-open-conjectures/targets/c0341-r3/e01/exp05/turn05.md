```python
from itertools import product
from functools import lru_cache, reduce
from collections import Counter, defaultdict, deque
from fractions import Fraction
from math import gcd, lcm
import time
import numpy as np
from scipy.optimize import linprog
import networkx as nx

# Optimize nonuniform period-invariant dual weights on previously untested
# words with 4, 5, or 6 distinct sectors. Certify BOTH sides rationally.
start = time.monotonic()
rng = np.random.default_rng(20261204)

def edges(n,i):
    x,y,u,v = 2*i,2*i+1,2*((i+1)%n),2*((i+1)%n)+1
    return ((x,u),(y,v),(x,y),(y,u),(2*n,x),(2*n+1,y))

@lru_cache(None)
def sig(p,n):
    adj = [[] for _ in range(2*n+2)]
    for i in range(n):
        for k,(u,v) in enumerate(edges(n,i)):
            z = 6*(i%p)+k
            adj[u].append((v,z))
            adj[v].append((u,z))
    paths = set()
    for r in range(len(adj)):
        def visit(v,seen,path):
            for u,z in adj[v]:
                if u==r and len(path)>=2:
                    paths.add(tuple(sorted(path+(z,))))
                elif u>r and u not in seen and len(path)<4:
                    visit(u,seen|{u},path+(z,))
        visit(r,{r},())
    return sorted(paths)

def screen(W,p,n):
    ok = np.ones(len(W),dtype=bool)
    four = np.zeros(len(W),dtype=bool)
    seven = np.zeros(len(W),dtype=np.int16)
    for ks in sig(p,n):
        d = sum(W[:,k] for k in ks)
        ok &= (d%2==0)|(d>=7)
        four |= d==4
        seven += d==7
    return ok,four,seven

def sample(p):
    W = rng.integers(1,4,(80000,6*p),dtype=np.int8)
    g1,f1,t1 = screen(W,p,p)
    g2,f2,t2 = screen(W,p,2*p)
    pool = np.flatnonzero(g1 & g2 & f1 & f2 & (t1>0) & (t2>0))
    assert len(pool)>=20
    ans = []
    sizes = W.sum(axis=1)
    orders = (pool[np.lexsort((-t2[pool],sizes[pool]))],
              pool[np.lexsort((sizes[pool],-t2[pool]))],
              rng.permutation(pool))
    for order in orders:
        taken = 0
        for i in order:
            w = tuple(tuple(map(int,a)) for a in W[i].reshape(p,6))
            if len(set(w))!=p:
                continue
            w = min(w[j:]+w[:j] for j in range(p))
            if w not in ans:
                ans.append(w)
                taken += 1
            if taken==6:
                break
    return ans

class Ring:
    def __init__(self,w,m):
        p = self.p = len(w)
        self.m = m
        # Weight order: H,J; then x_i,y_i and private interiors in edge
        # order, in each case listed from the first endpoint to the second.
        d = 2 + sum(2+sum(a-1 for a in s) for s in w)
        e = sum(a==3 for s in w for a in s)
        self.d = d
        self.cost = np.array([1,1]+[m]*(d-2),dtype=np.int64)
        self.F = F = np.zeros((p,4,4,4,d+e),dtype=np.int8)
        self.ok = ok = np.ones((p,4,4,4),dtype=bool)
        self.extra = []
        h,s,t = np.indices((4,4,4))
        X,Y,U,V,H,J = [(v!=0) for v in (s&1,s>>1,t&1,t>>1,h&1,h>>1)]
        k = 2
        for i,sector in enumerate(w):
            f = F[i]
            f[...,k],f[...,k+1] = X,Y
            k += 2
            for a,(l,r) in zip(sector,((X,U),(Y,V),(X,Y),(Y,U),(H,X),(J,Y))):
                if a==1:
                    ok[i] &= ~(l&r)
                elif a==2:
                    f[...,k] = ~l&~r
                    k += 1
                else:
                    f[...,k],f[...,k+1] = ~l&r,l&~r
                    f[...,d+len(self.extra)] = ~l&~r
                    self.extra.append(k)
                    k += 2
        assert k==d and len(self.extra)==e
        self.extra = np.array(self.extra,dtype=int)
        self.ops = []
        def mul(a,b):
            self.ops.append((a,b))
            return p+len(self.ops)-1
        power = 0
        for i in range(1,p):
            power = mul(power,i)
        acc = None
        while m:
            if m&1:
                acc = power if acc is None else mul(acc,power)
            m >>= 1
            if m:
                power = mul(power,power)
        self.root = acc

    def oracle(self,weights,exact=False):
        if exact:
            W = sum(int(a)*int(b) for a,b in zip(self.cost,weights))
            dtype = np.int64 if (W+1)*(1+self.m*self.p)<2**60 else object
            x = np.array(weights,dtype=dtype)
            neg = -W-1
        else:
            x = np.asarray(weights,dtype=float)
            neg = -1.e9
        k = self.extra
        choice = k+(x[k+1]>x[k]).astype(int)
        ext = np.concatenate((x,x[choice]))
        if ext.dtype==object:
            values = self.F @ ext
        else:
            values = np.einsum('phstj,j->phst',self.F,ext)
        values[~self.ok] = neg
        val = list(values)
        pred = []
        for l,r in self.ops:
            z = val[l][:,:,:,None]+val[r][:,None,:,:]
            arg = z.argmax(axis=2)
            val.append(np.take_along_axis(z,arg[:,:,None,:],axis=2)[:,:,0,:])
            pred.append(arg)
        diag = np.diagonal(val[self.root],axis1=1,axis2=2)
        roots = diag.argmax(axis=1)
        result = []
        for h,s in enumerate(roots):
            score = diag[h,s]+(h&1)*x[0]+(h>>1)*x[1]
            jobs = [defaultdict(int) for _ in val]
            jobs[self.root][s,s] = 1
            feat = np.zeros(len(ext),dtype=np.int64)
            for i in range(self.root,-1,-1):
                for (u,v),cnt in jobs[i].items():
                    if i<self.p:
                        feat += cnt*self.F[i,h,u,v].astype(np.int64)
                    else:
                        l,r = self.ops[i-self.p]
                        t = pred[i-self.p][h,u,v]
                        jobs[l][u,t] += cnt
                        jobs[r][t,v] += cnt
            row = feat[:self.d].copy()
            np.add.at(row,choice,feat[self.d:])
            row[0],row[1] = h&1,h>>1
            check = row@x
            assert (check==score if exact else abs(check-score)<1e-6)
            result.append((score,tuple(map(int,row))))
        return result

def rational(v):
    return [Fraction(max(0.,float(x))).limit_denominator(1000000) for x in v]

def optimize(w,m):
    ring = Ring(w,m)
    cost = ring.cost
    # Each individual orbit is independent since p>=2. All subsequent
    # rows come with an actual maximizing independent set from the oracle.
    rows = dict.fromkeys(map(tuple,np.diag(cost)))
    gen = np.random.default_rng(213)
    for x in [np.ones(len(cost)),*(gen.integers(1,10,len(cost)) for _ in range(4))]:
        for _,r in ring.oracle(x):
            rows[r] = None
    local_start = time.monotonic()
    for it in range(500):
        M = np.array(list(rows),dtype=float)
        lp = linprog(-cost,A_ub=M,b_ub=np.ones(len(M)),method='highs')
        if not lp.success:
            raise RuntimeError(lp.message)
        new = [r for s,r in ring.oracle(lp.x) if s>1+1e-7 and r not in rows]
        if not new:
            break
        rows.update(dict.fromkeys(new))
        if time.monotonic()-local_start>12:
            return None
    else:
        return None
    xf = rational(lp.x)
    den = lcm(*(x.denominator for x in xf))
    wt = [int(x*den) for x in xf]
    scale = reduce(gcd,wt)
    wt = [x//scale for x in wt]
    hub = tuple(int(z) for z,_ in ring.oracle(wt,True))
    W = sum(int(a)*b for a,b in zip(cost,wt))
    A = max(hub)
    lower = Fraction(W,A)
    # Symmetrizing a row over the m rotations covers an individual
    # vertex in orbit j to the extent row[j]/cost[j].
    y = rational(-lp.ineqlin.marginals)
    nz = [(v,r) for v,r in zip(y,rows) if v]
    cover = [sum(v*int(r[j]) for v,r in nz) for j in range(len(cost))]
    assert min(cover)>0
    upper = sum(y)*max(Fraction(int(c))/z for c,z in zip(cost,cover))
    assert upper>=lower
    return lower,upper,W,A,hub,wt,len(nz)

def graph_check(w,m):
    n = len(w)*m
    G = nx.Graph()
    G.add_nodes_from(range(2*n+2))
    t = len(G)
    for i in range(n):
        for (u,v),a in zip(edges(n,i),w[i%len(w)]):
            for _ in range(a-1):
                G.add_edge(u,t)
                u,t = t,t+1
            G.add_edge(u,v)
    odd = float('inf')
    for s in G:
        q = deque([(s,0,0)])
        seen = {(s,0)}
        while q:
            v,b,d = q.popleft()
            if v==s and b:
                odd = min(odd,d)
                break
            if d>=odd:
                continue
            for u in G[v]:
                key = (u,1-b)
                if key not in seen:
                    seen.add(key)
                    q.append((u,1-b,d+1))
    return len(G),G.number_of_edges(),nx.check_planarity(G)[0],odd

samples = {p:sample(p) for p in (4,5,6)}
print("distinct-sector samples by period",{p:len(v) for p,v in samples.items()},flush=True)
ctrl = ((2,2,2,3,1,1),)*2
print("control, six sectors, exact LP result",optimize(ctrl,3),flush=True)
stats = defaultdict(Counter)
maxima = {}
best = None
for i,m,p in product(range(18),(1,2,3,11),(4,5,6)):
    if time.monotonic()-start>248:
        break
    w = samples[p][i]
    ans = optimize(w,m)
    st = stats[p,m]
    if ans is None:
        st["solver budget"] += 1
        continue
    lo,hi,W,A,hub,wt,support = ans
    st["certified upper <= 5/2"] += hi<=Fraction(5,2)
    st["exact optimum"] += lo==hi
    st["completed"] += 1
    maxima[p,m] = max(lo,maxima.get((p,m),0))
    if best is None or lo>best[0]:
        best = lo,p,m,w,ans
    if 2*W>5*A:
        print("strict hit",p,m,w,ans,graph_check(w,m),flush=True)
        break
for key,st in sorted(stats.items()):
    print("(period,repetitions)",key,dict(st),"largest certified lower",maxima.get(key))
lo,p,m,w,ans = best
print("largest weighted example: period, repetitions, word",p,m,w)
print("lower, upper, W, A, max weight per hub mask, orbit weights, cover support:",ans)
print("independent graph reconstruction (vertices, edges, planar, odd girth):",graph_check(w,m))
```
