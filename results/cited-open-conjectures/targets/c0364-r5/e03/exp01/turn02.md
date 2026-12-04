```python
from itertools import islice, product
from collections import Counter
from fractions import Fraction
from functools import reduce
from math import gcd, lcm, comb
from time import monotonic
import random
import numpy as np
import sympy as S
from sympy.matrices.normalforms import hermite_normal_form
from scipy.optimize import linprog

clock = monotonic()
rng = random.Random(731082)
np_rng = np.random.default_rng(731082)

def tabs(l, m, v):
    m = tuple(x for x in m if x)
    k = len(m)
    def rec(i, used, prev, tab):
        if i == len(l):
            if used == m:
                yield tab
            return
        s = v[i]-l[i]
        cap = [min(m[j]-used[j], used[j-1]-used[j] if j else s) for j in range(k)]
        def fill(j, left, row):
            if j == k:
                if not left:
                    yield from rec(i+1, tuple(a+b for a,b in zip(used,row)), row, tab+(row,))
                return
            hi = min(left, cap[j])
            if i:
                hi = min(hi, l[i-1]-l[i]+sum(prev[:j])-s+left)
            for x in range(max(0,left-sum(cap[j+1:])),hi+1):
                yield from fill(j+1,left-x,row+(x,))
        yield from fill(0,s,())
    yield from rec(0,(0,)*k,(),())

def scaled(b, m):
    return tuple(tuple(m*x for x in a) for a in b)

class Hive:
    def __init__(self,n):
        self.n = n
        pts = [(i,j) for i in range(n+1) for j in range(i+1)]
        def ref(p):
            return {(n,0):(n-1,0),(n,n):(n,n-1)}.get(p,p)
        free = [p for p in pts if p!=(0,0) and ref(p)==p]
        bd = [p for p in free if p[1]==0 or p[0]==n or p[0]==p[1]]
        self.cells = bd+[p for p in free if p not in bd]
        self.B = len(bd)
        self.ix = {p:self.cells.index(ref(p)) for p in pts if p!=(0,0)}
        rows = []
        for u,w in [((1,0),(1,1)),((0,1),(1,1)),((1,0),(0,-1))]:
            for i,j in pts:
                q = [(i,j),(i+u[0],j+u[1]),(i+w[0],j+w[1]),
                     (i+u[0]+w[0],j+u[1]+w[1])]
                if all(0<=b<=a<=n for a,b in q):
                    r = [0]*len(free)
                    for p,c in zip(q,(-1,1,1,-1)):
                        if p!=(0,0): r[self.ix[p]] += c
                    rows.append(r)
        self.R = S.Matrix(rows)
        self.A = self.R[:,self.B:]
        self.N = np.array(rows,dtype=np.int64)
        self.f = self.N.astype(float)
    def h(self,l,t):
        return S.Matrix([sum(l[:i])+sum(sum(row[:j]) for row in t[:i]) for i,j in self.cells])
    def b(self,h):
        def at(i,j):
            return 0 if (i,j)==(0,0) else h[self.ix[i,j]]
        n = self.n
        b = (tuple(at(i,0)-at(i-1,0) for i in range(1,n+1)),
             tuple(at(n,j)-at(n,j-1) for j in range(1,n+1)),
             tuple(at(i,i)-at(i-1,i-1) for i in range(1,n+1)))
        assert all(S.sympify(x).is_Integer for a in b for x in a)
        b = tuple(tuple(map(int,a)) for a in b)
        assert all(min(a)>=0 and a==tuple(sorted(a,reverse=True)) for a in b)
        return b

def prim(v):
    q = lcm(*(int(x.q) for x in v))
    a = tuple(int(q*x) for x in v)
    g = reduce(gcd,map(abs,a),0) or 1
    return tuple(x//g for x in a)

def lift(G,T):
    # First eliminate the fiber coordinates, then saturate the boundary span.
    D = G.R[list(T),:G.B]
    A = G.A[list(T),:]
    J = list(A.T.rref()[1])
    assert len(J)==A.cols
    X = -A[J,:].inv()*D[J,:]
    U = D+A*X
    if U.is_zero_matrix:
        return S.eye(G.B).col_join(X)
    K = S.Matrix.hstack(*U.nullspace())
    q = lcm(*(int(x.q) for x in K))
    H = hermite_normal_form((q*K).applyfunc(int).T)
    B = K*q*H.T.inv()
    assert all(x.q==1 for x in B)
    return B.col_join(X*B)

class Limit(Exception):
    pass

def hilbert(G,L,limit):
    def check():
        if monotonic()>limit: raise Limit("time")
    d = L.cols
    N = S.Matrix(sorted(set(map(prim,(G.R*L).tolist()))-{(0,)*d}))
    U = N[list(N.T.rref()[1]),:]
    while True:
        V = U.inv()
        D = N*V
        swaps = [(abs(D[i,j]),i,j) for i in range(D.rows) for j in range(d)
                 if 0<abs(D[i,j])<1]
        if not swaps: break
        _,i,j = min(swaps)
        U[j,:] = N[i,:]
    det = abs(int(U.det()))
    if det>12: raise Limit("index")
    z = (0,)*d
    res = [tuple(int(det*x)%det for x in V[:,j]) for j in range(d)]
    H = []
    def initial(j0,total,sub,s):
        check()
        for j in range(j0,d):
            r = res[j]
            t = tuple((a+b)%det for a,b in zip(total,r))
            ss = s[:j]+(s[j]+1,)+s[j+1:]
            if t==z: H.append(ss)
            elif tuple((-x)%det for x in r) not in sub:
                initial(j,t,sub|{tuple((a+b)%det for a,b in zip(u,r)) for u in sub},ss)
    initial(0,z,{z},z)
    cuts = sorted(a for a in set(map(prim,D.tolist())) if min(a)<0)
    while cuts and H:
        check()
        options = []
        for i,a in enumerate(cuts):
            vs = [sum(x*y for x,y in zip(a,h)) for h in H]
            p,n = sum(v>0 for v in vs),sum(v<0 for v in vs)
            options.append((p*n,n,i,vs))
        _,neg,i,vs = min(options)
        cuts.pop(i)
        if not neg: continue
        P = [h+(v,) for h,v in zip(H,vs) if v>0]
        M = [h+(-v,) for h,v in zip(H,vs) if v<0]
        O = [h+(0,) for h,v in zip(H,vs) if not v]
        def dominated(g,hs):
            return any(all(a<=b for a,b in zip(h,g)) for h in hs)
        ip = im = cnt = 0
        while ip<len(P) or im<len(M):
            ep,em = len(P),len(M)
            for a0,a1,b0,b1 in ((ip,ep,0,em),(0,ip,im,em)):
                for p in P[a0:a1]:
                    for m in M[b0:b1]:
                        cnt += 1
                        if cnt%64==0: check()
                        v = p[-1]-m[-1]
                        g = tuple(x+y for x,y in zip(p[:-1],m[:-1]))+(abs(v),)
                        side = P if v>0 else M if v<0 else O
                        if not dominated(g,O) and (side is O or not dominated(g,side)):
                            side.append(g)
            ip,im = ep,em
        H = []
        for h in sorted(O+P,key=lambda g:sum(g[:d])):
            if not dominated(h,H): H.append(h)
    W = L*V
    return [W*S.Matrix(h[:d]) for h in H]

def rational(v):
    return S.Matrix([S.Rational(*Fraction(float(x)).limit_denominator(10000).as_integer_ratio()) for x in v])

def coface(G,T):
    # Pick a vertex basis, optionally retaining a few additional equalities.
    t = list(T)
    rng.shuffle(t)
    bases = G.A[t,:].T.rref()[1]
    I = [t[j] for j in bases]
    assert len(I)==G.A.cols
    J = [x for x in t if x not in I]
    extra = rng.choice((0,0,0,1,1,2,3))
    I += J[:extra]
    J = J[extra:]
    if not J: return T
    k = len(J)
    p = G.R.cols
    # y_j can attain 1 simultaneously for every releasable constraint.
    lp = linprog(np.r_[np.zeros(p),-np.ones(k)],
                 A_ub=np.c_[-G.f[J],np.eye(k)],b_ub=np.zeros(k),
                 A_eq=np.c_[G.f[I],np.zeros((len(I),k))],b_eq=np.zeros(len(I)),
                 bounds=[(None,None)]*p+[(0,1)]*k,method="highs-ds")
    assert lp.success
    direction = rational(lp.x[:p])
    s = G.R[list(T),:]*direction
    assert min(s)>=0 and G.R[I,:]*direction==S.zeros(len(I),1)
    return tuple(i for i,w in zip(T,s) if w==0)

def full_dim(G,b,t):
    sl = [G.R*G.h(b[0],tab) for tab in t]
    T = [i for i in range(G.R.rows) if all(x[i]==0 for x in sl)]
    h = G.h(b[0],t[0])
    c = G.R[:,:G.B]*h[:G.B,:]
    while T:
        v = G.A[T,:].T*S.ones(len(T),1)
        lp = linprog(-np.array(v,float).ravel(),A_ub=-G.f[:,G.B:],
                     b_ub=np.array(c,float).ravel(),bounds=(None,None),method="highs-ds")
        assert lp.success
        s = c+G.A*rational(lp.x)
        assert min(s)>=0
        tt = [i for i in T if s[i]==0]
        if tt==T:
            w = rational(-lp.ineqlin.marginals)
            assert min(w)>=0 and G.A.T*w==-v and (c.T*w)[0]+sum(c[i] for i in T)==0
            break
        T = tt
    return G.A.cols-G.A[T,:].rank(),sum(all(s[i]>0 or i in T for i in range(len(s))) for s in sl)

g7,g8 = Hive(7),Hive(8)
graphs = {7:g7,8:g8}
pool = {7:{},8:{}}
def vertex(G,h):
    s = G.R*h
    if min(s)<0: return False
    T = tuple(i for i,x in enumerate(s) if x==0)
    if T in pool[G.n]: return True
    if G.A[list(T),:].rank()!=G.A.cols: return False
    pool[G.n][T] = h
    return True

l = (9,8,8,3,3,2,0)
t = ((10,0,0,0),(2,2,0,0),(0,2,2,0),(5,5,1,1),(0,2,0,0),(1,0,3,0),(4,1,0,3))
assert vertex(g7,g7.h(tuple(2*x for x in l),t)/2)
b0 = ((3,2,2,1,1,0,0),(4,3,2,1),(5,4,4,3,1,1,1))
for tt in tabs(*scaled(b0,2)):
    h = g7.h(scaled(b0,2)[0],tt)/2
    if any(x.q!=1 for x in h) and vertex(g7,h):
        small_t = tt
        break
else: raise AssertionError("small seed")

# Extend both fractional seeds by an eighth row. Allow a genuine overlap
# with row seven and new letters, instead of only padding by zeros.
for ll,tt in [(l,t),(b0[0],small_t)]:
    choices = [(d,row) for d in range(5) for row in product(range(3),repeat=5)
               if 1<=sum(row)<=d+sum(tt[-1])//2]
    rng.shuffle(choices)
    kept = 0
    for d,row in choices:
        ll8 = tuple(2*(x+d) for x in ll)+(0,)
        h = g8.h(ll8,tt+(tuple(2*x for x in row),))/2
        before = len(pool[8])
        if vertex(g8,h) and len(pool[8])>before: kept += 1
        if kept==22: break

def fixed_fiber_pivots(G,h):
    s = G.R*h
    T = [i for i,x in enumerate(s) if x==0]
    for _ in range(4):
        rng.shuffle(T)
        J = G.A[T,:].T.rref()[1]
        V = G.A[[T[j] for j in J],:].inv()
        W = G.A*V
        for j in range(V.cols):
            if any(W[i,j]<0 for i in T): continue
            step = min((-s[i]/v for i,v in enumerate(W[:,j]) if v<0),default=None)
            if step is None: continue
            assert step>0
            dest = h+S.zeros(G.B,1).col_join(step*V[:,j])
            assert vertex(G,dest)

for n in [7,8]:
    seeds = list(pool[n].values())
    rng.shuffle(seeds)
    for h in seeds[:6]: fixed_fiber_pivots(graphs[n],h)
print("starting tight sets including exact pivots", {n:len(p) for n,p in pool.items()},flush=True)

seen = set()
boundaries = {}
stats = Counter()
spans = Counter()
mincase = {}
new_seed_count = Counter()
deadline = clock+258
iteration = 0
while monotonic()<deadline:
    n = 7+iteration%2
    iteration += 1
    G = graphs[n]
    T = rng.choice(list(pool[n]))
    U = coface(G,T) if rng.random()<0.97 else T
    if (n,U) in seen: continue
    seen.add((n,U))
    L = lift(G,U)
    if all(x.q==1 for x in L):
        stats[n,"integral inverse"] += 1
        continue
    try:
        H = hilbert(G,L,min(deadline,monotonic()+2.8))
    except Limit as e:
        stats[n,"unfinished "+str(e)] += 1
        continue
    stats[n,"completed"] += 1
    spans[n,L.cols] += 1
    fs = [h for h in H if any(x.q!=1 for x in h)]
    stats[n,"fractional generator occurrences"] += len(fs)
    for h in fs:
        b = G.b(h)
        assert min(G.R*h)>=0
        if b not in boundaries:
            ts = list(islice(tabs(*b),17))
            c = len(ts)
            boundaries[b] = c
            stats[n,"distinct count "+(str(c) if c<17 else "17+")] += 1
            if (n not in mincase or c<mincase[n][0]) and c<17:
                mincase[n] = (c,b,tuple(h[G.B:,0]))
                print("smaller base count",n,mincase[n],flush=True)
            if c==3:
                dim,I = full_dim(G,b,ts)
                print("HIT",b,"lift",tuple(h[G.B:,0]),"unit tableaux",ts,"dimension",dim,"I",I,flush=True)
                m = 2
                while True:
                    f = sum(1 for _ in tabs(*scaled(b,m)))
                    print("HIT dilation",m,f,flush=True)
                    if dim<=2 or f>comb(m+2,2): break
                    m += 1
                if dim==2: assert f==6+I
        # A generator can have more tight rhombi than the parent seed.
        # Pivot at its own boundary to reach stars outside the starting star.
        if (boundaries[b]<=10 and new_seed_count[n]<24 and
            rng.random()<0.08 and tuple(i for i,x in enumerate(G.R*h) if not x) not in pool[n]):
            assert vertex(G,h)
            fixed_fiber_pivots(G,h)
            new_seed_count[n] += 1
    if stats[n,"completed"]%100==0:
        print("progress",n,stats[n,"completed"],"spans",sorted((d,c) for (r,d),c in spans.items() if r==n),
              "distinct fractional boundaries",sum(len(b[0])==n for b in boundaries),flush=True)

print("FINAL",dict(sorted(stats.items())),"completed spans",dict(sorted(spans.items())),
      "new pivot stars",dict(new_seed_count),"iterations",iteration,flush=True)
for n,(c,b,inside) in sorted(mincase.items()):
    ts = list(tabs(*b))
    assert len(ts)==c
    print("minimum control",n,b,"interior coordinates",inside,"F(1)",c,
          "F(2)",sum(1 for _ in tabs(*scaled(b,2))),"full dimension / interior unit count",
          full_dim(graphs[n],b,ts),flush=True)
```
