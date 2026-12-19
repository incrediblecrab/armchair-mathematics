```python
from itertools import islice
from math import gcd, lcm
from functools import reduce
from collections import Counter
from time import monotonic
import random
import numpy as np
import sympy as S
from sympy.matrices.normalforms import hermite_normal_form
from scipy.optimize import linprog

start = monotonic()
rng = random.Random(73108)

def tableaux(lam, mu, nu):
    mu = tuple(x for x in mu if x)
    k = len(mu)
    def rows(i, used, prev, tab):
        if i == len(lam):
            if used == mu:
                yield tab
            return
        size = nu[i] - lam[i]
        cap = [min(mu[j]-used[j], used[j-1]-used[j] if j else size)
               for j in range(k)]
        def fill(j, left, row):
            if j == k:
                if left == 0:
                    yield from rows(i+1, tuple(a+b for a,b in zip(used,row)),
                                    row, tab+(row,))
                return
            hi = min(left, cap[j])
            if i:
                hi = min(hi, lam[i-1]+sum(prev[:j])-lam[i]-(size-left))
            for x in range(max(0,left-sum(cap[j+1:])), hi+1):
                yield from fill(j+1, left-x, row+(x,))
        yield from fill(0, size, ())
    yield from rows(0, (0,)*k, (), ())

def scale(a, m):
    return tuple(m*x for x in a)

class Grid:
    def __init__(self,n):
        self.n = n
        pts = [(i,j) for i in range(n+1) for j in range(i+1)]
        def ref(p):
            if p == (n,0): return (n-1,0)
            if p == (n,n): return (n,n-1)
            return p
        free = [p for p in pts if p != (0,0) and ref(p)==p]
        bd = [p for p in free if p[1]==0 or p[0]==n or p[0]==p[1]]
        self.cells = bd+[p for p in free if p not in bd]
        self.B = len(bd)
        self.ix = {p:self.cells.index(ref(p)) for p in pts if p!=(0,0)}
        R = []
        for u,v in [((1,0),(1,1)),((0,1),(1,1)),((1,0),(0,-1))]:
            for i,j in pts:
                q = [(i,j),(i+u[0],j+u[1]),(i+v[0],j+v[1]),
                     (i+u[0]+v[0],j+u[1]+v[1])]
                if all(0<=b<=a<=n for a,b in q):
                    r = [0]*len(free)
                    for p,c in zip(q,(-1,1,1,-1)):
                        if p!=(0,0): r[self.ix[p]] += c
                    R.append(r)
        self.R = S.Matrix(R)
        self.A = self.R[:,self.B:]
        self.npR = np.array(R,dtype=np.int64)
        assert len(R)==3*n*(n-1)//2

    def hive(self,lam,tab):
        return [sum(lam[:i])+sum(sum(row[:j]) for row in tab[:i])
                for i,j in self.cells]

    def parts(self,h):
        def at(i,j):
            return 0 if (i,j)==(0,0) else h[self.ix[i,j]]
        n = self.n
        t = (tuple(at(i,0)-at(i-1,0) for i in range(1,n+1)),
             tuple(at(n,j)-at(n,j-1) for j in range(1,n+1)),
             tuple(at(i,i)-at(i-1,i-1) for i in range(1,n+1)))
        assert all(x.q==1 for a in t for x in map(S.Integer if False else S.sympify,a))
        t = tuple(tuple(map(int,a)) for a in t)
        assert all(min(a)>=0 and tuple(sorted(a,reverse=True))==a for a in t)
        return t

def primitive(row):
    q = lcm(*(int(x.q) for x in row))
    a = tuple(int(q*x) for x in row)
    g = reduce(gcd,map(abs,a),0) or 1
    return tuple(x//g for x in a)

def face_map(G,T):
    K = S.Matrix.hstack(*G.R[list(T),:].nullspace())
    P = K[:G.B,:]
    if P.rank()!=K.cols: return None
    q = lcm(*(int(x.q) for x in P))
    H = hermite_normal_form((q*P).applyfunc(int).T)
    # P*y integral iff H.T*y belongs to q*Z^d.
    L = K*q*H.T.inv()
    assert all(x.q==1 for x in L[:G.B,:])
    return L

class Budget(Exception):
    pass

def hilbert(G,L,seconds=7):
    end = min(start+245,monotonic()+seconds)
    def check():
        if monotonic()>end: raise Budget("time")
    d = L.cols
    N = sorted(set(primitive(row) for row in (G.R*L).tolist())-{(0,)*d})
    N = S.Matrix(N)
    U = N[list(N.T.rref()[1]),:]
    assert U.rows==d
    while True:
        V = U.inv()
        D = N*V
        swaps = [(abs(D[i,j]),i,j) for i in range(D.rows)
                 for j in range(d) if 0<abs(D[i,j])<1]
        if not swaps: break
        _,i,j = min(swaps)
        U[j,:] = N[i,:]
    det = abs(int(U.det()))
    if det>12: raise Budget("initial lattice index "+str(det))
    # Work in s=U*z >= 0. Minimal generators of the initial orthant
    # are precisely the minimal zero-sum sequences in Z^d/U*Z^d.
    Z = tuple([0]*d)
    residues = [tuple(int(det*x)%det for x in V[:,j]) for j in range(d)]
    H = []
    calls = 0
    def initial(j0,total,sub,s):
        nonlocal calls
        calls += 1
        if calls%128==0: check()
        for j in range(j0,d):
            r = residues[j]
            t = tuple((a+b)%det for a,b in zip(total,r))
            ss = s[:j]+(s[j]+1,)+s[j+1:]
            if t==Z:
                H.append(ss)
            elif tuple((-x)%det for x in r) not in sub:
                initial(j,t,sub|{tuple((a+b)%det for a,b in zip(u,r))
                                  for u in sub},ss)
        if len(H)>4500: raise Budget("initial basis size")
    initial(0,Z,{Z},Z)
    cuts = [a for a in set(primitive(row) for row in D.tolist()) if min(a)<0]
    while cuts and H:
        check()
        choices = []
        for i,a in enumerate(cuts):
            vs = [sum(x*y for x,y in zip(a,h)) for h in H]
            p,n = sum(v>0 for v in vs),sum(v<0 for v in vs)
            choices.append((p*n,n,i,vs))
        _,neg,i,vs = min(choices,key=lambda w:w[:3])
        cuts.pop(i)
        if not neg: continue
        P = [h+(v,) for h,v in zip(H,vs) if v>0]
        M = [h+(-v,) for h,v in zip(H,vs) if v<0]
        O = [h+(0,) for h,v in zip(H,vs) if v==0]
        def dominated(g,S0):
            return any(all(a<=b for a,b in zip(h,g)) for h in S0)
        # Dual Hilbert-basis update. The stored coordinates are the
        # orthant slacks, all previous cut slacks, and abs(current slack).
        ip = im = pairs = 0
        while ip<len(P) or im<len(M):
            ep,em = len(P),len(M)
            for a0,a1,b0,b1 in ((ip,ep,0,em),(0,ip,im,em)):
                for p in P[a0:a1]:
                    for m in M[b0:b1]:
                        pairs += 1
                        if pairs%128==0: check()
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

def covers(G,T):
    T = list(T)
    for _ in range(2):
        rng.shuffle(T)
        E = G.R[T,:]
        J = list(E.T.rref()[1])
        C = list(E[J,:].rref()[1])
        W = E[:,C]*E[J,C].inv()
        for j in range(W.cols):
            if min(W[:,j])>=0:
                t = tuple(sorted(T[i] for i in range(len(T)) if W[i,j]==0))
                if G.A[list(t),:].rank()==G.A.cols:
                    yield t

def adjacent(G,h,T):
    s = G.R*h
    T = list(T)
    seen = set()
    for _ in range(4):
        rng.shuffle(T)
        E = G.A[T,:]
        J = list(E.T.rref()[1])
        W = G.A*E[J,:].inv()
        for j in range(W.cols):
            if any(W[i,j]<0 for i in T): continue
            step = min((-s[i]/v for i,v in enumerate(W[:,j]) if v<0),default=None)
            if step is None: continue
            ss = s+step*W[:,j]
            t = tuple(i for i,v in enumerate(ss) if v==0)
            assert min(ss)>=0 and step>0
            if t not in seen:
                seen.add(t)
                yield t

def dimension(G,b,tabs,lam):
    ss = [G.R*S.Matrix(G.hive(lam,t)) for t in tabs]
    T = [i for i in range(G.R.rows) if all(s[i]==0 for s in ss)]
    A = G.A
    c = G.R[:,:G.B]*b
    def rat(x):
        return S.Rational(float(x)).limit_denominator(100000)
    while T:
        v = A[T,:].T*S.ones(len(T),1)
        res = linprog(-np.array(v,dtype=float).ravel(),
                      A_ub=-np.array(A,dtype=float),b_ub=np.array(c,dtype=float).ravel(),
                      bounds=(None,None),method="highs-ds")
        assert res.success
        sl = c+A*S.Matrix([rat(x) for x in res.x])
        assert min(sl)>=0
        tt = [i for i in T if sl[i]==0]
        if tt==T:
            w = S.Matrix([rat(-x) for x in res.ineqlin.marginals])
            assert min(w)>=0 and A.T*w==-v and (c.T*w)[0]+sum(c[i] for i in T)==0
            break
        T = tt
    return A.cols-A[T,:].rank(),sum(all(s[i]>0 or i in T for i in range(len(s))) for s in ss)

l7 = (9,8,8,3,3,2,0)
m7 = (11,6,3,2)
v7 = (14,10,10,9,4,4,4)
G7 = Grid(7)
assert sum(1 for _ in tableaux(l7,m7,v7))==18
for tab7 in tableaux(scale(l7,2),scale(m7,2),scale(v7,2)):
    h2 = G7.hive(scale(l7,2),tab7)
    if not any(x%2 for x in h2[G7.B:]): continue
    sl = G7.npR @ np.array(h2)
    assert min(sl)>=0
    T = np.flatnonzero(sl==0).tolist()
    if G7.A[T,:].rank()==G7.A.cols: break
else:
    raise AssertionError("half-integral seed not recovered")

work = []
for n,G,l,tab in [(7,G7,l7,tab7),
                  (8,Grid(8),tuple(x+2 for x in l7)+(0,),tab7+((2,0,0,0),))]:
    h = S.Matrix(G.hive(scale(l,2),tab))/2
    s = G.R*h
    T = tuple(i for i,x in enumerate(s) if x==0)
    assert min(s)>=0 and G.A[list(T),:].rank()==G.A.cols
    print("seed",n,G.parts(h),"doubled rows",tab,"tight",T,flush=True)
    near = list(adjacent(G,h,T))
    wider = list(dict.fromkeys(covers(G,T)))
    jobs = [(T,"seed")]+[(t,"cover") for t in wider[:8]]+[(t,"pivot") for t in near]
    if wider:
        jobs += [(t,"two releases") for t in islice(covers(G,wider[0]),6)]
    print("rank",n,"one-release faces sampled",len(wider),"adjacent vertices sampled",len(near),flush=True)
    work.append((G,jobs))

stats = Counter()
seen_faces = set()
tested = {}
example = {}
for k in range(max(len(j) for G,j in work)):
    for G,jobs in work:
        if k>=len(jobs) or monotonic()-start>242: continue
        T,kind = jobs[k]
        key = G.n,T
        if key in seen_faces: continue
        seen_faces.add(key)
        L = face_map(G,T)
        if L is None: raise AssertionError("noninjective face")
        if all(x.q==1 for x in L):
            stats[G.n,"integral inverse"]+=1
            continue
        try:
            HB = hilbert(G,L)
        except Budget as e:
            stats[G.n,"unfinished: "+str(e)]+=1
            continue
        frac = [h for h in HB if any(x.q!=1 for x in h)]
        stats[G.n,"completed nonintegral inverse"]+=1
        print("face",G.n,kind,"span",L.cols,"HB",len(HB),"fractional",len(frac),flush=True)
        for h in frac:
            assert min(G.R*h)>=0
            b = G.parts(h)
            if b in tested: continue
            tabs = list(islice(tableaux(*b),4))
            tested[b] = len(tabs)
            stats[G.n,"distinct fractional boundary, capped count "+str(len(tabs))]+=1
            if G.n not in example:
                example[G.n] = b
                print("fractional control",b,"lift",tuple(h[G.B:,0]),
                      "capped unit count",len(tabs),flush=True)
            if len(tabs)==3:
                dim,I = dimension(G,h[:G.B,:],tabs,b[0])
                print("HIT",b,"interior hive coordinates",tuple(h[G.B:,0]),
                      "unit tableaux",tabs,"full dimension",dim,"interior count",I,flush=True)
                m = 2
                while True:
                    count = sum(1 for _ in tableaux(*(scale(a,m) for a in b)))
                    print("dilation",m,"exact count",count,flush=True)
                    if dim<=2 or count>(m+2)*(m+1)//2: break
                    m += 1
                if dim==2: assert count==6+I
print("RESULT",dict(stats),"seconds",round(monotonic()-start,2),flush=True)
```
