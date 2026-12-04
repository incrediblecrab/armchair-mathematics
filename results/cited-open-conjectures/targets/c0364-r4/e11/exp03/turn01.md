```python
from functools import lru_cache
from fractions import Fraction as Q
from itertools import accumulate, zip_longest
from collections import Counter
from math import lcm
import time
import numpy as np
from scipy.optimize import linprog
import sympy as sp

start = time.monotonic()

def conj(p):
    return tuple(sum(x >= j for x in p) for j in range(1, max(p, default=0)+1))

def add(a, b):
    return tuple(x+y for x, y in zip_longest(a, b, fillvalue=0))

def translate(s, t):
    return tuple(add(a, b) for a, b in zip(s, t))

def transpose(s):
    return tuple(map(conj, s))

def swap(s):
    return s[1], s[0], s[2]

def data(s):
    l, m, v = s
    n = len(v)
    l = l + (0,)*(n-len(l))
    return m, tuple(b-a for a,b in zip(l,v)), tuple(a-b for a,b in zip(l,l[1:]))

def tableaux(s, limit=5):
    m, w, g = data(s)
    n, k = len(w), len(m)
    zero = (0,)*k
    assert min(w) >= 0 and sum(w) == sum(m)

    @lru_cache(None)
    def visit(i, used, prev):
        if i == n:
            return ((),) if used == m else ()
        cap = [min(m[j]-used[j], used[j-1]-used[j]) if j else m[0]-used[0]
               for j in range(k)]
        tail = [0]*(k+1)
        for j in reversed(range(k)):
            tail[j] = tail[j+1]+cap[j]
        if tail[0] < w[i]:
            return ()
        ceilings = [g[i-1]+p for p in (0, *accumulate(prev[:-1]))] if i else [w[i]]*k
        row = [0]*k
        out = []
        def fill(j, left):
            if j == k:
                if not left:
                    r = tuple(row)
                    u = tuple(a+b for a,b in zip(used,r))
                    for suffix in visit(i+1, u, r):
                        out.append((r,)+suffix)
                        if len(out) == limit:
                            break
                return
            hi = min(left, cap[j], ceilings[j]-(w[i]-left))
            for val in range(max(0,left-tail[j+1]), hi+1):
                row[j] = val
                fill(j+1, left-val)
                if len(out) == limit:
                    break
        fill(0, w[i])
        return tuple(out)
    result = visit(0, zero, zero)
    visit.cache_clear()
    return result

def heights(X):
    P = [tuple(accumulate(row)) for row in X]
    return tuple(max(b-a for a,b in zip((0,)+p[:-1],q)) for p,q in zip(P,P[1:]))

@lru_cache(None)
def system(n,k):
    # All matrices are integral. Coordinates j>i vanish by the lattice-word rule.
    ij = [(i,j) for i in range(n) for j in range(min(i+1,k))]
    I = np.array([i for i,j in ij])
    J = np.array([j for i,j in ij])
    F = np.array([I==i for i in range(n)]+[J==j for j in range(k)],dtype=int)
    A = list(-np.eye(len(ij),dtype=int))
    gap_index = [-1]*len(A)
    for i in range(n):
        for j in range(1,k):
            A.append(((I<=i)&(J==j)).astype(int)-((I<i)&(J==j-1)))
            gap_index.append(-1)
    for i in range(n-1):
        for j in range(k):
            A.append(((I==i+1)&(J<=j)).astype(int)-((I==i)&(J<j)))
            gap_index.append(i)
    return ij,F,np.array(A),gap_index

def integerize(values):
    f = [Q(float(v)).limit_denominator(10**6) for v in values]
    d = lcm(*(v.denominator for v in f))
    return d,np.array([int(v*d) for v in f], dtype=object)

def plane_minor(u,v):
    a = next((i for i,x in enumerate(u) if x),None)
    if a is None:
        return None
    b = next((i for i in range(len(u)) if u[a]*v[i] != v[a]*u[i]),None)
    return None if b is None else (a,b)

def rank_mod(L):
    p = 1009
    B = L.copy()%p
    r = 0
    for j in range(B.shape[1]):
        hits = np.flatnonzero(B[r:,j])
        if not len(hits):
            continue
        i = r+int(hits[0])
        B[[r,i]] = B[[i,r]]
        z = B[r]*pow(int(B[r,j]),-1,p)%p
        B[r+1:] = (B[r+1:]-B[r+1:,j,None]*z)%p
        r += 1
        if r == len(B):
            break
    return r

def exact_test(s, survivors):
    m,w,g = data(s)
    ij,F,A,idx = system(len(w),len(m))
    b = np.array([0 if i<0 else g[i] for i in idx])
    S = np.array([[x[i][j] for i,j in ij] for x in survivors])
    slack = b[:,None]-A@S.T
    assert (slack>=0).all() and (F@S.T==np.array(w+m)[:,None]).all()
    u,v = S[1]-S[0],S[2]-S[0]
    piv = plane_minor(u,v)
    if piv is None:
        return "collinear",None

    def witness(center, den, direction):
        center = np.array(center,dtype=object)
        direction = np.array(direction,dtype=object)
        left = den*b-A@center
        rate = A@direction
        assert min(left)>=0 and not any(F@direction)
        steps = [Q(int(x),int(y)) for x,y in zip(left,rate) if y>0]
        t = min([Q(1)]+steps)/2
        assert t>0
        z = [(Q(int(x))+t*int(y))/den for x,y in zip(center,direction)]
        d = lcm(*(x.denominator for x in z))
        W = np.array([int(x*d) for x in z],dtype=object)
        assert (A@W<=d*b).all() and (F@W==d*np.array(w+m)).all()
        a,c = piv
        det = int(u[a]*v[c]-u[c]*v[a])
        y = W-d*S[0]
        alpha = Q(int(y[a]*v[c]-y[c]*v[a]),det)
        beta = Q(int(u[a]*y[c]-u[c]*y[a]),det)
        plane = all(y[i]==alpha*u[i]+beta*v[i] for i in range(len(y)))
        assert not plane or min(alpha,beta)<0 or alpha+beta>d
        assert d>=2
        return "OUTSIDE",dict(q=d, scaled_nonzero=[(i+1,j+1,z) for (i,j),z in zip(ij,W) if z],
                              pivot=tuple(ij[h] for h in piv),in_plane=plane,
                              scaled_barycentric=(str(alpha),str(beta)))

    for a in range(3):
        h,j = (a+1)%3,(a+2)%3
        if not np.any((slack[:,h]==0)&(slack[:,j]==0)&(slack[:,a]>0)):
            return witness(S[h]+S[j],2,S[h]+S[j]-2*S[a])

    T = A[np.all(slack==0,axis=1)]
    c = T.sum(axis=0)
    # At the barycenter only T can obstruct an infinitesimal motion.
    sol = linprog(c,A_ub=T,b_ub=np.zeros(len(T)),A_eq=F,b_eq=np.zeros(len(F)),
                  bounds=(-1,1),method="highs")
    assert sol.success,sol.message
    _,D = integerize(sol.x)
    assert not any(F@D) and (T@D<=0).all()
    if any(T@D):
        return witness(S.sum(axis=0),3,D)

    # Prove every row of T is forced: positive integral dependence modulo F.
    den,Y = integerize(np.r_[sol.ineqlin.marginals,sol.eqlin.marginals])
    pos = den-Y[:len(T)]
    assert min(pos)>0 and np.all(T.T@pos==F.T@Y[len(T):])
    L = np.vstack((F,T))
    rank = rank_mod(L)
    if rank != len(u)-2:
        K = sp.Matrix(L.tolist()).nullspace()
        a,bp = piv
        for z in K:
            dz = lcm(*(int(t.q) for t in z))
            D = np.array([int(t*dz) for t in z],dtype=object)
            det = int(u[a]*v[bp]-u[bp]*v[a])
            f = D[a]*v[bp]-D[bp]*v[a]
            h = u[a]*D[bp]-u[bp]*D[a]
            if any(det*D-f*u-h*v):
                return witness(S.sum(axis=0),3,D)
        assert len(K)==2
    return "triangle", (len(u),len(T),len(u)-2)

stats = Counter()
seen_tests = {}

def examine(label,s,verbose=False):
    arr = tableaux(s)
    stats["seeds"] += 1
    stats["base "+("5+" if len(arr)==5 else str(len(arr)))] += 1
    if len(arr)!=4:
        if verbose:
            print(label,"base",len(arr),"("+"capped at 5"+")")
        return
    m,w,g = data(s)
    H = [heights(x) for x in arr]
    if verbose:
        print(label,"triple",s,"gaps",g,"heights",H)
        for j,x in enumerate(arr):
            print(" E"+str(j),"/".join(".".join(str(a+1) for a,t in enumerate(row) for _ in range(t)) or "-" for row in x))
    for e in range(4):
        surv = arr[:e]+arr[e+1:]
        for r,oldgap in enumerate(g):
            newgap = H[e][r]-1
            if newgap<max(0,w[r+1]-w[r]) or any(H[j][r]>newgap for j in range(4) if j!=e):
                continue
            assert newgap<oldgap
            l,mu,nu = s
            l = l+(0,)*(len(nu)-len(l))
            diff = oldgap-newgap
            cut = (tuple(x-diff*(i<=r) for i,x in enumerate(l)),mu,
                   tuple(x-diff*(i<=r) for i,x in enumerate(nu)))
            if cut not in seen_tests:
                assert set(tableaux(cut))==set(surv)
                seen_tests[cut] = exact_test(cut,surv)
            status,cert = seen_tests[cut]
            stats[status] += 1
            if verbose or status=="OUTSIDE":
                print(" cut",label,"discard",e,"interface",r+1,"gap",oldgap,"->",newgap,
                      status,cert,flush=True)
            if status=="OUTSIDE":
                print("COUNTEREXAMPLE",cut,"three base rows",surv,flush=True)
                raise SystemExit

near = ((7,5,4,3,3,3,1,0),(6,6,5,2,2),(12,10,5,5,5,5,3,2))
base = ((6,4,4,3,3,3),(6,6,3,3,3,1,1),(9,7,7,7,7,3,3,3))
gp = ((6,1),(5,2),(8,5,1))
other = translate(base,transpose(gp))
seeds = [("near'",transpose(near)),("near",near),("(b+g)'",transpose(other)),("b+g",other)]
for name,s in seeds:
    examine(name,s,True)
    examine("swap "+name,swap(s),True)
print("initial totals",dict(stats),flush=True)

# A reproducible first batch of single Pieri translates, interleaving orientations.
# Generate in the eight-row presentation, then also transpose the *sum*.
for p in range(1,8):
    for q in range(1,8):
        for j in range(max(0,p+q-8),min(p,q)+1):
            t = ((1,)*p,(1,)*q,(2,)*j+(1,)*(p+q-2*j))
            for nm,B in (("near",near),("other",other)):
                V = translate(B,t)
                for tag,U in (("",V),("'",transpose(V))):
                    for st,X in (("",U),("swap",swap(U))):
                        if time.monotonic()-start>210:
                            print("stopped before",nm,p,q,j,tag,st,"totals",dict(stats),
                                  "distinct cuts",Counter(z[0] for z in seen_tests.values()),flush=True)
                            raise SystemExit
                        examine((nm,p,q,j,tag,st),X)
print("finished all Pieri translates; totals",dict(stats),"distinct cuts",
      Counter(z[0] for z in seen_tests.values()),flush=True)
```
