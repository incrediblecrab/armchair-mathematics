```python
from collections import Counter
from hashlib import sha256
from math import comb
from time import monotonic
import numpy as np
import sympy as sp
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

# Solve the ordinary *integer* enumerator problem. For a fixed rank all 74
# moment pairs have the very same lattice of moves: eliminate its equalities
# once, not once per partition. A solver status never counts as a certificate.
start = monotonic()
P = [(a,b,30-a-b) for a in range(11) for b in range(a,(30-a)//2+1)
     if (b-a)%3 == (30-2*a-b)%3 == 0]
i2,i3,it = map(P.index,[(1,1,28),(0,3,27),(0,15,15)])
v = [comb(30,a)*comb(30-a,b) for a,b,c in P]
profiles = np.array(P)
def trace(p):
    u = np.zeros((31,31),dtype=np.int64)
    w = u.copy()
    u[0,0] = 1
    for j,k in enumerate(p):
        for _ in range(k):
            rot = ((u,w),(-w,u-w),(w-u,-u))
            U,W = u.copy(),w.copy()
            U[1:] += rot[j][0][:-1]
            W[1:] += rot[j][1][:-1]
            U[:,1:] += rot[-j][0][:,:-1]
            W[:,1:] += rot[-j][1][:,:-1]
            u,w = U,W
    return list(map(int,(2*u-w)[profiles[:,1],profiles[:,2]]))
M = sp.Matrix([v]+[trace(p) for p in P[1:]]).T
assert len(P)==36 and trace(P[0])==[2*x for x in v]

def parts(n,lo=1,p=(),odds=0):
    if not n:
        if odds>=20: yield p
        return
    if odds+n//lo>=20:
        for m in range(lo,n+1):
            yield from parts(n-m,m,p+(m,),odds+m%2)
ps = sorted(parts(30),key=lambda p:(-max(p),p))
assert len(ps)==74
def moments(p):
    return sum(m*(m-1) for m in p),sum(comb(m,3) for m in p)

# Row basis B for all integral x such that Mx is divisible by 3**j.
bases = {}
B = sp.eye(36)
for j in range(7):
    Z = M*B.T
    assert all(x%3**j==0 for x in Z)
    A = np.array([int(x//3**j%3) for x in Z],dtype=np.int64).reshape(36,36)
    piv = []
    for k in range(36):
        r = len(piv)
        ids = np.flatnonzero(A[r:,k])
        if not len(ids): continue
        i = r+ids[0]
        A[[r,i]] = A[[i,r]]
        A[r] = A[r]*A[r,k]%3
        f = A[:,k].copy()
        f[r] = 0
        A = (A-f[:,None]*A[r])%3
        piv.append(k)
    K = sp.eye(36)
    for i,k in enumerate(piv):
        K[k,k] = 3
        for t in range(36):
            if t not in piv:
                K[t,k] = (1-int(A[i,t]))%3-1
    B = (K*B).lll()
    if j+1>=5:
        bases[j+1] = B
print("integrality lattice bases ready",round(monotonic()-start,1),flush=True)

def prepare(d):
    B = bases[d]
    q = 3**d
    rows = [sp.eye(36).row(0)]+[M.row(i) for i in [0,i2,i3,it]]
    V = sp.Matrix.vstack(*rows)
    pivots = []
    for row in rows:
        h = list(B*row.T)
        live = [i for i,x in enumerate(h) if x]
        assert live
        while len(live)>1:
            k = min(live,key=lambda i:abs(h[i]))
            for i in live:
                if i==k: continue
                z = (2*h[i]+h[k])//(2*h[k])
                if z:
                    B[i,:] = B.row(i)-z*B.row(k)
                    h[i] -= z*h[k]
            live = [i for i in live if h[i]]
        k = live[0]
        s = 1 if h[k]>0 else -1
        pivots.append((s*h[k],s*B.row(k)))
        B = B[:k,:].col_join(B[k+1:,:]).lll()
    L = B
    D = M*L.T/q
    assert V*L.T==sp.zeros(5,31) and all(t.is_Integer for t in D)
    A = np.array(L.T.col_join(D),float)
    active = np.any(A!=0,axis=1)
    scale = np.linalg.norm(A[active],axis=1)
    A = A[active]/scale[:,None]
    return V,pivots,L,active,scale,A

rng = np.random.default_rng(413606)
def find(d,p,data,seconds):
    q = 3**d
    V,pivots,L,active,scale,A = data
    u,w = moments(p)
    target = [1,q,q*u,q*w,0]
    x = sp.zeros(1,36)
    for i,(g,b) in enumerate(pivots):
        delta = target[i]-(V.row(i)*x.T)[0]
        if delta%g: return "empty integral fiber",None
        x += (delta//g)*b
    assert list(V*x.T)==target
    z = np.linalg.lstsq(np.array(L.T,float),np.array(x.T,float),rcond=None)[0]
    x -= sp.Matrix([[int(round(t)) for t in z[:,0]]])*L
    y = M*x.T/q
    assert all(t.is_Integer for t in y)
    b = -np.array(list(x)+list(y),float)
    assert np.all(b[~active]<=0)
    b = b[active]/scale

    def verify(z):
        h = x+sp.Matrix([[int(t) for t in z]])*L
        if min(h)<0: return None
        numer = M*h.T
        if min(numer)<0: return None
        assert h[0]==1 and sum(h[1:])==q//2
        assert all(t%q==0 for t in numer)
        assert [numer[i]//q for i in [0,i2,i3,it]]==[1,u,w,0]
        return tuple(map(int,h))

    # Round near an interior point before trying integer branching.
    r = linprog(np.r_[np.zeros(31),-1.],A_ub=np.c_[-A,np.ones(len(b))],
                b_ub=-b,bounds=[(None,None)]*32,method="highs")
    if not r.success:
        return "LP not certified",None
    center = r.x[:31]
    Z = np.floor(center[:,None]+rng.random((31,256))).astype(np.int64)
    Z[:,0] = np.rint(center).astype(np.int64)
    valid = np.flatnonzero(np.min(A@Z-b[:,None],axis=0)>=-1.e-7)
    for j in valid:
        hv = verify(Z[:,j])
        if hv is not None: return "exact witness",hv

    z0 = Z[:,0]
    r = milp(np.zeros(31),integrality=np.ones(31),bounds=Bounds(-np.inf,np.inf),
             constraints=LinearConstraint(A,b-A@z0,np.inf),
             options={"time_limit":seconds,"mip_rel_gap":0.0})
    if r.x is not None:
        hv = verify(z0+np.rint(r.x).astype(np.int64))
        if hv is not None: return "exact witness",hv
    return "integer search unresolved",None

data = {d:prepare(d) for d in (7,6,5)}
witness = {}
status = {}
for d in (7,6,5):
    for p in ps:
        if monotonic()-start>235: break
        s,h = find(d,p,data[d],0.8)
        status[d,p] = s
        if h is not None: witness[d,p] = h
    print("first pass rank",d,Counter(status.get((d,p),"not run") for p in ps),
          "elapsed",round(monotonic()-start,1),flush=True)
for d in (7,6,5):
    for p in ps:
        if monotonic()-start>269: break
        if status.get((d,p)) not in (None,"integer search unresolved"): continue
        s,h = find(d,p,data[d],2.0)
        status[d,p] = s
        if h is not None: witness[d,p] = h
    found = [p for p in ps if (d,p) in witness]
    print("rank",d,"exact formal witnesses by odd count",
          sorted(Counter(sum(m%2 for m in p) for p in found).items()),
          "statuses",Counter(status.get((d,p),"not run") for p in ps),flush=True)
    if found:
        digest = sha256(repr([(p,witness[d,p]) for p in found]).encode()).hexdigest()
        p = min(found,key=lambda p:(max(p),-len(p)))
        print("digest",digest,"example multiplicities",dict(Counter(p)),
              "projective profile counts",witness[d,p],flush=True)
```
