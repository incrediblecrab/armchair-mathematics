```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
from itertools import combinations
from time import monotonic
import numpy as np
import sympy as S
from scipy.optimize import linprog, minimize

start = monotonic()
rng = np.random.default_rng(413)
x = S.symbols("x")
Q = S.Rational
hs = [Q(1,25)] + [(4-x)*(x/4)**j for j in range(4)]
ps = [S.Poly(x**2*(1+x)**2*h,x) for h in hs]
coef = np.array([[float(p.nth(i)) for p in ps] for i in range(9)])
h0 = np.array([.04,4.,0,0,0])
cap = np.array([16.,0,0,0,0])
rows, keys = [], []
def add(key,r):
    keys.append(key)
    rows.append(np.asarray(r,dtype=float))
def spectral(key):
    typ = key[0]
    out = []
    for j,(h,p) in enumerate(zip(hs,ps)):
        b = int(j==0)
        if typ == "neg":
            r = h.subs(x,key[1])
        elif typ == "pos":
            r = S.cancel(((1+x)**2*h-b)/(4-x)).subs(x,key[1])
        elif typ == "imb":
            r = Q(4,25)*p.diff().eval(4)-Q(3,5)*h.subs(x,-1)
        else:
            _,k,t = key
            q = Q(k-1,k)
            if k==5 and t==1:
                r = 4*p.diff().eval(4)-20*h.subs(x,0)
            else:
                r = 16*b-p.eval(5*q*t)-(k-1)*p.eval(-5*t/k)-25*q*h.subs(x,0)*t*(1-t)
                if k==5: r /= 1-t
        out.append(r)
    return out
# Build the point cuts by exact polynomial evaluation, including endpoint limits.
for key in ([("imb",)] + [("neg",-Q(5*i,128)) for i in range(65)]
             + [("pos",Q(i,16)) for i in range(65)]
             + [("thin",k,Q(i,64)) for k in range(2,6) for i in range(65)]):
    add(key,spectral(key))

def pack(w,T,D):
    w = np.asarray(w,int)
    keep = w>0
    w = w[keep]
    w //= np.gcd.reduce(w)
    T = np.array(T,int)[np.ix_(keep,keep)]
    # Canonical up to different ordering of equal-mass parts; enough for deduplication.
    order = np.argsort(w,kind="stable")
    T = T[np.ix_(order,order)]
    u = T[np.triu_indices(len(w),1)]
    g = int(np.gcd.reduce(np.r_[D,u]))
    return ("graph",tuple(map(int,w[order])),D//g,tuple(map(int,u//g)))
def unpack(key):
    _,w,D,up = key
    s = len(w)
    T = np.zeros((s,s))
    a,b = np.triu_indices(s,1)
    T[a,b] = T[b,a] = np.array(up)/D
    return np.array(w)/sum(w),T
def graphrow(key):
    w,T = unpack(key)
    s = np.sqrt(w)
    ev = np.linalg.eigvalsh(5*s[:,None]*T*s)
    m = np.sum(ev[:,None]**np.arange(9),axis=0)
    return cap-m@coef-25*(w@(T*(1-T))@w)*h0
def exactgraph(key):
    _,w,D,up = key
    n = len(w)
    T = S.zeros(n)
    for (a,b),v in zip(combinations(range(n),2),up):
        T[a,b] = T[b,a] = Q(v,D)
    W = S.diag(*[Q(v,sum(w)) for v in w])
    B = 5*T*W
    variance = 25*sum(W[i,i]*W[j,j]*T[i,j]*(1-T[i,j])
                      for i in range(n) for j in range(n))
    M = S.eye(n)
    moment = []
    for i in range(9):
        moment.append(S.trace(M))
        if i<8: M=M*B
    return [16*int(j==0)-sum(p.nth(i)*moment[i] for i in range(2,9))
            -variance*h.subs(x,0) for j,(p,h) in enumerate(zip(ps,hs))]

seen = set()
def addgraph(key):
    if key not in seen:
        add(key,graphrow(key))
        seen.add(key)
for k in range(2,6):
    T = np.ones((k,k),int)-np.eye(k,dtype=int)
    for a in range(1,7):
        for b in range(1,9):
            if k==5 and a==b: continue
            addgraph(pack([a]*(k-1)+[b],T,1))
for w,D,up in [((9,10,1,22,14),30,(20,30,14,17,30,30,4,18,30,30)),
               ((3,28,2,26,11),30,(11,7,24,27,27,30,23,1,9,13)),
               ((1,1,1,1,1),30,(30,30,29,30,30,30,30,30,30,30))]:
    T = np.zeros((5,5),int)
    a,b = np.triu_indices(5,1)
    T[a,b] = T[b,a] = up
    addgraph(pack(w,T,D))

def lp():
    A = np.array(rows)
    A /= np.maximum(1,np.max(np.abs(A[:,1:]),axis=1)/30)[:,None]
    res = linprog([0,0,0,0,-1],A_ub=np.c_[-A[:,1:],np.ones(len(A))],
                  b_ub=A[:,0],bounds=[(None,None)]*5,method="highs")
    assert res.success,res.message
    active = np.flatnonzero(-res.ineqlin.marginals>1.e-10)
    print("cuts, margin, c:",len(A),res.x[-1],res.x[:4],flush=True)
    return np.r_[1,res.x[:4]],res.x[-1],active
def certify(active):
    for sz in range(1,min(5,len(active))+1):
        for ids in combinations(active,sz):
            rs = [exactgraph(keys[j]) if keys[j][0]=="graph" else spectral(keys[j]) for j in ids]
            A = S.Matrix([[1,*r[1:]] for r in rs]).T
            for w in S.linsolve((A,S.Matrix([1,0,0,0,0]))):
                if any(z.free_symbols or z<0 for z in w): continue
                v = sum(t*r[0] for t,r in zip(w,rs))
                if v<0:
                    print("EXACT OBSTRUCTION: weighted slack =",v)
                    for j,t in zip(ids,w): print("cut",keys[j],"weight",t)
                    return True
    return False

def separate(c,iters):
    pc = coef@c
    dc = pc[1:]*np.arange(1,9)
    h = h0@c
    cuts = {}
    top = -np.inf
    for j in range(iters):
        if monotonic()-start>258: break
        k = (2,3,4,5,5,5)[j%6]
        colors = np.arange(k)
        if j%5==4:
            colors = np.r_[colors,rng.integers(0,k,size=rng.integers(1,5))]
        n = len(colors)
        a,b = np.where(np.triu(colors[:,None]!=colors[None,:],1))
        T = np.zeros((n,n))
        def objective(z):
            v = z[:n]
            w = v/v.sum()
            s = np.sqrt(w)
            T[a,b] = T[b,a] = z[n:]
            e,U = np.linalg.eigh(5*s[:,None]*T*s)
            dp = np.polynomial.polynomial.polyval(e,dc)
            F = np.polynomial.polynomial.polyval(e,pc).sum()
            V = T*(1-T)
            F += 25*h*(w@V@w)
            gw = ((U**2)@(dp*e))/w + 50*h*(V@w)
            gv = (gw-gw@w)/v.sum()
            gT = (10*s[a]*s[b]*np.sum(U[a]*U[b]*dp,axis=1)
                  +50*h*w[a]*w[b]*(1-2*T[a,b]))
            return -F,-np.r_[gv,gT]
        z = np.r_[rng.uniform(.1,1,n),rng.uniform(.35,1,len(a))]
        if j%4==0: z[n:]=1
        res = minimize(objective,z,jac=True,method="L-BFGS-B",
                       bounds=[(1.e-7,1)]*n+[(0,1)]*len(a),
                       options={"maxiter":140,"ftol":2.e-13,"gtol":1.e-7})
        excess = -res.fun-16
        top = max(top,excess)
        if excess<2.e-7: continue
        v = res.x[:n]
        T[a,b] = T[b,a] = res.x[n:]
        for D in (4,8,16,32,100,1000):
            key = pack(np.rint(v*D/v.max()).astype(int),np.rint(D*T),D)
            if key in seen: continue
            exc = -graphrow(key)@c
            if exc>max(1.e-8,.4*excess):
                cuts[key]=exc
                break
    return top,sorted(cuts,key=cuts.get,reverse=True)

for cycle in range(16):
    c,margin,active = lp()
    if margin < -1.e-8:
        print("active keys:",[keys[j] for j in active])
        if certify(active): break
    if monotonic()-start>250: break
    top,cuts = separate(c,125 if cycle<7 else 260)
    print("optimized excess, distinct violated cuts, best:",
          top,len(cuts),cuts[0] if cuts else None,flush=True)
    if not cuts:
        print("active keys:",[keys[j] for j in active])
        break
    for key in cuts[:50]: addgraph(key)
```

