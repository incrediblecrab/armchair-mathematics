```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import itertools as it
import math
import time
from collections import Counter
from fractions import Fraction as F
import numpy as np
from scipy.linalg import solve_triangular
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

start = time.monotonic()
rng = np.random.default_rng(2460401)
S = np.array([(1,)+s for s in it.product((-1,1), repeat=5)], dtype=np.int64)
patterns = [(0,0,0,0,1,1),(0,0,1,1,1,1),(0,1,1,1,1,2),
            (1,1,1,1,1,1),(1,1,1,1,1,3),(1,1,1,1,2,2),(1,1,1,2,2,3)]
rr = set()
for h in patterns:
    for a in set(it.permutations(h)):
        nz = np.flatnonzero(a)
        for t in it.product((-1,1), repeat=len(nz)-1):
            v = list(a)
            for i,sgn in zip(nz[1:],t):
                v[i] *= sgn
            rr.add(tuple(v))
R = np.array(sorted(rr), dtype=np.int64)
A = abs(S@R.T)
assert A.shape==(32,3254)
Ac = csc_matrix(A.astype(float))
idx = {tuple(h):i for i,h in enumerate(R)}
E = np.eye(6,dtype=int)
pairs = np.array([(idx[tuple(E[i]+E[j])],idx[tuple(E[i]-E[j])])
                  for i,j in it.combinations(range(6),2)])
pairset = {tuple(sorted(v)) for v in pairs}

def unit(x):
    return x/np.linalg.norm(x,axis=-1,keepdims=True)
def frame():
    return np.linalg.qr(rng.normal(size=(3,3)))[0]
def instance(k):
    family = k%5
    mode = (k//5)%6
    t = int(rng.integers(8,95))
    spectra = [np.sort(rng.integers(10,101,3))[::-1],
               [100,rng.integers(35,101),rng.integers(1,12)],
               rng.integers(90,111,3),[100,t,max(1,t+rng.integers(-4,5))],
               [200,rng.integers(2,31),rng.integers(1,21)],
               [37]*3 if (k//30)%2==0 else rng.integers(3,201,3)]
    d = np.array(spectra[mode], dtype=np.int64)
    d //= math.gcd(*d)
    eps = 10**rng.uniform(-2.8,-0.45)
    if family<3:
        u = []
        for j in range(3):
            th = rng.uniform(0,np.pi)
            if family==0:
                Q = np.eye(3)[:,:2]
            elif family==1:
                az = j*np.pi/3+rng.uniform(-0.15,0.15)
                Q = np.array([[1.,0.],[0.,np.cos(az)],[0.,np.sin(az)]])
            else:
                Q = frame()[:,:2]
            f,g = (Q@[[np.cos(th),-np.sin(th)],[np.sin(th),np.cos(th)]]).T
            a,b = np.linalg.norm(d*f),np.linalg.norm(d*g)
            u.extend([unit(a*f+b*g),unit(a*f-b*g)])
        u = np.array(u)+eps*rng.normal(size=(6,3))
    elif family==3:
        phi = (1+np.sqrt(5))/2
        u = np.array([np.roll([0.,1.,t*phi],j) for j in range(3) for t in (-1,1)])
        u = unit(u)@frame()+eps*rng.normal(size=(6,3))
    else:
        u = rng.normal(size=(6,3))
    K = int(rng.choice([64,128,256,512]))
    x = unit(u)
    x *= np.where(x[:,2:]>=0,1,-1)
    p,q = np.rint(K*x[:,:2]/(1+x[:,2:])).astype(np.int64).T
    g = np.column_stack((2*K*p,2*K*q,K*K-p*p-q*q,K*K+p*p+q*q))
    g //= np.gcd.reduce(abs(g),axis=1)[:,None]
    assert np.array_equal((g[:,:3]**2).sum(axis=1),g[:,3]**2)
    return g,d
def lp(b):
    ans = linprog(-b,A_ub=Ac,b_ub=np.ones(32),method="highs-ds")
    if not ans.success:
        raise RuntimeError(ans.message)
    return ans

def modular_rank(a,p):
    a = a.copy().astype(np.int64)%p
    r = 0
    for j in range(a.shape[1]):
        piv = np.flatnonzero(a[r:,j])
        if len(piv):
            i = r+int(piv[0])
            a[[r,i]] = a[[i,r]]
            a[r] = a[r]*pow(int(a[r,j]),-1,p)%p
            a[r+1:] = (a[r+1:]-a[r+1:,j:j+1]*a[r])%p
            r += 1
    return r

P = 1<<80
def exact_gap(g,d,J,iw,den):
    l = math.lcm(*map(int,g[:,3]))
    X = np.array([[int(a)*int(j)*(l//int(row[3])) for a,j in zip(row,d)]
                  for row in g],dtype=object)
    inds = np.unique(np.r_[J,pairs.ravel()])
    sq = ((R[inds]@X)**2).sum(axis=1)
    f = {i:math.isqrt(int(x)*P*P//(l*l*int(d@d))) for i,x in zip(inds,sq)}
    low = F(sum(int(t)*f[i] for i,t in zip(J,iw)),den*P)
    upper_pair = F(max(f[i]+f[j]+2 for i,j in pairs),2*P)
    return low-upper_pair,low

verts = {}
wins = []
def retain(ans,k,g,d,b,C,perturbed):
    J = np.flatnonzero(ans.x>1e-8)
    if tuple(J) in pairset:
        return
    ws = tuple(F(float(x)).limit_denominator(10**6) for x in ans.x[J])
    key = tuple(zip(map(int,J),ws))
    val = float(b[J]@ans.x[J])
    if key not in verts:
        den = math.lcm(*(w.denominator for w in ws))
        iw = np.array([int(w*den) for w in ws],dtype=np.int64)
        N = R[J].T*iw
        scores = abs(S@N).sum(axis=1)
        assert max(scores)==den and min(iw)>0
        T = A[np.ix_(np.flatnonzero(scores==den),J)]
        if modular_rank(T,1009)!=len(J) and modular_rank(T,10007)!=len(J):
            import sympy as sp
            assert sp.Matrix(T).rank()==len(J)
        verts[key] = [N,den,iw,k,g,d,val-C]
    if val-C>verts[key][-1]:
        verts[key][3:] = [k,g,d,val-C]
    if not perturbed and val-C>1e-8:
        N,den,iw = verts[key][:3]
        gap,low = exact_gap(g,d,J,iw,den)
        assert gap>0
        wins.append((gap,low,k,key,g,d))

for k in range(1500):
    g,d = instance(k)
    U = g[:,:3]/g[:,3:]
    b = np.linalg.norm((R@U)*d,axis=1)/np.linalg.norm(d)
    C = float(b[pairs].sum(axis=1).max()/2)
    retain(lp(b),k,g,d,b,C,False)
    if k%3==0:
        tau = (1e-5,.002,.015,.05)[(k//3)%4]
        noise = rng.uniform(-1,1,len(b))
        if (k//12)%2:
            noise[pairs.ravel()] -= 1
        retain(lp(b*(1+tau*noise)),k,g,d,b,C,True)

print("replayed exact vertices",len(verts),"strict L>C witnesses by family",
      dict(Counter(x[2]%5 for x in wins)),flush=True)
print("exact: for every strict witness L-C >",int(min(x[0] for x in wins)*10**12),"/10^12")
for gap,low,k,key,g,d in sorted(wins,key=lambda x:-x[1])[:2]:
    N,den,iw = verts[key][:3]
    print("high-value strict witness: k =",k,"integer diag before Frobenius normalization",
          d.tolist(),"U numerator triples and row denominator",g.tolist(),
          "columns of integer matrix",N.T.tolist(),"beta_C",den,
          "32 scores",abs(S@N).sum(axis=1).tolist(),
          "projected ratio >",int(low*10**12),"/10^12; exceeds C by >",
          int(gap*10**12),"/10^12",flush=True)
print("LP seconds",round(time.monotonic()-start,1),flush=True)

# Unrestricted elliptope maximization. Each result includes a feasible Gram
# and a numerical upper bound from the diagonal semidefinite dual.
def gram_sdp(Q):
    n = len(Q)
    Q = (Q+Q.T)*.5
    scale = np.linalg.norm(Q,2)
    if not scale:
        return np.eye(n),0.
    Q = Q/scale
    _,u = np.linalg.eigh(Q)
    s = np.where(u[:,-1]>=0,1.,-1.)
    for _ in range(4):
        changed = False
        for i in range(n):
            if s[i]*(Q[i]@s)-Q[i,i]<-1e-14:
                s[i] *= -1
                changed = True
        if not changed:
            break
    v = s*(Q@s)
    mineig = np.linalg.eigvalsh(np.diag(v)-Q)[0]
    if mineig>=-2e-10:
        return np.outer(s,s),n*max(0.,-mineig)*scale

    I = np.eye(n)
    y = np.sum(abs(Q),axis=1)+1
    for mu in (.25,.025,.0025,.00025,.000025,2.5e-6,2.5e-7,2.5e-8):
        for _ in range(35):
            l = np.linalg.cholesky(np.diag(y)-Q)
            li = solve_triangular(l,I,lower=True,check_finite=False)
            inv = li.T@li
            grad = 1-mu*np.diag(inv)
            if np.linalg.norm(grad,np.inf)<1e-6:
                break
            dy = np.linalg.solve(mu*(inv**2),-grad)
            slope = grad@dy
            if -slope<1e-16*mu:
                break
            eig = np.linalg.eigvalsh((li*dy)@li.T)
            step = min(1.,-.97/eig[0]) if eig[0]<0 else 1.
            for _ in range(50):
                if step*dy.sum()-mu*np.log1p(step*eig).sum()<=.05*step*slope:
                    break
                step *= .5
            y += step*dy
    l = np.linalg.cholesky(np.diag(y)-Q)
    li = solve_triangular(l,I,lower=True,check_finite=False)
    X = li.T@li
    a = np.sqrt(np.diag(X))
    X = X/a[:,None]/a
    return X,max(0.,(y.sum()-np.sum(Q*X))*scale)

def rational_rows(G,K=10**9):
    import sympy as sp
    e,v = np.linalg.eigh((G+G.T)/2)
    U = unit(v*np.sqrt(np.maximum(0,e)))
    rows = []
    for x in U:
        sg = 1 if x[-1]>=0 else -1
        x = sg*x
        p = [int(round(K*t/(1+x[-1]))) for t in x[:-1]]
        p2 = sum(t*t for t in p)
        den = K*K+p2
        a = [sg*2*K*t for t in p]+[sg*(K*K-p2)]
        assert sum(t*t for t in a)==den**2
        rows.append([sp.Rational(t,den) for t in a])
    return sp.Matrix(rows)

ordered = sorted(verts.values(),key=lambda x:-x[-1])
reached = np.zeros(len(ordered),bool)
best = np.full(len(ordered),-np.inf)
maxres = 0.
done = Counter()
stops = Counter()
for seed in range(3):
    for j,(N,den,iw,k,g,d,gap) in enumerate(ordered):
        if time.monotonic()-start>267:
            break
        M = N.astype(float)/den
        U = g[:,:3]/g[:,3:]
        if seed==1:
            U = unit(rng.normal(size=(6,3)))
        if seed==2:
            U = unit(U+.3*rng.normal(size=(6,3)))
        GA = U@U.T
        old = -1.
        for rep in range(22):
            GB,rb = gram_sdp(M.T@GA@M)
            GA,ra = gram_sdp(M@GB@M.T)
            maxres = max(maxres,ra,rb)
            val = float(np.sum(GA*(M@GB@M.T)))
            best[j] = max(best[j],val)
            if val>1+1e-10:
                import sympy as sp
                Uq,Vq = rational_rows(GA),rational_rows(GB)
                F2 = sum(t*t for t in (Uq.T*sp.Matrix(N)*Vq))
                cs = abs(S@N).sum(axis=1)
                if F2>int(max(cs))**2:
                    print("EXACT COUNTEREXAMPLE:",N.tolist(),"U",Uq.tolist(),"V",Vq.tolist(),
                          "classical scores",cs.tolist(),"Frob squared",F2,flush=True)
                    raise SystemExit(0)
            if abs(val-old)<1e-9:
                break
            old = val
        done[seed] += 1
        stops[(seed,"near 1" if abs(val-1)<1e-7 else "below")] += 1
        if abs(val-1)<1e-7:
            reached[j] = True
    print("Gram starts",dict(done),"vertices tested",int(np.isfinite(best).sum()),
          "max squared ratio",float(best.max()),"number ever near 1",int(reached.sum()),
          "max one-SDP numerical gap",maxres,"stops",dict(stops),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if done[seed]<len(ordered):
        break
```
