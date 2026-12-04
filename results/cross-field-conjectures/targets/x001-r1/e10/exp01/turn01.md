```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import math
import itertools
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

frames = [(1,0), (3,4), (7,24), (12,5), (4,3), (20,21), (24,7)]
H = 1 << 40

def settings(A, B, fs):
    g = A*A+B*B
    rows, cols, U, V = [], [], [], []
    for i,j in fs:
        h = i*i+j*j
        p,q = (i,j),(-j,i)
        x,y = A*A*i*i+B*B*j*j, A*A*j*j+B*B*i*i
        for sign in (1,-1):
            rows.append((p,q,h,x,y,sign))
            U.append((np.sqrt(x)*np.array(p)+sign*np.sqrt(y)*np.array(q))/(h*np.sqrt(g)))
        for v,z in ((p,x),(q,y)):
            cols.append((v,z))
            V.append(np.array([A*v[0],B*v[1]])/np.sqrt(z))
    bounds = []
    for p,q,h,x,y,sign in rows:
        for v,z in cols:
            lo = hi = 0
            for w,s,rad in ((p,1,x),(q,sign,y)):
                coef = s*(A*A*w[0]*v[0]+B*B*w[1]*v[1])
                n = math.isqrt((H*H*rad)//z)
                exact = n*n*z == H*H*rad
                a,b = coef*n, coef*(n+int(not exact))
                lo += min(a,b)
                hi += max(a,b)
            bounds.append((F(lo,H*h*g),F(hi,H*h*g)))
    C = np.array([float((a+b)/2) for a,b in bounds])
    return np.array(U), np.array(V), C, bounds

def signs(n, gauge=False):
    a = 1-2*((np.arange(1 << (n-int(gauge)))[:,None] >> np.arange(n)) & 1)
    return a.astype(np.int8)

def thresholds(rows):
    ang = np.arctan2(rows[:,1],rows[:,0])
    cuts = np.sort((ang+np.pi/2)%np.pi)
    mid = (cuts+np.r_[cuts[1:],cuts[0]+np.pi])/2
    ss = np.where(np.cos(mid[:,None]-ang)>0,1,-1).astype(np.int8)
    return np.unique(ss*ss[:,0,None],axis=0)

def pack(pool,s,t):
    v = np.outer(s,t).astype(np.int8).ravel()
    pool[v.tobytes()] = v

def initpool(k,U,V):
    pool = {}
    free = signs(k)
    for side,rows in enumerate((U,V)):
        ss = signs(2*k,True) if k <= 3 else thresholds(rows)
        for s in ss:
            eq = s[::2] == s[1::2]
            t = np.empty((len(free),2*k),np.int8)
            t[:,::2] = np.where(eq,s[::2],free)
            t[:,1::2] = np.where(eq,free,s[::2])
            for b in t:
                pack(pool,*( (s,b) if side==0 else (b,s) ))
        if k <= 3:
            break
    return pool

def price(D,S):
    field = S @ D
    eq = S[:,::2] == S[:,1::2]
    choices = np.where(field>=0,1,-1).astype(np.int8)
    choices[:,::2] = np.where(eq,S[:,::2],choices[:,::2])
    choices[:,1::2] = np.where(eq,choices[:,1::2],S[:,::2])
    val = (field*choices).sum(axis=1)
    return val, choices

def certify(res, Z, Q, cb):
    # F0=Q/2 is the uniform face barycenter. Under uniform face assignments
    # Cov(vec Z) has positive eigenvalues >= 1/2: diagonal-block covariance
    # is I-qq'/4; opposite cross blocks couple with singular values 1/2.
    # Thus F0+r is local for tangent r with 2*N^2*maxabs(r)<=1, by tilting
    # uniform weights by 1+<Cov^+ r,Z-F0>. All calculations below are rational.
    m = np.maximum(0,np.floor(res.x[1:]*H)).astype(np.int64)
    if m.sum() > H:
        m[np.argmax(m)] -= m.sum()-H
    idx = np.flatnonzero(m)
    T = m[idx] @ (2*Z[idx].astype(np.int64)-Q)
    ell = F(round(res.x[0]*H),H)
    err = max(abs(ell*(b-F(int(q),2))-F(int(t),2*H))
              for (lo,hi),q,t in zip(cb,Q,T) for b in (lo,hi))
    rad = ell/(1+2*len(Q)*err)
    return math.floor(rad*(1<<24)), len(idx), err

def run(k,A,B):
    fs = frames[:k]
    N = 2*k
    U,V,C,cb = settings(A,B,fs)
    Q = np.kron(np.eye(k,dtype=np.int8),np.array([[1,1],[1,-1]],np.int8)).ravel()
    keep = np.ones(N*N,bool)
    keep[(np.arange(k)*2+1)*(N+1)] = False
    center = Q/2
    pool = initpool(k,U,V)
    S = signs(N,True)
    for it in range(7):
        Z = np.array(list(pool.values()))
        # Missing probability is assigned to the uniform face barycenter.
        X = (Z[:,keep]-center[keep]).T
        E = np.column_stack((-(C-center)[keep],X))
        r = linprog(np.r_[-1.,np.zeros(len(Z))],
                    A_ub=np.r_[0.,np.ones(len(Z))][None,:],b_ub=[1.],
                    A_eq=E,b_eq=np.zeros(X.shape[0]),bounds=(0,None),
                    method="highs-ds",options={"time_limit":12.})
        if not r.success:
            print("LP unfinished",k,A,B,it,r.message,flush=True)
            return
        L,supp,err = certify(r,Z,Q,cb)
        if L >= 1<<24:
            print("EXACT LOCAL",k,(A,B),"radial lower bound",f"{L}/16777216",
                  "atoms",supp,"pricing rounds",it,flush=True)
            return
        D = np.zeros(N*N)
        D[keep] = r.eqlin.marginals
        vals, partners = price(D.reshape(N,N),S)
        if np.dot(C,D) > vals.max()+1.e-9:
            for den in (16,256,4096,65536,1<<22):
                I = np.rint(D*den).astype(np.int64)
                vv,_ = price(I.reshape(N,N),S)
                gamma = int(vv.max())
                lb = sum(int(a)*(lo if a>=0 else hi) for a,(lo,hi) in zip(I,cb))
                if lb>gamma:
                    print("EXACT FACE SEPARATOR",k,A,B,fs,"gamma",gamma,
                          "gap lower bound",lb-gamma,"D",I.reshape(N,N).tolist(),flush=True)
                    return
        old = len(pool)
        for j in np.argsort(vals)[::-1][:max(80,N*N)]:
            pack(pool,S[j],partners[j])
        if len(pool)==old:
            break
    print("UNRESOLVED",k,(A,B),"last restricted numerator",L,"/16777216",flush=True)

for k in range(3,8):
    for A,B in ((4,3),(5,1)):
        run(k,A,B)
```
