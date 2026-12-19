```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools, math, hashlib
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

ids = [30634833351840,34200469184608,7685817117440,30189285018368,
       34827193719376,24993994715296,34895842926592,12640918092544,
       24098502716160,16214868249344]
# Coordinates: w[0:10], upper triangle of Q, p. Everything in [-1,1].
pairs = list(itertools.combinations_with_replacement(range(10), 2))
idx = {(i,j):10+t for t,(i,j) in enumerate(pairs)}
I = np.eye(66, dtype=np.int64)
W = I[:10]
P = I[-1]
Q = np.array([[I[idx[min(i,j),max(i,j)]] for j in range(10)] for i in range(10)])
Z = np.zeros(66,dtype=np.int64)

def test(gid):
    A = np.zeros((10,10),dtype=np.int64)
    for j in range(10):
        for i in range(j):
            A[i,j] = A[j,i] = (gid >> (j*(j-1)//2+i)) & 1
    F = np.einsum("ik,kjl->ijl",A,Q)  # (AQ)_ij
    G = np.einsum("ikl,jk->ijl",F,A)  # (AQA)_ij
    N = [sum(1<<int(j) for j in np.flatnonzero(row)) for row in A]
    tris = [sum(1<<i for i in t) for t in itertools.combinations(range(10),3)
            if all(A[i,j] for i,j in itertools.combinations(t,2))]
    tf = [t for t in range(1024) if not any(t&b == b for b in tris)]
    rows, rhs, keys = [], [], set()
    def add(a,b=0):
        a = np.asarray(a,dtype=np.int64)
        # Keep the first copy and its position for deterministic certificate IDs.
        key=(a.tobytes(),int(b))
        if key in keys: return
        keys.add(key); rows.append(a); rhs.append(int(b))
    def eq(a,b=0): add(a,b); add(-a,-b)
    def psd(v,neg):
        coef = sum((int(x*y)*(1 if i==j else 2)*Q[i,j]
                    for i,x in enumerate(v) if x for j,y in enumerate(v)
                    if y and i<=j), Z.copy())
        add(coef-sum((int(x*x)*W[i] for i,x in enumerate(v) if x),Z.copy())
            if neg else -coef)
    def normcut(i,y,L):
        # ||row_i(H)||_w^2=p, H_ij=(AQ)_ij/w_j:
        # use 2<y,H_i>_w-||y||_w^2 <= p with rational y/L.
        add(2*L*(y@F[i]) - (y*y)@W - L*L*P)
    eq(W.sum(axis=0),1)
    for i in range(10):
        add(-W[i])
        eq(G[i,i]-P)
        # Conditional on p>=4/9: H_ii >= p/rho >= 2/3.
        # Weighted Wilf rho<=2/3 follows on integers by blow-up, then continuity.
        add(2*W[i]-3*F[i,i])
        add(4*(W.sum(axis=0)+W[i])-9*(A[i]@W))
        for t in tf:
            if (t>>i)&1: continue
            s=sum((F[i,j] for j in range(10) if t>>j&1),Z.copy())
            add(s-P); add(-s-P)
        for j in range(i+1):
            for sign in ((1,) if i==j else (1,-1)):
                v=np.zeros(10,dtype=np.int64);v[i]=1;v[j]=sign
                psd(v,False);psd(v,True)
    base=len(rows)
    bounds=[(-1,1)]*66
    c=-P.astype(float)
    trail=[]
    for step in range(34):
        H=csr_matrix(np.array(rows)); b=np.array(rhs,dtype=np.int64)
        r=linprog(c,A_ub=H,b_ub=b,bounds=bounds,method="highs")
        if not r.success:
            print(gid,"solver",r.status,r.message,flush=True)
            return
        upper=-r.fun
        if step in (0,2,6,14,33):trail.append((step,round(upper,8)))
        if upper<4/9-1e-8:
            # Farkas upper certificate: all rows and multipliers integral;
            # bound the residual objective on the entire box, not just at r.x.
            L=10**9
            y=np.rint(L*np.maximum(0,-r.ineqlin.marginals)).astype(np.int64)
            nz=np.flatnonzero(y)
            residual=[L*int(k) for k in P]
            num=0
            active=[]
            for j in nz:
                u=int(y[j]); num+=u*int(b[j]);row=rows[j]
                for h in np.flatnonzero(row): residual[h]-=u*int(row[h])
                active.append((int(j),u))
            num+=sum(map(abs,residual))
            if 9*num<4*L:
                g=math.gcd(num,L)
                print(gid,"CERT",num//g,L//g,"round",step,"base",base,
                      "active",len(active),"trail",trail,flush=True)
                if step==0 and gid==ids[0]:print("first multipliers",active,flush=True)
                return
        old=len(rows);x=r.x;w=x[:10]
        q=Q@x;f=F@x
        for neg,B in [(False,q),(True,np.diag(w)-q)]:
            val,vec=np.linalg.eigh(B)
            for lam,v in zip(val,vec.T):
                if lam < -1e-8:
                    for L in (12,80):
                        z=np.rint(L*v/max(abs(v))).astype(np.int64)
                        psd(z,neg)
        for i in range(10):
            # Capping only weakens the valid cut; it never assumes w_j>epsilon.
            yy=np.clip(f[i]/np.maximum(w,1e-9),-12,12)
            if 2*yy@f[i]-(yy*yy)@w>upper+1e-8:
                normcut(i,np.rint(48*yy).astype(np.int64),48)
        if len(rows)==old:break
    print(gid,"UNCERTIFIED","base",base,"round",step,"trail",trail,
          "final numerical relaxation",round(upper,8),
          "seed",[int(round(1000*t)) for t in w],flush=True)

for gid in ids:
    test(gid)
```
