```python
import numpy as np
from math import gcd
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

r = (0, 1, 2, 2)

def comps(t):
    return [(a,b,c,t-a-b-c) for a in range(t+1)
            for b in range(t-a+1) for c in range(t-a-b+1)]

def swap(key):
    (a,b,c,d), i = key
    return (a,b,d,c), {2:3, 3:2}.get(i,i)

def pencil(B, sign):
    # Eliminate c[u,1] (zero-based indexing). u[1] is never zero.
    keys = [(b,i) for b in comps(B) for i in (0,2,3) if r[i]+3*b[i]]
    cols = {key:t for t,key in enumerate(
        key for key in keys if key < swap(key) or (sign == 1 and key == swap(key)))}
    A, C = [], []
    for k in range(1,B+1):
        for a in comps(B-k):
            v = tuple(r[j]+3*a[j] for j in range(4))
            for i in (0,2,3,-1,1):  # -1 is the mixed derivative
                if i >= 0 and not v[i]:
                    continue
                key = (a,i)
                if key > swap(key) or (key == swap(key) and sign == -1):
                    continue
                row, slope = [0]*len(cols), [0]*len(cols)
                for j in range(4):
                    b = tuple(a[t]+k*(t==j) for t in range(4))
                    u = tuple(r[t]+3*b[t] for t in range(4))
                    h = j if i == -1 else i
                    terms = ([(h,u[1])] if h != 1 else
                             [(t,-u[t]) for t in (0,2,3) if u[t]])
                    for t,z in terms:
                        src = (b,t)
                        rep = min(src,swap(src))
                        if rep not in cols:
                            continue
                        w = z if src == rep else sign*z
                        row[cols[rep]] += w
                        slope[cols[rep]] += v[j]*w
                A.append(row)
                C.append(slope)
    return np.array(A,dtype=np.int64), np.array(C,dtype=np.int64)

def pivots(M,p=1009):
    M = M.copy() % p
    m,n = M.shape
    labels = list(range(m))
    P = []
    det = 1
    for j in range(n):
        k = len(P)
        hits = np.flatnonzero(M[k:,j])
        if not len(hits):
            continue
        t = k+int(hits[0])
        M[[k,t]] = M[[t,k]]
        labels[k],labels[t] = labels[t],labels[k]
        v = int(M[k,j])
        det = det*v % p  # in the reported row and column order
        f = M[k+1:,j:j+1]*pow(v,-1,p) % p
        M[k+1:,j:] = (M[k+1:,j:] - f*M[k,j:]) % p
        P.append(j)
    return labels[:len(P)], P, det

def primitive(X):
    for j in range(X.shape[1]):
        g = 0
        for x in X[:,j]:
            g = gcd(g,x)
            if g == 1:
                break
        if g > 1:
            X[:,j] //= g
    return X

def run(B,sign):
    A,C = pencil(B,sign)
    R,P,det0 = pivots(A)
    m,n = A.shape
    s = len(P)
    F = [j for j in range(n) if j not in P]
    R1,P1,det1 = pivots(A+C)
    print("B,sign,shape,rank_mod_at_0,rank_mod_at_1,det0:",
          B,sign,(m,n),s,len(P1),det0,flush=True)
    if s == n:
        print("FULL COLUMN RANK at zero and formally",flush=True)
        return
    A,C = A.astype(object),C.astype(object)
    W = DomainMatrix.from_list(A[np.ix_(R,P)].tolist(),ZZ).to_sparse()
    inv,d = W.inv_den()
    Z = np.array([[int(x) for x in row] for row in inv.to_list()],dtype=object)
    d = int(d)
    H = np.zeros((n,len(F)),dtype=object)
    H[P,:] = -Z @ A[np.ix_(R,F)]
    H[F,:] = d*np.eye(len(F),dtype=object)
    H = primitive(H)
    assert not (A@H).any()  # exact classical rank upper bound
    if len(P1)>s:
        print("JUMP at q=1 mod 1009; pivot rows, columns, determinant:",
              R1,P1,det1,flush=True)
    CH = C@H
    U = -Z@CH[R,:]
    first = A[:,P]@U + d*CH
    if first.any():
        i,j = map(int,np.argwhere(first!=0)[0])
        L = np.zeros(m,dtype=object)
        L[i] = d
        L[R] -= A[i,P]@Z
        assert not (L@A).any() and L@C@H[:,j] == first[i,j]
        print("FIRST-ORDER WITNESS h,L,pairing:",
              H[:,j].tolist(), L.tolist(), first[i,j],flush=True)
        return
    print("exact classical nullity",len(F),"; first-order obstruction zero",flush=True)
    # Subsequent corrections have support P. Cayley-Hamilton bounds the
    # number of powers needed to certify that every classical vector lifts.
    T = -Z@C[np.ix_(R,P)]
    E = A[:,P]@T + d*C[:,P]
    E = E[np.any(E!=0,axis=1)]
    U = primitive(U)
    for j in range(s):
        if not U.any() or not len(E):
            break
        if (E@U).any():
            print("HIGHER OBSTRUCTION at order",j+2,flush=True)
            return
        U = primitive(T@U)
    print("FORMAL RANK CERTIFIED",s,"nullity",len(F),flush=True)

for B in range(3,7):
    for sign in (1,-1):
        run(B,sign)
```
