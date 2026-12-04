```python
from itertools import product, combinations, permutations
from collections import Counter
from fractions import Fraction
from math import lcm
import time
import numpy as np
from scipy.optimize import linprog

# Resolve the last continuous box from turn 17. First look for a proper
# restriction which becomes strict for arbitrarily small positive changes.
# Then try uniform transfers on parameter-order simplices. A transfer is
# checked in integer arithmetic at every corner it claims to cover.
start = time.monotonic()
n = 7
u, v = np.arange(3), np.arange(3,6)
s, p = (u+1)%3, (u-1)%3
code = [1,23,51]
cells = [(0,6),(4,0),(5,1),(5,6),(6,0),(6,5)]
d = len(cells)
bits = np.array(list(product(range(2),repeat=d)),dtype=int)
spec = list(product(range(2),range(3),range(3),range(3)))
F = np.zeros((n,n),dtype=int)
F[u,u[s]] = F[v,v[s]] = 1
for i in u:
    b,f,g,h = spec[code[i]]
    F[v[s[i]],u[i]] = b
    F[u[i],v[p[i]]],F[v[p[i]],u[i]] = f==1,f==2
    F[u[i],6],F[6,u[i]] = g==1,g==2
    F[v[i],6],F[6,v[i]] = h==1,h==2
def signed(J):
    return J-((J@J>0)&(J==0)&~np.eye(len(J),dtype=bool)).astype(int)
def clear(z):
    f = [Fraction(float(t)).limit_denominator(100000) for t in z]
    den = lcm(*(x.denominator for x in f))
    return np.array([int(x*den) for x in f],dtype=object)
def strict(A):
    k = len(A)
    z = linprog(np.ones(k),A_ub=-A,b_ub=-np.ones(k),bounds=(1,None),method="highs")
    if not z.success:
        assert z.status==2
        return None
    w = clear(z.x)
    assert min(w)>0 and min(A@w)>0
    return w
def box(J,S):
    T = signed(J[np.ix_(S,S)])
    Z = np.broadcast_to(T,(len(bits),len(S),len(S))).copy()
    for h,(a,b) in enumerate(cells):
        if a in S and b in S and T[S.index(a),S.index(b)]==-1:
            Z[:,S.index(a),S.index(b)] += bits[:,h]
    return Z
full = list(range(n))
base = box(F,full)
targets = []
seen = set()
for l in reversed(range(1,n+1)):
    for St in combinations(full,l):
        S = list(St)
        for mask in ((7,1,2,4,3,5,6) if l==n else range(8)):
            J = F.copy()
            J[u,v] += [mask>>int(i)&1 for i in u]
            Z = box(J,S)
            for revT,T in enumerate((Z,Z.transpose(0,2,1))):
                key = T.tobytes()
                if key in seen: continue
                seen.add(key)
                if strict(T[-1]) is None: continue
                targets.append(((mask,S,revT),T))
print("potential target orientations:",len(targets),flush=True)

# Exact sufficient condition for T+tE strict for every t>0:
# w0>0, T w0>=0, w1>=0, T w1+E w0>=1. Then
# (T+tE)(w0+t w1)>=t since E>=0. Monotonicity replaces
# t by the minimum of the six positive parameters. Zero parameters
# put the case in a proper sub-box, already handled in turn 17.
def first_order(T):
    Z,E = T[0],T[-1]-T[0]
    k = len(Z)
    H = -np.block([[Z,np.zeros_like(Z)],[E,Z]])
    r = linprog(np.ones(2*k),A_ub=H,b_ub=[0]*k+[-1]*k,
                bounds=[(1,None)]*k+[(0,None)]*k,method="highs")
    if not r.success:
        assert r.status==2
        return None
    w0,w1 = np.split(clear(r.x),2)
    assert min(w0)>0 and min(w1)>=0 and min(Z@w0)>=0 and min(E@w0+Z@w1)>0
    return w0.tolist(),w1.tolist()

def solve():
    for label,T in targets:
        w=first_order(T)
        if w is not None:
            print("ALL POSITIVE PARAMETERS EXCLUDED",label,"w0,w1",w)
            return
    print("no first-order exclusion; testing order simplices",flush=True)
    jobs = []
    for label,T in targets:
        m = T.shape[1]
        for revM,M in enumerate((base,base.transpose(0,2,1))):
            # Each row of the LP encodes one coordinate of QM-TP.
            P = np.arange(m*n).reshape(m,n)
            Q = m*n+P
            h = np.zeros((64,m,n,2*m*n),dtype=np.int8)
            for i in range(m):
                for j in range(n):
                    h[:,i,j,P[:,j]] = -T[:,i,:]
                    h[:,i,j,Q[i]] = M[:,:,j]
            h = h.reshape(64,m*n,2*m*n)
            # Integer ids avoid repeated uniqueness comparisons on wide rows.
            rows,idx=np.unique(h.reshape(-1,2*m*n),axis=0,return_inverse=True)
            idx=idx.reshape(64,m*n)
            q=np.zeros((m,2*m*n),dtype=np.int8)
            for i in range(m): q[i,Q[i]]=-1
            jobs.append((label,revM,P,Q,rows,idx,q))
    certificates=[]
    simplices=[]
    for perm in permutations(range(d)):
        subset=np.flatnonzero(np.all(np.diff(bits[:,perm],axis=1)>=0,axis=1))
        assert len(subset)==d+1
        simplices.append((perm,subset))
    hist=Counter()
    misses=[]
    seenjobs=[set() for _ in jobs]
    def seek(ids):
        for ji,(label,revM,P,Q,rows,idx,q) in enumerate(jobs):
            rr=np.unique(idx[ids])
            key=rr.tobytes()
            if key in seenjobs[ji]: continue
            H=np.vstack((rows[rr],q))
            r=linprog(np.ones(H.shape[1]),A_ub=H,b_ub=[0]*len(rr)+[-1]*len(q),
                      bounds=(0,None),method="highs")
            if not r.success:
                assert r.status==2
                seenjobs[ji].add(key)
                continue
            x=clear(r.x)
            assert min(x)>=0 and min(x[Q].sum(axis=1))>0
            good=np.all((rows@x)[idx]<=0,axis=1)
            assert np.all(good[ids])
            return good,(label,revM,x[P].tolist(),x[Q].tolist())
        return None
    # Prefer broad certificates: try both half-cubes for each pair first.
    for i,j in permutations(range(d),2):
        ids=np.flatnonzero(bits[:,i]<=bits[:,j])
        if any(np.all(g[ids]) for g,_ in certificates): continue
        sol=seek(ids)
        if sol is not None:
            certificates.append(sol)
            print("half-cube",i,"<=",j,"target/source-orientation",sol[1][:2],flush=True)
    for num,(perm,ids) in enumerate(simplices):
        if any(np.all(g[ids]) for g,_ in certificates):
            hist["reused"]+=1
            continue
        if time.monotonic()-start>235:
            print("time stop before simplex",num)
            break
        sol=seek(ids)
        if sol is None:
            misses.append(perm)
            hist["no uniform transfer"]+=1
        else:
            certificates.append(sol)
            hist["new simplex transfer"]+=1
    uncovered=[perm for perm,ids in simplices if not any(np.all(g[ids]) for g,_ in certificates)]
    print("certificates",len(certificates),"simplex counts",dict(hist))
    print("uncovered of 720:",len(uncovered),"first 12:",uncovered[:12])
    if len(certificates)<=8:
        for g,data in certificates:
            print("valid corner indices",np.flatnonzero(g).tolist(),"certificate",data)
solve()
```
