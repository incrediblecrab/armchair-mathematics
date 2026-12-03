```python
import math, time
from itertools import product
from collections import Counter
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, eye, hstack

def K(n,j,r):
    return sum((-1)**i * math.comb(r,i)*math.comb(n-r,j-i)
               for i in range(max(0,j-n+r),min(j,r)+1))

# q_r = 16 * sum_{|S|=r} fhat(S) is integral for degree <= 5:
# expand (1-f)/2 in the 0/1 monomial basis by integer Mobius inversion,
# then substitute x_i=(1-sign_i)/2. L_j=sum_{|x|=j} f(x).
def profiles(n, layers):
    V = sp.Matrix([[K(n,j,r) for r in (1,3,5)] for j in range(n//2+1)])
    D = 16*V[:3,:].inv()
    den = int(sp.ilcm(*[v.q for v in D]))
    D = np.array(den*D,dtype=np.int64)
    V = np.array(V,dtype=np.int64)
    out = []
    for first in product(*(sorted(a) for a in layers[:3])):
        h = D@first
        if np.any(h%den): continue
        q = h//den
        if q[0] <= 0 or int(q[0])**2 <= 5*256: continue
        L = V@q
        if np.any(L%16): continue
        L = tuple(map(int,L//16))
        if all(v in a for v,a in zip(L,layers)):
            out.append((tuple(map(int,q)),L))
    return out

def unrestricted(n):
    layers = [range(-math.comb(n,j),math.comb(n,j)+1,2) for j in range(n//2+1)]
    p = profiles(n,layers)
    print("unrestricted odd",n,"quintic: candidate profiles",len(p),
          "q1 counts",sorted(Counter(q[0] for q,L in p).items()),flush=True)

def necklace(x,b):
    return min(((x<<j)|(x>>(b-j)))&((1<<b)-1) for j in range(b))

def orbit_profile_search(n,b,seconds):
    N=1<<n
    pc=np.array([x.bit_count() for x in range(N)])
    rot=[necklace(x,b) for x in range(1<<b)]
    keys=[(x>>b,rot[x%len(rot)]) for x in range(N)]
    rep={k:x for x,k in enumerate(keys)}
    pos=[k for k,x in rep.items() if pc[x]<=n//2]
    ind={k:i for i,k in enumerate(pos)}
    ix=np.array([ind[keys[x if pc[x]<=n//2 else N-1-x]] for x in range(N)])
    ori=np.where(pc<=n//2,1,-1)
    sizes=np.bincount(ix,minlength=len(pos))//2
    jpos=np.array([pc[rep[k]] for k in pos])
    B=np.array([np.where(jpos==j,sizes,0) for j in range(n//2+1)])
    layers=[]
    for row in B:
        bits=1
        for v in row[row!=0]: bits |= bits<<int(v)
        total=int(row.sum())
        layers.append({total-2*j for j in range(total+1) if bits>>j&1})
    p=profiles(n,layers)
    print("cyclic",b,"on",n,"signs",len(pos),"profiles",len(p),
          "q1 counts",sorted(Counter(q[0] for q,L in p).items()),flush=True)
    if not p: return
    if n>13: return
    xs=np.arange(N)
    rows=[]
    for k,s in rep.items():
        if pc[s]<=5 or pc[s]%2==0: continue
        row=np.bincount(ix,weights=ori*(1-2*(pc[xs&s]%2)),minlength=len(pos)).astype(np.int64)
        g=int(np.gcd.reduce(row))
        if g: rows.append(row//g)
    A=np.vstack([rows,B])
    r,m=A.shape
    H=hstack([csr_matrix(A),eye(r),-eye(r)],format="csr")
    c=np.r_[np.zeros(m),np.ones(2*r)]
    start=time.monotonic()
    nodes=closed=0
    Q=2**20
    assert 4*Q*int(abs(A).sum()) < 2**62
    for q,L in p:
        rhs=np.r_[np.zeros(r-len(L),dtype=np.int64),L]
        bounds=np.array([(-1.,1.)]*m+[(0.,np.inf)]*(2*r))
        for j,t in enumerate(L):
            if abs(t)==int(B[j].sum()):
                bounds[np.flatnonzero(B[j])] = (np.sign(t),np.sign(t))
        def dfs():
            nonlocal nodes
            if time.monotonic()-start>seconds: raise TimeoutError
            nodes+=1
            sol=linprog(c,A_eq=H,b_eq=rhs,bounds=bounds,method="highs-ds")
            assert sol.success,sol.message
            y=np.rint(Q*np.clip(sol.eqlin.marginals,-1,1)).astype(np.int64)
            v=y@A
            lo,hi=bounds[:m,0].astype(np.int64),bounds[:m,1].astype(np.int64)
            if int(np.maximum(v*lo,v*hi).sum()) < int(y@rhs): return None
            x=sol.x[:m]; t=np.where(x>=0,1,-1)
            if np.array_equal(A@t,rhs): return t
            free=np.flatnonzero(lo!=hi)
            if not len(free): return None
            i=free[np.argmax(1-abs(x[free]))]
            for z in [t[i],-t[i]]:
                bounds[i]=(z,z)
                h=dfs()
                if h is not None: return h
            bounds[i]=(-1,1)
        try: hit=dfs()
        except TimeoutError:
            print("timeout",closed,"profiles excluded,",nodes,"nodes",flush=True)
            return
        if hit is None:
            closed+=1
            continue
        F=(ori*hit[ix]).copy()
        for i in range(n):
            a=F.reshape(-1,2,1<<i)
            u,v=a[:,0].copy(),a[:,1].copy()
            a[:,0],a[:,1]=u+v,u-v
        T=sum(int(F[1<<i]) for i in range(n))
        degree=int(pc[F!=0].max())
        assert F[0]==0 and degree<=5 and T>0 and T*T>degree*N*N
        print("HIT",degree,T,N,[k for k,t in zip(pos,hit) if t<0],flush=True)
        return
    print("EXACT EXCLUSION",n,b,"all",closed,"profiles,",nodes,"nodes",flush=True)

for n in [13,15,17,19]:
    unrestricted(n)
for n,b,secs in [(13,13,48),(13,12,105),(17,17,0),(17,16,0)]:
    orbit_profile_search(n,b,secs)
```
