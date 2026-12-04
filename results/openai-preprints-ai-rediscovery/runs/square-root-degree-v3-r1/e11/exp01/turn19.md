```python
from math import comb
from time import monotonic
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from threadpoolctl import threadpool_limits

threadpool_limits(1)
start = monotonic()
d = 5
def ch(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def jet(d,q,h):
    return np.array([[sum(comb(i,r)*comb(d-i,k-r)*(-1)**(k-r)*
                          h**(i-r)*(q-h)**(d-i-k+r)
                          for r in range(max(0,k+i-d),min(i,k)+1))
                      for i in range(d+1)] for k in range(d+1)], dtype=np.int64)

U = np.array([comb(5,i) for i in range(6)])
T = np.array([[sum(3**(5-i-j+2*r)*comb(i,r)*comb(5-i,j-r)
                   for r in range(max(0,j+i-5),min(i,j)+1))
               for i in range(6)] for j in range(6)], dtype=np.int64)
choose = np.array([[ch(n,k) for k in range(6)] for n in range(81)])
bias = [(2,1),(3,1),(3,2),(4,1),(4,3),(5,1),(5,4)]
J5 = [jet(5,q,h) for q,h in bias]
J4 = [jet(4,q,h) for q,h in bias]
caps = {n: np.array([[ch(j,i)*ch(n-j,5-i)*(10//int(U[i]))
                      for i in range(6)] for j in range(n+1)])
        for n in range(5,81)}
def sqmin(v,c):
    a = np.abs(v)//c
    return (2*a+1)*np.abs(v)-a*(a+1)*c

rows = [np.vstack((U*0,U))]
arities = [np.array([5,5])]
for t in range(1,32):
    L = t*(32-t)
    lim = 10*(t+L)//32
    p,q,r = np.meshgrid(np.arange(26),np.arange(26),np.arange(-lim,lim+1),indexing='ij')
    p,q,r = p.ravel(),q.ravel(),r.ravel()
    for e in [0,1]:
        for h in [0,1]:
            a,b = 5*e+(1-2*e)*p,5*h+(1-2*h)*q
            C = np.column_stack([np.full_like(p,e),a,r,t-e-h-a-b-r,b,np.full_like(p,h)])
            V = np.abs(C@J5[0][1:].T)
            keep = V.sum(axis=1)<=L
            C,V = C[keep],V[keep]
            n = np.maximum(5,2*(5*L-V@np.arange(4,-1,-1))//32)
            while True:
                E = sqmin(V,choose[n,1:])
                nn = np.minimum(n,np.maximum(5,2*(5*L-E@np.arange(4,-1,-1))//32))
                if np.array_equal(n,nn): break
                n = nn
            keep = E.sum(axis=1)<=L
            C,n = C[keep],n[keep]
            for (q0,h0),J in zip(bias[1:],J5[1:]):
                A = C@J.T
                v = A[:,0]
                keep = ((np.minimum(v,q0**5-v)>=min(h0,q0-h0)**5) &
                        (sqmin(A[:,1:],choose[n,1:])@np.array(
                            [(h0*(q0-h0))**k for k in range(1,6)])<=v*(q0**5-v)))
                C,n = C[keep],n[keep]
            for N in np.unique(n):
                A = C[n==N]
                V = A@caps[N].T
                A = A[((V>=0)&(V<=10*comb(int(N),5))).all(axis=1)]
                if len(A): rows.append(A); arities.append(np.full(len(A),N))
C,ar = np.vstack(rows),np.concatenate(arities)
assert len(C)==489248
radix = 1024**np.arange(6,dtype=np.int64)
def key(A):
    assert np.abs(A).max(initial=0)<512
    return (A+512)@radix
ck = key(C)
assert len(np.unique(ck))==len(C)
alive = np.ones(len(C),dtype=bool)
lookup = {int(k):i for i,k in enumerate(ck)}
H = {5:C@T.T}
for m in (6,7):
    H[m] = np.pad(H[m-1],((0,0),(1,0)))+np.pad(H[m-1],((0,0),(0,1)))

def certify(c,n,G,keys):
    D = np.arange(1,6)*c[1:]-np.arange(5,0,-1)*c[:-1]
    chunks = [G[int(c[0]),v] for v in [int(c[0]+c[1]),int(c[0]+c[1]-1)]
              if (int(c[0]),v) in G]
    if not chunks: return True
    A = np.vstack(chunks)
    E = c[1:]-A[:,1:]
    B = np.tile(c,(len(E),1))
    B[:,:5] += E
    k = key(B)
    keep = keys[np.minimum(np.searchsorted(keys,k),len(keys)-1)]==k
    A,B,E = A[keep],B[keep],E[keep]
    if n-1>=5:
        for X in (A,B):
            V = X@caps[n-1].T
            keep = ((V>=0)&(V<=10*comb(n-1,5))).all(axis=1)
            if X is A: valid = keep
            else: valid &= keep
        A,B,E = A[valid],B[valid],E[valid]
    cols = [n*E-D]
    scales = [1]*5
    ok = np.ones(len(E),dtype=bool)
    nonzero = (E!=0).any(axis=1)
    for (q,h),J,I in zip(bias,J5,J4):
        b = h*(q-h)
        t = int(c@J[0])
        L = 60*t*(q**5-t)
        v = E@I.T
        energy = sqmin(v,choose[n-1,:5])*np.array([b**k for k in range(5)])
        total = energy.sum(axis=1)
        # delta=g_1-g_0 is ternary. Its squared L2 norm is at least
        # |mean delta|, and if nonzero at least min(p,1-p)^4. Its squared
        # norm is at most min(mean(g_0+g_1), 2-mean(g_0+g_1)).
        lower = q**4*np.maximum(np.abs(v[:,0]),nonzero*min(h,q-h)**4)
        pairmass = (A+B)@J[0]
        upper = q**3*np.minimum(pairmass,2*q**5-pairmass)
        ok &= np.maximum(total,lower)<=upper
        # Unassigned energy can cost no less than at level 5.
        cost = b*(energy@np.array([60,30,20,15,12])+12*np.maximum(0,lower-total))
        cols.append((n*cost-L)[:,None])
        scales.append(max(1,L))
    M = np.column_stack(cols)[ok]
    if len(M)==0: return True
    scales = np.array(scales)
    R = M/scales
    # Row generation is only a way of finding an integer separating vector.
    # An exclusion always checks strict positivity on ALL candidate rows.
    ix = np.unique(np.r_[R.argmin(axis=0),R.argmax(axis=0)])
    for step in range(26):
        if step==25: ix=np.arange(len(M))
        Q = R[ix]
        res = linprog([0]*M.shape[1]+[-1],
                      A_ub=np.column_stack((-Q,np.ones(len(Q)))),b_ub=np.zeros(len(Q)),
                      bounds=[(-1,1)]*5+[(0,1)]*len(bias)+[(None,None)],method='highs')
        if not res.success or res.x[-1]<=1e-9: return False
        vals = R@res.x[:-1]
        if vals.min()>1e-10:
            for precision in (10**12,10**15,10**17):
                y = np.rint(res.x[:-1]*precision/scales).astype(np.int64)
                if (y[5:]>=0).all() and (M.astype(object)@y.astype(object)).min()>0:
                    return True
        t = min(16,len(M))
        new = np.union1d(ix,np.argpartition(vals,t-1)[:t])
        if len(new)==len(ix) and step<25: ix=np.arange(len(M))
        else: ix=new
    return False

for m in (7,6,5):
    for rnd in range(1,5):
        bad = np.flatnonzero(alive & (H[m].min(axis=1)<0))
        reps = [i for i in bad if tuple(C[i])<=tuple(C[i,::-1])]
        if not reps:
            print("ALL quintic profiles certified at m =",m,flush=True)
            break
        keys = np.sort(ck[alive])
        G = {(e,v):C[alive&(C[:,0]==e)&(C[:,1]==v)]
             for e in (0,1) for v in range(-25,31)}
        cuts = set()
        survivors = []
        tested = 0
        for i in reps:
            if monotonic()-start>248: break
            c = C[i]
            tested += 1
            if certify(c,int(ar[i]),G,keys):
                for v in [c,c[::-1],U-c,U-c[::-1]]:
                    cuts.add(lookup[int(key(v))])
            else: survivors.append(i)
        alive[list(cuts)] = False
        print("m",m,"round",rnd,"negative before",len(bad),"reps tested",tested,
              "reps unseparated",len(survivors),"profiles removed incl symmetries",len(cuts),
              "remaining negative",int((alive & (H[m].min(axis=1)<0)).sum()),
              "seconds",round(monotonic()-start,1),flush=True)
        if survivors:
            i,j = min(((i,j) for i in survivors for j in range(m+1) if H[m][i,j]<0),
                      key=lambda ij:Fraction(int(H[m][ij]),comb(m,ij[1])))
            print("unseparated relaxation example",C[i].tolist(),"arity cap",int(ar[i]),
                  "j",j,"ordinate",Fraction(int(H[m][i,j]),1024*comb(m,j)),flush=True)
        if not cuts or tested<len(reps): break
    if monotonic()-start>248: break
```
