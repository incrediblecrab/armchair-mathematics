```python
import itertools as it
import time
from collections import Counter
import numpy as np
from scipy.optimize import minimize

# One disjoint flip event per tournament vertex i: y_i=+1 and y_j=-1
# for all j in its out-neighborhood, where y_j=z*x_j. Unlike a regular
# tournament, irregular neighborhoods give unequal masses and constraints.
# Optional private negative literals enlarge selected terms.
rng = np.random.default_rng(81402)
start = time.monotonic()
stats = Counter()
best = (-1,None)
win = None

def batch(r, bits, extra):
    global best,win
    m = r+extra
    den = 1<<m
    R = np.arange(r)
    edges = list(it.combinations(range(r),2))
    E = np.zeros((len(bits),r,r),dtype=np.int32)
    for k,(i,j) in enumerate(edges):
        E[:,i,j] = bits[:,k]
        E[:,j,i] = 1-bits[:,k]
    K = (E @ (1<<R)) | (1<<R)
    # Extra coordinates need not be private: each occurs negatively in
    # a random subset of terms, so they preserve pairwise incompatibility.
    for j in range(extra):
        use = rng.random((len(bits),r)) < rng.uniform(.1,.8,(len(bits),1))
        K |= use.astype(np.int64)<<(r+j)
    ix = np.arange(len(K))
    coord = 1<<np.arange(m)
    incK = (K[:,:,None]&coord)!=0
    mass = 1<<(m-incK.sum(axis=2))
    b = np.abs(np.column_stack((den-2*mass.sum(axis=1),
               2*np.einsum('br,brj->bj',mass,incK)
               -4*np.pad(mass,((0,0),(0,extra))))))
    stats["tables"]+=len(K)
    live = np.flatnonzero(b.sum(axis=1)>den)
    if not len(live): return
    K,mass,b = K[live],mass[live],b[live]
    # Check actual coefficients of top and next-to-top monomials of
    # each term, so a cancellation cannot create a false dual bound.
    S = np.concatenate((K[:,:,None],K[:,:,None]&~coord),axis=2).reshape(len(K),-1)
    contains = (S[:,:,None]&~K[:,None,:])==0
    central = (S[:,:,None]&(1<<R))!=0
    nz = np.einsum('btr,br->bt',contains*(1-2*central),mass)!=0
    inc = (S[:,:,None]&coord)!=0
    M = np.concatenate((((inc.sum(axis=2)%2)==0)[:,:,None],inc),axis=2)
    M &= (nz & (S!=0))[:,:,None]
    # Indices for the dominating rows are not needed: the integer
    # incidence counts themselves provide the Cauchy certificate.
    c = M.sum(axis=1)
    T = M.any(axis=2).sum(axis=1)
    live = np.arange(len(K))
    for j in range(100):
        if not len(live): return
        vals = b[live]/den
        approx = T*np.sum(vals*vals/np.maximum(c,1),axis=1)
        close = ((approx<.999999)&np.all((c!=0)|(vals==0),axis=1))
        # Reciprocal rounded upward; use Python integers for the final
        # product to avoid overflowing with up to 17 peripheral bits.
        if np.any(close):
            q = 1<<21
            cc = np.maximum(1,c[close])
            tot = ((b[live[close]]**2)*((q+cc-1)//cc)).sum(axis=1)
            close[close] = np.array([int(t)*int(a)<=q*den*den
                                     for t,a in zip(T[close],tot)])
        stats["exact dual"]+=int(close.sum())
        live,c,T = live[~close],c[~close],T[~close]
        if not len(live): return
        score = np.einsum('btj,bj->bt',M[live],
                          (b[live]/np.maximum(c,0.01))**2)
        c += M[live,score.argmax(axis=1)]
        T += 1
    for i in live:
        co = np.zeros(den,dtype=np.int64)
        co[0]=den
        for j,t in enumerate(K[i].tolist()):
            s=t
            while True:
                sg = (-1)**((s&~(1<<j)).bit_count())
                co[s]-=2*int(mass[i,j])*sg
                if s==0: break
                s=(s-1)&t
        ids = np.flatnonzero(co)
        a = ((ids[:,None]&coord)!=0).astype(np.int32)
        A = np.column_stack((1-a.sum(axis=1)%2,a))
        B = b[i]/den
        sol = minimize(lambda x:-B@x,np.full(m+1,1/np.sqrt(m+1)),jac=lambda x:-B,
            bounds=[(0,1)]*(m+1),constraints=[
            dict(type='ineq',fun=lambda x:1-A@(x*x),jac=lambda x:-2*A*x)],
            method='SLSQP',options={'ftol':1e-12,'maxiter':160})
        u = np.maximum(0,np.rint(sol.x*10**6)).astype(np.int64)
        num,load = int(b[i]@u),int(max(A@(u*u)))
        val = num/(den*np.sqrt(load))
        stats["full transforms"]+=1
        if val>best[0]: best = (val,(r,extra,K[i].tolist(),u.tolist(),num,den,load))
        if num*num>den*den*load:
            win=best
            return

for r in (3,4,5,6):
    e=r*(r-1)//2
    for lo in range(0,1<<e,128):
        b=((np.arange(lo,min(lo+128,1<<e))[:,None]>>np.arange(e))&1)
        batch(r,b,0)
        if win: break
    if win: break
print("Exhaustive through six vertices:",dict(stats),"best requiring full transform",best,flush=True)
for itn in range(20000):
    if win or time.monotonic()-start>232: break
    r=int(rng.integers(7,15))
    extra=int(rng.choice([0,0,0,1,2]))
    a,j=np.triu_indices(r,1)
    # Include near-regular tournaments as well as uniform and near-total orders.
    mode=itn%3
    bias=(np.where((j-a)*2<=r,.93,.07) if mode==0 else .5 if mode==1 else .85)
    bits=(rng.random((96,len(a)))<bias).astype(np.int32)
    batch(r,bits,extra)
print("All tournament flip tables:",dict(stats),"best requiring full transform",best,
      "exact win",win,"seconds",round(time.monotonic()-start,1),flush=True)
```
