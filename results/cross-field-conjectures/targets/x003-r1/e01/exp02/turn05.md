```python
from fractions import Fraction
from itertools import product
from time import monotonic
import numpy as np

# Cover the entire normalized six-parameter family, including facet edges.
# Each column lives in a hexagon tiled by 13 equal-area triangles.
# The surviving cell count gives an exact upper bound on the fraction
# of the full parameter volume that can contain a strict violation.
start = monotonic()
M = 5 * 2**6
lo, hi = 19*M**3, 4*M**3
W = np.array([z for z in product(range(-1,2),repeat=3) if z>(0,0,0)],
             dtype=np.int64)
Z = np.array([z for z in product(range(-2,3),repeat=3) if z>(0,0,0)],
             dtype=np.int64)

def make_triangles():
    out = []
    for x,y in product(range(5),repeat=2):
        a,b,c,d = (x,y),(x+1,y),(x,y+1),(x+1,y+1)
        for t in ((a,b,c),(b,c,d)):
            rows = [(i,-j,5-i-j) for i,j in t]
            if all(0<=i<=3 and -3<=j<=0 and 0<=k<=3 for i,j,k in rows):
                out.append(rows)
    assert len(out)==13
    return np.array(out,dtype=np.int64)*(M//5)

def refine(T):
    a,b,c = T.transpose(1,0,2)
    assert not np.any((a+b)%2) and not np.any((a+c)%2) and not np.any((b+c)%2)
    u,v,w = (a+b)//2,(a+c)//2,(b+c)//2
    return np.stack([np.stack(t,axis=1) for t in
                     ((a,u,v),(u,b,w),(v,w,c),(u,w,v))],axis=1).reshape(-1,3,3)

def cofs(A):
    return np.cross(np.roll(A,-1,axis=1),np.roll(A,-2,axis=1))

def verify(A):
    C = cofs(A[None])[0]
    D = abs(int(A[0]@C[0]))
    p0 = int(np.abs(A).sum(1).min())
    q0 = int(np.abs(C).sum(1).min())
    r,t = int(np.abs(C).max())*p0//D, int(np.abs(A).max())*q0//D
    def shortest(A,r):
        return min((sum(abs(sum(v[i]*int(A[i,j]) for i in range(3)))
                        for j in range(3)), v)
                   for v in product(range(-r,r+1),repeat=3) if v>(0,0,0))
    (p,z),(q,w) = shortest(A,r),shortest(C,t)
    return dict(columns=A.tolist(),cofactor_columns=C.tolist(),D=D,P=p,Q=q,
                boxes=(r,t),minimizers=(z,w),ratio=str(Fraction(p*q,D)))

def classify(a,b,c):
    # All arrays contain integer numerators at common column scale M.
    N = len(a)
    A = np.stack([t.sum(axis=1) for t in (a,b,c)],axis=1)
    C = cofs(A)
    dc = np.abs((A[:,0]*C[:,0]).sum(1))
    pl = np.abs(W@A).sum(2)
    ql = np.abs(W@C).sum(2)
    suspects = ((pl.min(1)*ql.min(1)>3*dc) &
                (108*dc>=27*lo) & (19*dc<27*hi))
    for i in np.flatnonzero(suspects):
        if int(np.abs(Z@A[i]).sum(1).min())*int(ql[i].min())>3*int(dc[i]):
            cert = verify(A[i])
            if cert["P"]*cert["Q"]>3*cert["D"]:
                print("HIT",cert,flush=True)
                raise SystemExit

    u = np.cross(b[:,:,None,:],c[:,None,:,:])  # axes: b,c
    d = np.einsum('nai,nbci->nabc',a,u)
    mn,mx = d.min((1,2,3)),d.max((1,2,3))
    pos = (108*mx>=lo)&(19*mn<hi)
    neg = (-108*mn>=lo)&(-19*mx<hi)
    ix = np.flatnonzero(pos|neg)
    if not len(ix):
        return ix,0
    a,b,c,u,d = a[ix],b[ix],c[ix],u[ix],d[ix]
    pos,neg = pos[ix],neg[ix]
    v = np.cross(c[:,None,:,:],a[:,:,None,:])  # axes: a,c
    h = np.cross(a[:,:,None,:],b[:,None,:,:])  # axes: a,b

    # Uniform primal bound: one fixed winding over the cell. Its length
    # is convex separately in each column, hence maximized at corners.
    p = np.full(len(ix),M,dtype=np.int64)
    for k in (0,1):
        z = W[np.argsort(pl[ix],axis=1,kind="stable")[:,k]]
        zz = [z[:,j,None,None]*T for j,T in enumerate((a,b,c))]
        pp = zz[0][:,:,None,None,:]+zz[1][:,None,:,None,:]+zz[2][:,None,None,:,:]
        p = np.minimum(p,np.abs(pp).sum(-1).max((1,2,3)))

    ordw = np.argsort(ql[ix],axis=1,kind="stable")
    for k in range(3):
        w = W[ordw[:,k]]
        uu,vv,hh = [w[:,j,None,None,None]*t for j,t in enumerate((u,v,h))]
        q = np.abs(uu[:,None,:,:,:]+vv[:,:,None,:,:]+hh[:,:,:,None,:]).sum(-1)
        pq = p[:,None,None,None]*q
        # For either determinant sign, F=p*||Cw||-3*signed_det is
        # separately convex. Testing just the 27 corners bounds F everywhere.
        # Also try a constant bound and its midpoint with signed_det:
        # within the requested window signed_det >= lo/108.
        for mask,sg in ((pos,1),(neg,-1)):
            if np.any(mask):
                sd = sg*d
                clear = ((pq-3*sd).max((1,2,3))<=0)
                clear |= 108*pq.max((1,2,3))<=3*lo
                clear |= (216*pq-324*sd).max((1,2,3))<=3*lo
                mask &= ~clear
        if not (pos|neg).any():
            break
    return ix[pos|neg],len(ix)

def run():
    T = [np.roll(make_triangles(),j,axis=2) for j in range(3)]
    ids = np.array(list(product(range(13),repeat=3)),dtype=np.int32)
    for stage in range(19):
        keep = []
        window = 0
        for i in range(0,len(ids),512):
            if monotonic()-start>235:
                print("partial stage omitted; last completed cover remains valid",
                      flush=True)
                return
            rows = ids[i:i+512]
            jj,nw = classify(*(T[j][rows[:,j]] for j in range(3)))
            window += nw
            if len(jj):
                keep.append(rows[jj])
        live = np.concatenate(keep) if keep else np.empty((0,3),dtype=np.int32)
        total = 13**3*4**stage
        print("stage",stage,"tested",len(ids),"window-overlap",window,
              "unexcluded cells",len(live),"out of",total,
              "unexcluded full-family volume fraction",Fraction(len(live),total),
              flush=True)
        if not len(live) or stage==18:
            return
        j = stage%3
        T[j] = refine(T[j])
        ids = np.repeat(live,4,axis=0)
        ids[:,j] = 4*ids[:,j]+np.tile(np.arange(4,dtype=np.int32),len(live))

run()
```
