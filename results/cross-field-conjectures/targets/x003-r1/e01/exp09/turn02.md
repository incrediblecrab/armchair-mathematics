```python
from fractions import Fraction
from itertools import product
from math import gcd, isqrt
from time import monotonic
import numpy as np

# Cover continuous rotation space for fixed rational points of the same slice.
# Choose a cubic rotation maximizing the scalar part of the unit quaternion.
# Comparing to the +/-90 degree rotations gives |q_i/q_0| <= sqrt(2)-1.
F = 2048
Z = np.array([z for z in product(range(-4,5), repeat=3) if z > (0,0,0)],
             dtype=np.int64).T
delta = np.array(list(product((-1,1), repeat=3)), dtype=np.int64)
def ceilroot(n):
    return isqrt(n) + (isqrt(n)**2 != n)
def rotation(a, xyz):
    x,y,z = xyz.T
    return np.stack((a*a+x*x-y*y-z*z, 2*(x*y-a*z), 2*(x*z+a*y),
                     2*(x*y+a*z), a*a-x*x+y*y-z*z, 2*(y*z-a*x),
                     2*(x*z-a*y), 2*(y*z+a*x), a*a-x*x-y*y+z*z),
                    axis=1).reshape(-1,3,3)

def cover(t, deadline):
    m = sum(t)
    i,j,k = t
    A = np.array([[m,j,k-m],[i-m,m,k],[i,j-m,m]], dtype=np.int64)
    H = np.cross(A.T[[1,2,0]], A.T[[2,0,1]]).T
    D = int(A[:,0] @ H[:,0])
    assert np.array_equal(A.T @ H, D*np.eye(3,dtype=np.int64))
    a2,h2 = (A*A).sum(0),(H*H).sum(0)
    assert 3*max(int(a2.min()*h2.max()),int(h2.min()*a2.max())) < 25*D*D

    cols, ids, certs = [], {}, []
    def add(v):
        key = tuple(v)
        if key not in ids:
            ids[key] = len(cols)
            cols.append(v.copy())
        return ids[key]
    def short(M):
        W = M @ Z
        W = W[:,(W*W).sum(0) <= 3*(M*M).sum(0).min()]
        return [add(v) for v in W.T]
    I,J = short(A),short(H)

    # For p=sum b_i, the dual triangle lies in p.d=1. Its closest
    # point to the origin is in the triangle if its barycentric weights
    # (b_i.p)/|p|^2 are nonnegative. Common dual signs then imply product <=3.
    p = A.sum(axis=1)
    if np.min(A.T @ p) >= 0:
        certs.append(([add(h) for h in H.T],))
    # A primal edge and a dual edge with all four pairings 1 have
    # perpendicular directions. If both feet lie on the segments, they
    # are parallel reciprocal vectors. Common signs on each segment suffice.
    for l in range(3):
        p = A[:,l]
        e = A[:,(l+2)%3]
        f = H[:,l]
        d = -H[:,(l+1)%3]
        if p@e <= 0 <= (p+e)@e and f@d <= 0 <= (f+d)@d:
            certs.append(([add(p),add(p+e)], [add(f),add(f+d)]))
    V = np.array(cols).T
    rho = np.array([ceilroot(F*F*int(s)) for s in (V*V).sum(0)])
    cap = np.array([ceilroot(3*F*F*int(s)) for s in (V*V).sum(0)])

    boxes = np.zeros((1,3), dtype=np.int64)
    nlength = nface = visited = 0
    for level in range(11):
        a = 2**(level+1)
        # Each chart box has center xyz/a and half-width 1/a.
        lo = np.maximum(0,np.abs(boxes)-1)
        boxes = boxes[((a+lo.max(1))**2 <= 2*a*a) & (lo.sum(1)<=a)]
        unresolved = []
        for off in range(0,len(boxes),768):
            if monotonic()>deadline or visited>1200000:
                return "incomplete",level,visited,nlength,nface
            q = boxes[off:off+768]
            visited += len(q)
            n = a*a+(q*q).sum(1)
            W = rotation(a,q) @ V
            L = np.abs(W).sum(1)
            p0,h0 = L[:,I].min(1), L[:,J].min(1)
            hit = np.flatnonzero(p0*h0 > 3*D*n*n)
            if len(hit):
                b = hit[0]
                return ("COUNTEREXAMPLE",t,(a,*map(int,q[b])),
                        Fraction(int(p0[b]),m*int(n[b])),
                        Fraction(m*int(h0[b]),D*int(n[b])))
            # Unit-quaternion path length <= chart path length. Thus the
            # rotation moves v by <= 2 sqrt(3) |v|_2/a in Euclidean norm.
            U = np.minimum(cap, (F*L+n[:,None]-1)//n[:,None]+(6*rho+a-1)//a)
            ok = U[:,I].min(1)*U[:,J].min(1) <= 3*D*F*F
            nlength += int(ok.sum())
            if certs and np.any(~ok):
                ix = np.flatnonzero(~ok)
                M = a*F*W[ix]
                margin = 2*n[ix,None,None]*cap
                pos,neg = M>=margin, M<=-margin
                good = np.zeros(len(ix),dtype=bool)
                for groups in certs:
                    c = np.ones(len(ix), dtype=bool)
                    for g in groups:
                        c &= (pos[:,:,g].all(2) | neg[:,:,g].all(2)).all(1)
                    good |= c
                nface += int(good.sum())
                ok[ix] = good
            if np.any(~ok):
                unresolved.append(q[~ok])
        if not unresolved:
            return "ALL ROTATIONS <= 3",level,visited,nlength,nface
        rem = np.concatenate(unresolved)
        if level==10:
            return "remaining",len(rem),level,visited,nlength,nface,rem[0].tolist()
        boxes = (2*rem[:,None,:]+delta).reshape(-1,3)

start = monotonic()
for t in [(1,1,1),(1,3,2),(1,17,6),(0,0,1),(1,1,0),(2,3,4),
          (2,5,11),(0,1,5),(1,2,3),(4,9,11),(3,7,14)]:
    if monotonic()-start > 230:
        break
    ans = cover(t,min(start+250,monotonic()+70))
    print("uvw =",t,"/",sum(t),ans,flush=True)
    if ans[0]=="COUNTEREXAMPLE":
        break
```
