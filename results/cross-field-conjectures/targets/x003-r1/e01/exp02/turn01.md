```python
from itertools import product
from fractions import Fraction
import numpy as np

def box(r):
    return np.array([z for z in product(range(-r, r+1), repeat=3)
                     if z > (0, 0, 0)], dtype=np.int64)

Z, W = box(2), box(1)

def lengths(coeff, basis_rows):
    return np.abs(coeff @ basis_rows).sum(axis=-1)

def certificate(Bt):
    a, b, c = Bt
    Ct = np.array([np.cross(b, c), np.cross(c, a), np.cross(a, b)])
    D = abs(int(a @ Ct[0]))
    p0 = int(np.abs(Bt).sum(axis=1).min())
    q0 = int(np.abs(Ct).sum(axis=1).min())
    # If ||Bz||_1 <= p0, then D ||z||_inf <= max|Cij| p0.
    # The corresponding dual bound interchanges B and C.
    r = int(np.abs(Ct).max()) * p0 // D
    s = int(np.abs(Bt).max()) * q0 // D
    z, w = box(r), box(s)
    lp, lq = lengths(z, Bt), lengths(w, Ct)
    P, Q = int(lp.min()), int(lq.min())
    return dict(columns=Bt.tolist(), cofactor_columns=Ct.tolist(), D=D,
                boxes=(r, s), P=P, Q=Q, ratio=str(Fraction(P*Q, D)),
                primal_minimizers=z[lp == P].tolist(),
                dual_minimizers=w[lq == Q].tolist())

seed = np.array([[6,-3,3], [2,6,-4], [-5,1,6]], dtype=np.int64)
print("benchmark", certificate(seed), flush=True)

def search():
    near = {}
    total = np.zeros(4, dtype=np.int64)
    equal = np.zeros(4, dtype=np.int64)
    equal_shorter = 0
    for m in [*range(3, 25), 27, 30, 36]:
        h = 3*m//5
        a = np.array([(x,-y,m-x-y) for x in range(1,h+1)
                      for y in range(1,h+1) if 1 <= m-x-y <= h],
                     dtype=np.int64)
        b, c = np.roll(a, 1, axis=1), np.roll(a, 2, axis=1)
        u = np.cross(b[:,None,:], c[None,:,:])
        v = np.cross(c[:,None,:], a[None,:,:])
        w = np.cross(a[:,None,:], b[None,:,:])
        seen = np.zeros(4, dtype=np.int64)
        ties = np.zeros(4, dtype=np.int64)
        peak = None
        for i in range(len(a)):
            D = np.abs(u[i:,i:] @ a[i])
            ok = (108*D >= 19*m**3) & (19*D < 4*m**3)
            # One representative per simultaneous cyclic rotation of the
            # three coordinate axes and the three columns.
            ok[1:,0] = False
            j, k = np.nonzero(ok)
            d = D[j,k]
            j, k = j+i, k+i
            U, V, H = u[j,k], v[k,i], w[i,j]
            g = ((U < 0).sum(axis=1) + (V < 0).sum(axis=1)
                 + (H < 0).sum(axis=1))
            seen += np.bincount(g, minlength=4)
            # Exact upper bounds discard only ratios strictly below 29/10.
            # In particular the primal minimum is NOT assumed equal to m.
            qb = np.minimum.reduce([np.abs(t).sum(axis=1) for t in (U,V,H)])
            pb = np.minimum.reduce([np.abs(t).sum(axis=1) for t in
                                    (a[i]+b[j], b[j]+c[k], c[k]+a[i],
                                     a[i]+b[j]+c[k])])
            keep = np.flatnonzero(10*np.minimum(m,pb)*qb >= 29*d)
            for t in range(0,len(keep),2048):
                ix = keep[t:t+2048]
                Bt = np.stack((np.broadcast_to(a[i],(len(ix),3)),
                               b[j[ix]], c[k[ix]]),axis=1)
                Ct = np.stack((U[ix],V[ix],H[ix]),axis=1)
                P = lengths(Z,Bt).min(axis=1)
                Q = lengths(W,Ct).min(axis=1)
                n, den, group = P*Q, d[ix], g[ix]
                hits = np.flatnonzero(n > 3*den)
                if hits.size:
                    print("HIT", m, certificate(Bt[hits[0]]), flush=True)
                    return
                eq = n == 3*den
                ties += np.bincount(group[eq], minlength=4)
                equal_shorter += int(np.count_nonzero(eq & (P < m)))
                # Distinct fractions in this batch differ by >= 1/max(den)^2.
                keys = n*(int(den.max())**2+1)//den
                hidx = int(keys.argmax())
                f = Fraction(int(n[hidx]), int(den[hidx]))
                peak = f if peak is None else max(peak,f)
                for ng in np.unique(group):
                    loc = np.flatnonzero((group == ng) & ~eq)
                    if len(loc):
                        hidx = loc[keys[loc].argmax()]
                        f = Fraction(int(n[hidx]),int(den[hidx]))
                        if ng not in near or f > near[ng][0]:
                            near[ng] = (f,m,Bt[hidx].tolist(),
                                        (int(P[hidx]),int(Q[hidx]),int(den[hidx])))
        total += seen
        equal += ties
        print("m",m,"window orbits",seen.tolist(),"equality orbits",ties.tolist(),
              "max",str(peak) if peak is not None and peak >= Fraction(29,10)
              else "<29/10",flush=True)
    print("totals by number of negative cofactors",total.tolist(),
          "equality",equal.tolist(),"equality with P<m",equal_shorter)
    print("best strictly sub-3 among retained, by negative cofactors",near)

search()
```
