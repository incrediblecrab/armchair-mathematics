```python
from itertools import product
from fractions import Fraction
from heapq import heappush, heapreplace
import numpy as np
import sympy as sp

x = sp.symbols("x")
sizes = (1, 2, 4, 8, 16, 32)
ks = (2, 3, 4, 5, 8, 16)
js = (1, 2, 4, 16, 64)

def matrices(k, j, a, b, c, t, u):
    J = j*t
    if not c:
        return ([[J-t, k*a, k*b, u], [J, (k-1)*a, (k-1)*b, 0],
                 [J, (k-1)*a, 0, u], [J, 0, k*b, 0]],
                [[-a, -b], [-a, 0]])
    return ([[J-t, k*a, k*b, k*c, u], [J, (k-1)*a, (k-1)*b, 0, 0],
             [J, (k-1)*a, 0, (k-1)*c, 0], [J, 0, (k-1)*b, 0, u],
             [J, 0, 0, k*c, 0]],
            [[-a, -b, 0], [-a, 0, -c], [0, -b, 0]])

def exact(p):
    k,j,a,b,c,t,u = p
    r = k+j
    n = j*t+k*(a+b+c)+u
    L = U = sp.Integer(0)
    cert = []
    for M, mult in zip(matrices(*p), (1, k-1)):
        f = sp.Poly(sp.Matrix(M).charpoly(x).as_expr(), x)
        iv = f.intervals(eps=sp.Rational(1,10**9))
        assert sum(e for _,e in iv) == f.degree()
        pos = []
        for (lo,hi), e in iv:
            if hi <= 0:
                continue
            assert lo >= 0
            L += mult*e*lo**2
            U += mult*e*hi**2
            pos.append((lo,hi,e))
        cert.append((f.as_expr(),pos,mult))
    den = (r-1)**2*n*n
    print("params (k,j,a,b,c,t,u)",p,"n,omega",n,r,
          "normalized s+ in /10^9:",
          sp.floor(10**9*r*r*L/den),sp.ceiling(10**9*r*r*U/den),
          "polynomials and positive intervals",cert,flush=True)

for layers in (1,2):
    counts = [0]*5
    best, missed = [], []
    def keep(heap, item):
        if len(heap)<3:
            heappush(heap,item)
        elif item>heap[0]:
            heapreplace(heap,item)
    for k,j in product(ks,(1,) if layers==1 else js):
        rows = []
        r = k+j
        for vals in product(sizes,repeat=layers+3):
            a,b = vals[:2]
            c = 0 if layers==1 else vals[2]
            t,u = vals[-2:]
            p = (k,j,a,b,c,t,u)
            J = j*t
            last = c or b
            h = k*(a+b+c)+u
            n = J+h
            d = J+k*last
            counts[0] += 1
            if 2*d*r*r <= (r-1)**2*(2*n-u):
                counts[1] += 1
                continue
            rows.append(p)
            E = J*(J-t+2*h)+k*(k-1)*(a*a+2*a*b+2*b*c)+2*k*last*u
            # E=2m. The full graph is (r+1)-colorable.
            if E*r**3 <= (r+1)*(r-1)**2*n*n:
                counts[2] += 1
                continue
            # Deleting the apex, a single core cell, or a full shadow layer
            # gives an r-colorable induced H. By negative interlacing and
            # Ando-Lin, s+(G) <= E - 2m(H)/r.
            cuts = [2*u*d, 2*a*(J+(k-1)*(a+b)),
                    2*k*b*(J+(k-1)*(a+c)+(0 if c else u))]
            if c:
                cuts.append(2*k*c*(J+(k-1)*b+u))
            cut = min(cuts)
            slack = (r-1)**2*n*n - r*((r-1)*E+cut)
            if slack >= 0:
                counts[3] += 1
            else:
                counts[4] += 1
                keep(missed,(Fraction(-slack,(r-1)**2*n*n),p))
        if not rows:
            continue
        Q,C = zip(*(matrices(*p) for p in rows))
        def positive_energy(M):
            w = np.linalg.eigvals(np.array(M,dtype=float))
            assert np.max(np.abs(w.imag)) < 1e-6
            return np.maximum(w.real,0).__pow__(2).sum(axis=1)
        en = positive_energy(Q)+(k-1)*positive_energy(C)
        n = np.array([j*t+k*(a+b+c)+u for _,_,a,b,c,t,u in rows])
        score = en*(r/(r-1)/n)**2
        for i in np.argsort(score)[-3:]:
            keep(best,(float(score[i]),rows[i]))
    print("layers",layers,"counts [grid, apex discard, color, deletion, unresolved]",counts,
          "largest normalized scores among apex survivors",sorted(best,reverse=True),
          "largest deletion shortfalls",sorted(missed,reverse=True),flush=True)
    for p in dict.fromkeys(p for _,p in sorted(best+missed,reverse=True)):
        exact(p)
```
