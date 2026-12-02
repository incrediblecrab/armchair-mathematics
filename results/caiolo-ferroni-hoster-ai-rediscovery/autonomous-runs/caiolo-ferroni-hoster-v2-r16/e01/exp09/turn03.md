```python
from math import comb, cos, pi, isqrt
from fractions import Fraction
from collections import Counter
import numpy as np

R, Q = 22, 4096
T = lambda r: r*(r-1)//2
B = [[(-1)**i*comb(j-i,i) for i in range(j//2+1)] for j in range(R+1)]

def pencil_data(q):
    G = [[int(j == 0) for j in range(R+1)] for n in range(R+1)]
    for n in range(1,R+1):
        for j in range(1,n+1):
            G[n][j] = G[n-1][j-1] + q**j*G[n-1][j]
    full = [[1]]
    data = {}
    for r in range(1,R+1):
        d = (r-1)//2
        a = [(-1)**(r+1)*v for v in B[r-1]]
        b,c = a[:],a[:]
        for j in range(1,r):
            v = [0]*(d+1)
            for k,x in enumerate(B[j]):
                for i,y in enumerate(full[r-j]):
                    v[i+k] += x*y
            s = (-1)**(j+1)
            n = G[r][j]
            n1 = n-G[r-1][j]
            n2 = n1-(q-2)*(G[r-1][j]-G[r-2][j])
            for i,y in enumerate(v):
                a[i] += s*n*y
                b[i] += s*n1*y
                c[i] += s*n2*y
        full.append(a)
        if r>=5:
            data[r] = [tuple(x*q**i for i,x in enumerate(p)) for p in (a,b,c)]
    return data

def signed_values(p, nodes):
    ans = [p[0]]
    for i,t in enumerate(nodes,1):
        u,v = -t.numerator,t.denominator
        h,powv = p[-1],1
        for c in reversed(p[:-1]):
            powv *= v
            h = h*u+c*powv
        ans.append((-1)**i*h)
    return ans+[p[-1]]

def node(x):
    return Fraction(round(x*10**8),10**8)

# Common separators for the two limiting gamma polynomials after z=q*y:
# I_{r-2}(y) and y*I_{r-4}(y), where I_n is the path independence polynomial.
tail_nodes = {r: [node((1/cos(k*pi/r)**2+1/cos(k*pi/(r-2))**2)/8)
                  for k in range(1,(r-1)//2)] for r in range(5,R+1)}
rows = {}
for q in range(Q,Q+T(R)+1):
    for r,ps in pencil_data(q).items():
        if q-Q<=T(r):
            for h,p in enumerate(ps):
                for i,v in enumerate(signed_values(p,tail_nodes[r])):
                    rows.setdefault((r,h,i),[]).append(v)
tail_bad = []
diffs = Counter()
for key,L in rows.items():
    first = True
    while L:
        diffs[(L[0]>0)-(L[0]<0)] += 1
        if L[0]<0 or (first and L[0]==0):
            tail_bad.append((key, len(rows[key])-len(L)))
            break
        L = [y-x for x,y in zip(L,L[1:])]
        first = False
print("tail q>=4096: sign polynomials, forward-difference counts, failures:",
      len(rows),dict(diffs),len(tail_bad),tail_bad[:10],flush=True)

def finite_nodes(ps):
    roots = []
    for p in ps:
        m = max(p)
        w = np.roots([(-1)**i*(p[i]/m) for i in reversed(range(len(p)))])
        if any(abs(x.imag)>1e-5 or x.real<=0 for x in w):
            return None
        roots.append(sorted(x.real for x in w))
    ns = []
    for i in range(len(roots[0])-1):
        a,b = max(v[i] for v in roots),min(v[i+1] for v in roots)
        if not a<b:
            return None
        ns.append(node((a+b)/2))
    if not all(min(signed_values(p,ns))>0 for p in ps):
        return None
    return ns

primes = [q for q in range(2,Q) if all(q%p for p in range(2,isqrt(q)+1))]
finite_bad = []
groups = Counter()
for q in primes:
    for r,ps in pencil_data(q).items():
        if finite_nodes(ps) is not None:
            groups["one common separator list"] += 1
        elif finite_nodes(ps[:1]) is not None and finite_nodes(ps[1:]) is not None:
            groups["separate undeleted check"] += 1
        else:
            finite_bad.append((q,r))
print("finite primes, (q,r) pairs, exact separator successes, failures:",
      len(primes),len(primes)*(R-4),dict(groups),len(finite_bad),finite_bad[:20])
print("sample tail separators (r=9; positives t tested at z=-q*t):",tail_nodes[9])
```
