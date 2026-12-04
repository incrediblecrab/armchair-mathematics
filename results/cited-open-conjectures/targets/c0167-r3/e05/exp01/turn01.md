```python
from math import floor, isqrt, sqrt
from collections import Counter
import numpy as np

# a,b count private leaves; s counts shared leaves; h selects the hub edge.
# p cross-matches private leaves; c leaves on side A form a clique,
# exactly j of them incident to the matching.
def profile(a, b, s, h, p, c, j):
    cells = []
    def cell(size, hubs=(), marked=False):
        if not size:
            return None
        cells.append((size, hubs, marked))
        return len(cells)-1
    cell(1); cell(1)
    cell(s, (0,1))
    cell(a-p-c+j, (0,)); cell(c-j, (0,), True)
    cell(b-p, (1,))
    pairs = []
    for z, mark in ((j, True), (p-j, False)):
        if z:
            pairs.append((cell(z, (0,), mark), cell(z, (1,))))
    k = len(cells)
    ns = [v[0] for v in cells]
    Q = [[0]*k for _ in cells]
    Q[0][1] = Q[1][0] = h
    for i, (z, hubs, mark) in enumerate(cells):
        for v in hubs:
            Q[i][v], Q[v][i] = 1, z
        if mark:
            for t, (w, _, mt) in enumerate(cells):
                if mt:
                    Q[i][t] = w - int(i == t)
    for i,t in pairs:
        Q[i][t] = Q[t][i] = 1

    # On zero-sum coordinates a clique acts as -I and a matching as I.
    paired = {v for pair in pairs for v in pair}
    singles = [(ns[i]-1, -int(cells[i][2])) for i in range(k)
               if i not in paired and ns[i]>1]
    doubles = [(ns[i]-1, -int(cells[i][2])) for i,t in pairs if ns[i]>1]
    deg = [sum(row) for row in Q]
    edges = Counter()
    for i in range(k):
        for t in range(i,k):
            e = ns[i]*Q[i][t]//(2 if t==i else 1)
            if e:
                edges[deg[i]*deg[t]] += e
    m, n = sum(edges.values()), sum(ns)
    assert m == a+b+2*s+h+p+c*(c-1)//2 and n == 2+a+b+s
    H = np.array(Q)*np.sqrt(np.outer(ns,1/np.array(ns)))
    ev = list(np.linalg.eigvalsh(H))
    for mult,v in singles:
        ev.extend([v]*min(mult,2))
    for mult,v in doubles:
        for x in ((v-sqrt(v*v+4))/2, (v+sqrt(v*v+4))/2):
            ev.extend([x]*min(mult,2))
    ev.sort()
    return Q, singles, doubles, edges, n, m, (ev[-1], ev[0], ev[-2])

def above(Q, singles, doubles, u, D):
    # Number of eigenvalues above u/D. Odd u and power-of-two D>1
    # exclude every integral-matrix rational eigenvalue, even at each
    # leading principal submatrix. Bareiss pivots are leading minors.
    k = len(Q)
    M = [[(u if i==j else 0)-D*Q[i][j] for j in range(k)] for i in range(k)]
    prev = 1
    ans = 0
    for i in range(k):
        v = M[i][i]
        assert v
        ans += (v<0) != (prev<0)
        for t in range(i+1,k):
            w = M[t][i]
            for z in range(i+1,k):
                M[t][z] = (v*M[t][z]-w*M[i][z])//prev
        prev = v
    for mult,v in singles:
        ans += mult*(D*v>u)
    for mult,v in doubles:
        t = u-D*v
        det = t*u-D*D
        ans += mult*(int(t<0)+int((t<0)!=(det<0)))
    return ans

def check(par):
    Q, singles, doubles, edges, n, m, estimates = profile(*par)
    for bits in (14, 21, 28, 35):
        D = 1<<bits
        def bracket(x, rank):
            lo = 2*floor((x*D-1)/2)+1
            hi = lo+2
            def count(u):
                return above(Q,singles,doubles,u,D)
            while count(lo)<rank:
                lo -= 2
            while count(hi)>=rank:
                hi += 2
            return lo,hi
        def shifted_square(interval):
            l,u = (v+D for v in interval)
            return (0 if l<=0<=u else min(l*l,u*u), max(l*l,u*u))
        r0=r1=0
        for d,e in edges.items():
            w = (D*e)**2
            z = isqrt(w//d)
            r0 += z
            r1 += z + (z*z*d != w)
        L = bracket(estimates[0],1)
        bot = bracket(estimates[1],n)
        X,Y = shifted_square(L),shifted_square(bot)
        f0 = r0*r0+X[0]+Y[0]-(2*m+n)*D*D
        f1 = r1*r1+X[1]+Y[1]-(2*m+n)*D*D
        if f0>0:
            return 'strong pass', (f0,f1,D*D), None
        if f1<0:
            second = bracket(estimates[2],2)
            gap = (r0-D-second[1], r1-D-second[0], D)
            if gap[0]>0 or gap[1]<0:
                return ('strong fail only' if gap[0]>0 else '#643 FAIL',
                        (f0,f1,D*D), gap)
    return 'unresolved', (f0,f1,D*D), None

counts = Counter()
weakest = []
failures = []
for a in range(7):
    for b in range(7):
        for s in range(3):
            for h in range(2):
                for p in range(min(a,b)+1):
                    if not (s or h or p) or a+b+s<1:
                        continue
                    for c in [0,*range(2,a+1)]:
                        for j in range(max(0,c+p-a),min(c,p)+1):
                            par = (a,b,s,h,p,c,j)
                            label, F, gap = check(par)
                            counts[label] += 1
                            weakest.append((F[1]/F[2],par,F))
                            if label != 'strong pass':
                                failures.append((par,label,F,gap))
print("profile counts:", dict(counts))
print("smallest certified upper endpoints of R^2-T:", sorted(weakest)[:8])
print("first failures or unresolved profiles:", failures[:12])
```
