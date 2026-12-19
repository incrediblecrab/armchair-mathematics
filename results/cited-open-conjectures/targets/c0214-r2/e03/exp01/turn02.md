```python
from math import comb, lcm
from fractions import Fraction
from functools import cache
from operator import sub
from time import monotonic

def interval(lo, hi, a=()):
    j = len(a)
    if j == len(hi):
        yield a
    else:
        cap = min(hi[j], max(0, a[-1]-1)) if j else hi[0]
        for x in range(lo[j], cap+1):
            yield from interval(lo, hi, a+(x,))

def connected(mu, lam):
    rows = [(j, j+a+1, j+b) for j, (a, b) in enumerate(zip(mu, lam)) if a < b]
    return all(k == j+1 and max(a,c) <= min(b,d)
               for (j,a,b), (k,c,d) in zip(rows, rows[1:]))

@cache
def weights(d):
    D = lcm(*range(1,d+1))
    return D, [(-1)**(n-1)*comb(d,n)*(D//n) for n in range(1,d+1)]

def independent(mu, lam):
    # Ascending strict chains on the extended interval, without attachment weights.
    S = list(interval(mu, lam))
    ix = {a:i for i,a in enumerate(S)}
    rows = []
    for j in range(len(lam)):
        edges = []
        for i,a in enumerate(S):
            b = a[:j]+(a[j]-1,)+a[j+1:]
            if b in ix:
                edges.append((ix[b],i))
        rows.append(edges)
    p = [0]*len(S)
    p[ix[mu]] = 1
    C = []
    for _ in range(sum(lam)-sum(mu)):
        z = p.copy()
        for edges in rows:
            for i,j in edges:
                z[j] += z[i]
        p = list(map(sub,z,p))
        C.append(p[ix[lam]])
    D = lcm(*range(1,len(C)+1))
    N = sum((-1)**(k-1)*c*(D//k) for k,c in enumerate(C,1))
    return C,D,N

def run():
    start = monotonic()
    seen = set()
    for r in range(3,7):
        cores = tests = zeros = down = ties = up = 0
        least = None
        for mask in range(1 << (r-1)):
            if monotonic()-start > 180:
                print("Checkpoint: first untested (r,mask) =",r,mask,
                      "distinct pairs finished =",len(seen),flush=True)
                return
            nu = tuple(j for j in range(r-1,0,-1) if mask & (1 << (j-1)))
            lam = (r+1,r)+nu
            S = list(interval((0,)*len(lam),lam))
            ix = {a:i for i,a in enumerate(S)}
            targets = [(i,mu,sum(lam)-sum(mu)) for i,mu in enumerate(S)
                       if mu[0]<r+1 and mu[1]<r and connected(mu,lam)]
            cores += len(targets)
            # Within a label, remove rows bottom first, cells right first.
            # Mark a removal exactly when an attachment gets that label.
            ops = []
            for j in reversed(range(len(lam))):
                special, ordinary = [], []
                for i in reversed(range(len(S))):
                    a = S[i]
                    b = a[:j]+(a[j]-1,)+a[j+1:]
                    if b in ix:
                        marked = j < 2 and a[j] == lam[j]
                        (special if marked else ordinary).append((i,ix[b]))
                if special:
                    ops.append((1 if j == 1 else 2,special))
                ops.append((0,ordinary))
            previous = {}
            maxcore = max(m for _,_,m in targets)
            for L in range(9-r,33-r):
                outer = (r+1+L,r+L)+nu
                depth = maxcore+2*L
                p = [0]*len(S)
                p[ix[lam]] = 1
                q = p.copy()
                F = []
                for n in range(1,depth+1):
                    # n=t-label. Separate products for the two determinant terms.
                    for flag, edges in ops:
                        if flag:
                            if flag == 1:
                                x,y = comb(n+L-1,L),comb(n+L,L+1)
                            else:
                                x,y = comb(n+L,L),comb(n+L-1,L-1)
                            for i,h in edges:
                                p[h] += x*p[i]
                                q[h] += y*q[i]
                        else:
                            for i,h in edges:
                                p[h] += p[i]
                                q[h] += q[i]
                    F.append(list(map(sub,p,q)))
                for i,mu,m in targets:
                    d = m+2*L
                    D,w = weights(d)
                    assert F[0][i] == 1
                    N = sum(a*v[i] for a,v in zip(w,F))
                    H = Fraction(N,D)
                    if N < 0:
                        C,E,M = independent(mu,outer)
                        assert Fraction(M,E) == H
                        print("NEGATIVE",r,L,outer,mu,d,H,"C =",C,"D,N =",E,M,flush=True)
                        return
                    if least is None or H < least[0]:
                        least = H,outer,mu,L,d
                    if i in previous:
                        down += H < previous[i]
                        ties += H == previous[i]
                        up += H > previous[i]
                    previous[i] = H
                    zeros += N == 0
                    tests += 1
                    seen.add((outer,mu))
        print("r,cores,tests,zeros,decreases,ties,increases =",r,cores,tests,zeros,down,ties,up,
              "min(H,outer,mu,L,d) =",least,flush=True)
        if r == 3:
            H,outer,mu,L,d = least
            C,D,N = independent(mu,outer)
            assert Fraction(N,D) == H
            print("Independent minimum check: C1,C2,Cd,D,N =",C[0],C[1],C[-1],D,N,flush=True)
    print("Distinct extended pairs =",len(seen),flush=True)

run()
```
