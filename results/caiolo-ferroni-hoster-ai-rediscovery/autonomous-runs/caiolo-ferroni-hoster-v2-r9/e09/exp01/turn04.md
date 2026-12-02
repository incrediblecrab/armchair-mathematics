```python
from functools import cache
from fractions import Fraction as Q
from math import comb, gcd, isqrt
import numpy as np

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def gamma(h):
    h = list(h)
    n = len(h)-1
    g = []
    for i in range(n//2+1):
        a = h[i]
        g.append(a)
        for j in range(n-2*i+1):
            h[i+j] -= a*comb(n-2*i,j)
    assert not any(h)
    return tuple(g)

# K(q,f): the coefficient of all f marked size increments m_i-2
# in J for q Boolean atoms and f full rank-two factors. A lower
# flat missing any marked factor contributes zero to this coefficient.
@cache
def K(q,f):
    n = q+2*f
    if n == 0:
        return (1,)
    out = [0]*(n+1)
    for h in range(f+1):
        for a in range(q+1):
            k = q-a+f-h
            if k:
                w = comb(q,a)*comb(f,h)
                p = KW(a+f-h,h,k)
                for i,v in enumerate(p):
                    out[i] -= w*v
    return tuple(out)

@cache
def KW(q,f,k):
    p = K(q,f)
    out = []
    v = 0
    for i in range(len(p)+k):
        if i<len(p):
            v += p[i]
        if i>k:
            v -= p[i-1-k]
        out.append(-v if k%2 else v)
    return tuple(out)

def linear(rows,weights):
    return tuple(sum(w*a for w,a in zip(weights,col) if w)
                 for col in zip(*rows))

def endpoint_rows(r):
    d = r//2
    P = {}
    total = zero = 0
    for s in range(r):
        b0 = max(d+1,s)
        N = r-1-s
        # Coefficient in the baseline is sum_j binom(2(b-s),j) A[j].
        # The unmarked size-two blocks furnish 2(b-s) Boolean atoms.
        A = [gamma(linear([KW(s-f+j,f,N-j-f)
                           for f in range(min(s,N-j)+1)],
                          [comb(s,f) for f in range(min(s,N-j)+1)]))
             for j in range(N+1)]
        if s<=d:
            corr = linear(A,[C(2*(d-s),j) for j in range(N+1)])
        for k in range(N+1):
            # Delta_b^k binom(2(b-s),j) at b=b0, via (2z+z^2)^k.
            w = [sum(comb(k,u)*2**(k-u)*C(2*(b0-s),j-k-u)
                     for u in range(min(k,j-k)+1)) for j in range(N+1)]
            p = linear(A,w)
            candidates = [p]
            if s<=d:
                n = C(b0-s,d-s-k)
                candidates.append(tuple(a-n*h for a,h in zip(p,corr)))
            for e,row in enumerate(candidates):
                total += 1
                g = gcd(*row)
                if g:
                    P.setdefault(tuple(v//g for v in row),(s,e,k))
                else:
                    zero += 1
    return P,total,zero

def ev(p,z):
    a,b = z.numerator,z.denominator
    v,den = p[-1],1
    for c in reversed(p[:-1]):
        den *= b
        v = -a*v + den*c
    return v

def signed_margins(P,nodes):
    return [min((-1)**i*ev(p,z) for p in P) for i,z in enumerate(nodes)] + [
        min(p[-1] for p in P)]

def exact_nodes(P):
    h = len(next(iter(P)))-1
    lo = [0.]*h
    hi = [float("inf")]*h
    owners = [[None,None] for _ in range(h)]
    for p,label in P.items():
        a = np.roots(np.array(p[::-1],dtype=float)/max(map(abs,p)))
        if np.any(a.imag != 0) or np.any(a.real >= 0):
            return None,("numerical scouting inconclusive",label)
        for j,y in enumerate(sorted(-a.real)):
            if y>lo[j]:
                lo[j] = y
                owners[j][0] = label
            if y<hi[j]:
                hi[j] = y
                owners[j][1] = label
    nodes = [Q(0)]
    for j in range(h-1):
        L,H = lo[j],hi[j+1]
        if L>=H:
            return None,("no apparent common gap",j,L,H,owners[j][0],owners[j+1][1])
        # Floats only nominate a dyadic test point; all signs are checked in ZZ.
        den = 1
        while int(L*den)+1 >= H*den:
            den *= 2
        nodes.append(Q(int(L*den)+1,den))
    return nodes,None

last = None
for r in range(6,51,2):
    P,total,zero = endpoint_rows(r)
    if r in (6,8,10):
        old = {6:[Q(0),Q(1,4)],8:[Q(0),Q(1,16),Q(1,2)],
               10:[Q(0),Q(1,32),Q(1,8),Q(1)]}[r]
        expected = {6:[1,45,43],8:[1,11690,602,906],
                    10:[1,3462907,198341,9755,31493]}[r]
        assert signed_margins(P,old)==expected
    nodes,reason = exact_nodes(P)
    if reason:
        print("rank",r,"unresolved:",reason,flush=True)
        break
    ms = signed_margins(P,nodes)
    if min(ms)<=0:
        print("rank",r,"rational signs not certified",ms,flush=True)
        break
    print("rank",r,"PASS; rows / zero / distinct",total,zero,len(P),
          "minimum integer margin",min(ms),flush=True)
    last = r,nodes,ms
if last:
    r,nodes,ms = last
    print("last certified rank",r,"nodes z at t=-z",[str(z) for z in nodes],
          "smallest constant / leading coefficient",ms[0],ms[-1])
```
