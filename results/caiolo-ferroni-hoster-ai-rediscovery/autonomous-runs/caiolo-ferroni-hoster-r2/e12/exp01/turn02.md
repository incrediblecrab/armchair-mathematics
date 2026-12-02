```python
from math import comb, sqrt, isfinite
from fractions import Fraction
from functools import cache
from time import monotonic
import numpy as np

# Ascending coefficients in Z[t]/(t^9); all target degrees are <= 8.
D = 9
def zeros(*shape):
    return np.zeros(shape, dtype=object)

unit = zeros(D)
unit[0] = 1
S = [unit, unit]
for e in range(2, 18):
    p = S[-1].copy()
    p[1:] -= S[-2][:-1]
    S.append(p)
K = [None] + [(-1)**(e+1)*S[e] for e in range(1,18)]
L = [None] + [(-1)**(e+1)*S[e-1] for e in range(1,18)]

def mul(P, b):
    # Supports either one polynomial or a matrix with polynomial rows.
    out = P*b[0]
    for j in range(1,D):
        if b[j]:
            out[...,j:] += b[j]*P[...,:-j]
    return out

@cache
def shift(N, v):
    return np.array([[comb(v,j-i) if 0 <= j-i <= v else 0
                      for j in range(N)] for i in range(N)], dtype=object)

def engine(q):
    @cache
    def g(i,u):
        return 1 if u in (0,i) else g(i-1,u-1)+q**u*g(i-1,u)

    @cache
    def F(i,b):
        if not i+b:
            return unit
        return sum((g(i,u)*comb(b,v)*step(u,v,i+b-u-v,False)
                    for u in range(i+1) for v in range(b+1) if u+v<i+b),
                   zeros(D))

    @cache
    def step(i,b,e,final):
        return mul(F(i,b), (L if final else K)[e])

    @cache
    def R(a,s,j):
        # Augmented entry for a full first uniform block and j coloops,
        # in the unshifted binom(n,p) basis.
        V = zeros(a+s,D)
        for i in range(a+1):
            for p in range(a+s-i):
                for z in range(j+1):
                    V[p] += (g(a,i)*comb(j,z) *
                             step(i,p+z,a+s+j-i-p-z,False))
        for z in range(j):
            V += comb(j,z)*mul(R(a,s,z),K[j-z])
        return V

    def matrix(a,s,h):
        r = a+s+h
        A = zeros(a+s,a+h,D)
        for i in range(a):
            b = a-i-1
            for k in range(s+b+1):
                for l in range(h+b-max(0,k-s)+1):
                    A[k,l] += g(a,i)*step(i,k+l,r-i-k-l,True)
        for k in range(s):
            for l in range(h):
                A[k,l] += step(a,k+l,s+h-k-l,True)
            A[k,:,:] += mul(R(a,h,k),L[s-k])
        for l in range(h):
            A[:,l,:] += mul(R(a,s,l),L[h-l])
        B = (shift(a+s,s+1) @ A.reshape(a+s,-1)).reshape(A.shape)
        return shift(a+h,h+1) @ B
    return matrix

def cert(rows):
    # Seek common separators of the Newton rows. Only the exact integer
    # inequalities can return a certificate; numerical roots just propose it.
    P = [tuple(map(int,p)) for p in rows]
    P = [p for i,p in enumerate(P) if i==0 or any(p)]
    d = len(P[0])-1
    if min(P[0][0],P[0][-1])<=0 or any(min(p[0],p[-1])<0 for p in P):
        return None
    lo,hi = [0.]*(d-1),[float('inf')]*(d-1)
    used,pending = set(),{0}
    while pending:
        for i in pending:
            p = P[i]
            last = max(j for j,c in enumerate(p) if c)
            if last<d-1:
                return None
            b = max(map(abs,p))
            roots = np.roots([c/b for c in p[:last+1][::-1]])
            if any(not isfinite(z.real) or z.real>1e-8 or
                   abs(z.imag)>1e-7*max(1.,abs(z.real)) for z in roots):
                return None
            rr = sorted(max(0.,-float(z.real)) for z in roots)+[float('inf')]*(d-last)
            for j in range(d-1):
                lo[j],hi[j] = max(lo[j],rr[j]),min(hi[j],rr[j+1])
        used.update(pending)
        pts = []
        for u,v in zip(lo,hi):
            if not u<v or not isfinite(v):
                return None
            f = Fraction(sqrt(u*v) if u else v/2)
            for B in (8,32,128,1024,10000):
                y = f.limit_denominator(B)
                if u+(v-u)*0.03 < float(y) < v-(v-u)*0.03:
                    f = y
                    break
            pts.append(-f)
        if any(v>=u for u,v in zip([0]+pts,pts)):
            return None
        weights = [[(-1)**(j+1)*y.numerator**k*y.denominator**(d-k)
                    for k in range(d+1)] for j,y in enumerate(pts)]
        pending = set()
        for i,p in enumerate(P):
            for w in weights:
                z = sum(c*v for c,v in zip(p,w))
                if z<0 or (i==0 and z==0):
                    if i in used:
                        return None
                    pending.add(i)
                    break
        if not pending:
            return tuple(map(str,pts))

def at(V,k):
    return sum(comb(k,j)*v for j,v in enumerate(V[:k+1]))

start = monotonic()
miss = []
for q in (3,5,7,9):
    matrix = engine(q)
    assert tuple(matrix(1,1,1)[0,0,:2]) == (4,5)
    counts = dict(triples=0,all_sizes=0,slices=0,immediate=0,tail=0,prefix_integers=0)
    for r in range(9,18):
        d = (r-1)//2
        for a in range(1,r-1):
            for s in range(1,(r-a)//2+1):
                h = r-a-s
                M = matrix(a,s,h)
                assert not np.any(M[:,:,d+1:])
                M = M[:,:,:d+1]
                whole = cert(M.reshape(-1,d+1))
                counts['triples'] += 1
                counts['all_sizes'] += whole is not None
                orders = [(s,h,M)]
                if s<h:
                    orders.append((h,s,M.transpose(1,0,2)))
                for ss,hh,A in orders:
                    for e in (1,2,4,8):
                        counts['slices'] += 1
                        V = at(A,e-1)
                        C = whole if whole is not None else cert(V)
                        if C is not None:
                            counts['immediate'] += 1
                            if q==9 and (a,ss,hh,e) in ((15,1,1,8),(12,4,1,8)):
                                print("example (a,s,h,q,n,m0)",(a,ss,hh,q,ss+e,hh+1),
                                      "Gamma(m0)",V[0].tolist(),"separators",C,
                                      "nonzero Newton rows",sum(any(p) for p in V),flush=True)
                            continue
                        for z in (1,2,4,8,16,32,64):
                            if cert(shift(len(V),z) @ V) is None:
                                continue
                            if all(cert([at(V,k)]) is not None for k in range(z)):
                                counts['tail'] += 1
                                counts['prefix_integers'] += z
                                break
                        else:
                            miss.append((a,ss,hh,q,ss+e))
    print("q",q,counts,"unresolved cumulative",len(miss),
          "elapsed",round(monotonic()-start,1),flush=True)
print("unresolved (a,s,h,q,n)",miss)
```
