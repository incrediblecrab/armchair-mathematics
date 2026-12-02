```python
from functools import cache
from fractions import Fraction as Q
from math import comb
import numpy as np
import sympy as sp

@cache
def gb(q,n,k):
    if k < 0 or k > n: return 0
    if k == 0: return 1
    return gb(q,n,k-1)*(q**(n-k+1)-1)//(q**k-1)

def addbox(out,p,weight,width):
    for j,c in enumerate(p):
        z = weight*c
        for i in range(j,j+width):
            out[i] += z

# C(q,d,k) is (-1)^k F* for the rank-k truncation of a d-space.
@cache
def C(q,d,k):
    if k == 0: return (1,)
    p = [0]*(k+1)
    for i in range(k):
        addbox(p,C(q,i,i),-gb(q,d,i),k-i+1)
    return tuple(p)

def gamma(p):
    n = len(p)-1
    work = list(p)
    g = []
    for j in range(n//2+1):
        a = work[j]
        g.append(a)
        for k in range(n-2*j+1):
            work[j+k] -= a*comb(n-2*j,k)
    assert not any(work)
    return tuple(g)

def vertices(q,r,h):
    n,L = r-1,q**(h*(r-1))
    # H* = F* (zeta^rev)^sgn; eliminate F* at the top using Prop. 4.6.
    base = [0]*r
    for i in range(r):
        addbox(base,C(q,i,i),(-1)**(r+1)*gb(q,2*h,i),r-i)
    result = [gamma(base)]
    for d in (h,h-1):
        delta = [(-1)**(r+1)*(v-gb(q,d,n)*w)
                 for v,w in zip(C(q,d,n),C(q,n,n))]
        result.append(gamma([u+L*v for u,v in zip(base,delta)]))
    return result

def flagcheck(q,r,h):
    n = r-1
    L = q**(h*n)
    def flags(d,J):
        f = 1
        for j in reversed(J):
            f *= gb(q,d,j)
            d = j
        return f
    out = []
    for d in (None,h,h-1):
        beta = []
        for mask in range(1<<n):
            J = [j for j in range(1,r) if mask>>(j-1)&1]
            f = flags(2*h,J)
            if d is not None and J and J[-1]==n:
                f += L*(flags(d,J[:-1])-gb(q,d,n)*flags(n,J[:-1]))
            beta.append(f)
        for j in range(n):
            for m in range(1<<n):
                if m>>j&1: beta[m] -= beta[m^(1<<j)]
        g = [0]*(n//2+1)
        for s in range(1<<(n-1)):
            if not (s & (s<<1)):
                g[s.bit_count()] += beta[((1<<n)-1)^s]
        out.append(tuple(g))
    return out

def sign_at(p,z):
    a,b = z.numerator,z.denominator
    v,power = p[-1],1
    for c in reversed(p[:-1]):
        power *= b
        v = v*a+c*power
    return (v>0)-(v<0)

def validates(V,S):
    m = len(V[0])-1
    return (len(S)==m-1 and all(s<0 for s in S)
            and all(a<b for a,b in zip(S,S[1:]))
            and all(p[-1]>0 and p[0]>0
                    and all(sign_at(p,s)==(-1)**(m-1-i)
                            for i,s in enumerate(S)) for p in V))

t = sp.Symbol('t')
def separators(V):
    m = len(V[0])-1
    guesses = [np.roots([float(Q(v,p[0])) for v in reversed(p)]) for p in V]
    if all(max(abs(z.imag) for z in row)<1e-7 for row in guesses):
        roots = [sorted(z.real for z in row) for row in guesses]
        S = [Q(float((max(row[j] for row in roots)+min(row[j+1] for row in roots))/2))
             for j in range(m-1)]
        for den in (16,256,65536,2**40):
            A = [s.limit_denominator(den) for s in S]
            if validates(V,A): return A
    roots = []
    for p in V:
        P = sp.Poly.from_list(list(reversed(p)),gens=t)
        intervals = P.intervals(eps=sp.Rational(1,2**60))
        if len(intervals)!=m or any(k!=1 for I,k in intervals):
            return None
        roots.append([(Q(a),Q(b)) for (a,b),k in intervals])
    S = [(max(row[j][1] for row in roots)+min(row[j+1][0] for row in roots))/2
         for j in range(m-1)]
    return S if validates(V,S) else None

def max_collision(V):
    # Normalize the middle coefficient to 1. The image is a triangle;
    # 4*(A/B)*(C/B) has no interior maximum in the positive quadrant.
    pts = [(Q(a,b),Q(c,b)) for a,b,c in V]
    best = None
    for i,j in ((0,1),(0,2),(1,2)):
        x,y = pts[i]
        u,v = pts[j][0]-x,pts[j][1]-y
        Y = [Q(0),Q(1)]
        if u*v:
            w = -(u*y+v*x)/(2*u*v)
            if 0<w<1: Y.append(w)
        for w in Y:
            z = 4*(x+w*u)*(y+w*v)
            if best is None or z>best[0]: best = (z,i,j,w)
    return best

passed,failed,checks = 0,[],0
bestR = {}
for r in range(5,17):
    count = 0
    for q in (2,3,5):
        for h in (r+1,r+2,2*r):
            V = vertices(q,r,h)
            if r<=8:
                assert flagcheck(q,r,h)==V
                checks += 1
            S = separators(V)
            if S is None:
                failed.append((q,r,h))
            else:
                passed += 1
                count += 1
            if r in (5,6):
                b = max_collision(V)
                if r not in bestR or b[0]>bestR[r][0]:
                    bestR[r] = (b[0],q,h,b[1:3],b[3])
            if (q,r,h) in ((2,5,6),(2,6,7),(5,16,32)):
                print("example", (q,r,h), "separators", S)
                if r<=6: print("vertex gamma, order empty/whole/restricted:",V)
    print("rank",r,"certified",count,"of 9",flush=True)
print("certified triangles:",passed,"flag cross-checks:",checks,"unresolved:",failed)
for r,(ratio,q,h,edge,w) in bestR.items():
    print("rank",r,"largest exact 4AC/B^2:",ratio,"at q,h",q,h,
          "edge",edge,"normalized edge coordinate",w)
```
