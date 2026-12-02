```python
from math import comb, gcd
from functools import cache
from fractions import Fraction as Fr
from itertools import accumulate
from time import monotonic
import sympy as sp

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def row(r, terms, chow):
    diff = [0]*(r+2)
    for k,m,p in terms:
        d = r-k
        m *= 1 if d%2 else -1
        for i,v in enumerate(p):
            u = m*v
            diff[i] += u
            diff[i+d+1-int(chow)] -= u
    h = tuple(accumulate(diff))[:r+1-int(chow)]
    assert h == h[::-1]
    return h

@cache
def boolean(k):
    return row(k, ((i,C(k,i),boolean(i)) for i in range(k)), False) if k else (1,)

def terms(a,t,r):
    for k in range(r):
        j = k-t+1
        m = C(a+t,k)-t*C(a,j)-C(a,j-1)
        if m:
            yield k,m,boolean(k)
        if C(a,j):
            yield k,C(a,j),product(j,t)

@cache
def product(a,t):
    return boolean(a+t-1) if t <= 2 else row(a+t-1,terms(a,t,a+t-1),False)

def gvec(h):
    p = list(h)
    D = len(p)-1
    g = []
    for i in range(D//2+1):
        v = p[i]
        g.append(v)
        for j in range(D-2*i+1):
            p[i+j] -= v*C(D-2*i,j)
    assert not any(p)
    return tuple(g)

def gamma(n,s):
    return gvec(row(n-3,terms(s,n-s,n-3),True))

def ev(p,t):
    a,b = t.numerator,t.denominator
    v,power = p[-1],1
    for c in reversed(p[:-1]):
        power *= b
        v = -a*v + c*power
    return v

@cache
def euler_gamma(m):
    if m == 1:
        return (1,)
    p = euler_gamma(m-1)
    return tuple((j+1)*(p[j] if j<len(p) else 0)
                 + ((2*m-4*j)*p[j-1] if j else 0)
                 for j in range((m-1)//2+1))

# Test a canonical choice instead of optimizing numerical separators:
# the d-1 closest-to-zero roots of Gamma(A_{r-1}), r=n-3.
def isolate(p,n):
    if len(p)==1:
        return []
    for mesh in (4,12,48):
        boxes = []
        prev,sgn = Fr(0),1
        for e in range(-n-4,2*n.bit_length()+4):
            for j in range(mesh,2*mesh):
                t = Fr(j << max(0,e), mesh << max(0,-e))
                v = ev(p,t)
                if v == 0:
                    continue
                sign = 1 if v>0 else -1
                if sign != sgn:
                    boxes.append((prev,t))
                prev,sgn = t,sign
        if len(boxes)==len(p)-1:
            return boxes
    raise ArithmeticError(("could not bracket Boolean roots",n))

def bad(n,values,sign):
    v = [sign*x for x in values]
    worst = [2]*n
    for s in range(3,n):
        j = worst[s-1]
        worst[s] = s if (v[s]-v[2])*C(j,2) < (v[j]-v[2])*C(s,2) else j
    for l in range(2,n):
        s = worst[min(l,n-l+1)]
        if C(s,2)*v[l]+(C(n,2)-C(l,2))*(v[s]-v[2]) <= 0:
            return l,s
    return None

def vertex(n,g,l,s):
    return tuple(C(s,2)*a+(C(n,2)-C(l,2))*(b-c)
                 for a,b,c in zip(g[l],g[s],g[2]))

def canonical(n,g):
    r = n-3
    d = (r-1)//2
    p = euler_gamma(r-1)
    for k in (0,-1):
        assert bad(n,[0,0]+[v[k] for v in g[2:]],1) is None
    for j,(lo,hi) in enumerate(isolate(p,n)[:d-1],1):
        sign = (-1)**j
        for rep in range(32):
            left = bad(n,[0,0]+[ev(v,lo) for v in g[2:]],sign)
            right = bad(n,[0,0]+[ev(v,hi) for v in g[2:]],sign)
            if left is None and right is None:
                break
            if left == right and left is not None and rep >= 6:
                q = vertex(n,g,*left)
                x = sp.Symbol("x")
                f = sp.Poly.from_list(list(reversed(q)),gens=x)
                if lo == hi or (sign*ev(q,lo)<0 and sign*ev(q,hi)<0
                                and f.count_roots(-hi,-lo)==0):
                    return ("canonical separator fails",j,left,str(lo),str(hi),q)
            mid = (lo+hi)/2
            val = ev(p,mid)
            if not val:
                lo = hi = mid
            elif val*ev(p,lo)>0:
                lo = mid
            else:
                hi = mid
        else:
            return ("inconclusive canonical bracket",j,str(lo),str(hi))
    return None

# Independent Definition 3.1 inversion on actual flats of the dual of an
# 8-point plane with a 5-line and a 4-line meeting at one point.
def direct(n,blocks):
    E = (1<<n)-1
    def rk(M):
        k = M.bit_count()
        return k if k<=2 else (2 if any((M & L)==M for L in blocks) else 3)
    ranks = [F.bit_count()-3+rk(E^F) for F in range(E+1)]
    flats = sorted((F for F in range(E+1) if all(
        ranks[F|1<<j]>ranks[F] for j in range(n) if not F>>j&1)),
        key=lambda F:(ranks[F],F))
    mu,H = {},{}
    for T in flats:
        if not ranks[T]:
            H[T] = [1]
        else:
            H[T] = [0]*ranks[T]
        for U in flats:
            if U&T != U:
                continue
            if U == T:
                mu[U,T] = 1
                continue
            d = ranks[T]-ranks[U]
            sums = [0]*d
            for V in flats:
                if V!=T and U&V==U and V&T==V:
                    sums[ranks[V]-ranks[U]] += mu[U,V]
            mu[U,T] = -sum(sums)
            for i,c in enumerate(accumulate(sums)):
                for j,v in enumerate(H[U]):
                    H[T][i+j] += (-1)**(d+1)*c*v
    return len(flats),tuple(H[E]),gvec(H[E])

out = direct(8,[0b00011111,0b11110000])
assert out[2] == tuple(a+b-c for a,b,c in zip(gamma(8,5),gamma(8,4),gamma(8,2)))
print("actual 5-line + 4-line: flat count, H*, gamma",out,flush=True)

g8 = [None,None]+[gamma(8,s) for s in range(2,8)]
v8 = [(l,s,vertex(8,g8,l,s)) for l in range(2,8)
      for s in range(2,min(l,9-l)+1)]
print("n=8 conditioned hull: min constant, max 1024*V(-11/32), min leading",
      min(Fr(v[0],C(s,2)) for l,s,v in v8),
      max(Fr(ev(v,Fr(11,32)),C(s,2)) for l,s,v in v8),
      min(Fr(v[-1],C(s,2)) for l,s,v in v8),flush=True)

start = monotonic()
for n in range(6,161):
    g = [None,None]+[gamma(n,s) for s in range(2,n)]
    status = canonical(n,g)
    if status or n%20==0 or monotonic()-start>200:
        print("n",n,status or "canonical PASS","elapsed",round(monotonic()-start,1),flush=True)
    if status or monotonic()-start>200:
        break
```
