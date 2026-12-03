```python
import sympy as s
from functools import lru_cache
from collections import Counter
from math import gcd

# Can the obstruction already occur on powers of an actual small tree
# enumerator? These powers are stable inputs, not assumed to be trees.
# For q^m, remove q^(m-2) before doing any Sturm computation.
X,Y,Z,t,m = s.symbols("X Y Z t m")
S,H,K = Y+Z,X*(Y+Z)+Y*Z,X*Y*Z

@lru_cache(None)
def mon(e,r):
    if not r:
        return {e:1}
    if not any(e):
        return {}
    j = next(i for i,v in enumerate(e) if v)
    v = list(e)
    v[j] -= 1
    out = Counter()
    for k,c in mon(tuple(v),r).items():
        h = list(k)
        h[j] += 1
        out[tuple(h)] += c
    for i in range(3):
        v[i] += int(i!=j)
    out.update(mon(tuple(v),r-1))
    return dict(out)

@lru_cache(None)
def F(p):
    if not p:
        return {(1,0,0):1}
    out = Counter()
    for e,c in F(p[:-1]).items():
        for k,b in mon(e,p[-1]).items():
            out[k] += c*b
    return dict(out)

def comps(n):
    if n==0:
        yield ()
    for k in range(1,n+1):
        for p in comps(n-k):
            yield (k,)+p

def Q(p):
    return sum(c*X**(i//2)*Y**(j//2)*Z**(k//2) for (i,j,k),c in F(p).items())

D = lambda q: sum(s.diff(q,v) for v in (X,Y,Z))
W = lambda q: Y*Z*s.diff(q,X)+X*Z*s.diff(q,Y)+X*Y*s.diff(q,Z)
def coeffs(q,A,odd):
    V,C = (3*X+S,2*X*S) if odd else (S,2*Y*Z)
    dq = D(q)
    return [s.Poly(u,X,Y,Z).terms() for u in (
        q*q*(V*A+(2*H+C)*D(A)-W(A)+2*K*D(D(A))),
        q*(A*((2*H+C)*dq-W(q)+2*K*D(dq))+4*K*D(A)*dq),
        2*K*A*dq*dq)]

def specialize(terms,a,b,deg):
    # Evaluate at X=b, Y=b*t, Z=a. All three components have equal degree.
    acc = [0]*(deg+1)
    for (i,j,k),c in terms:
        acc[j] += int(c)*b**(i+j)*a**k
    return acc

def prim(h):
    while h and not h[-1]:
        h.pop()
    if not h:
        return []
    g = gcd(*h)
    return [c//g for c in h]

def counts(h):
    a = prim(h[:])
    d = len(a)-1
    b = prim([j*a[j] for j in range(1,len(a))])
    plus,minus = [],[]
    while a:
        plus.append(a[-1]>0)
        minus.append(a[-1]*(-1)**(len(a)-1)>0)
        if not b:
            break
        r = a[:]
        while len(r)>=len(b):
            k = len(r)-len(b)
            g = gcd(r[-1],b[-1])
            u,v = abs(b[-1])//g,(r[-1]//g)*(1 if b[-1]>0 else -1)
            r = [u*w for w in r]
            for i,c in enumerate(b):
                r[k+i] -= v*c
            r = prim(r)
        a,b = b,[-c for c in r]
    var = lambda v:sum(i!=j for i,j in zip(v,v[1:]))
    return d,d-len(a)+1,var(minus),var(plus)

zs = list(dict.fromkeys([s.Rational(-a,b) for b in (1,2,4,8,16,32,64,128,256,512,1024)
                         for a in (1,3,7)] + [s.Rational(-1,5),s.Rational(-1,7),
                                              s.Rational(-1,10),s.Rational(-1,100)]))
ms = list(range(2,13))+[16,24,32,48,64,96,128,256,512,1024,4096,16384]
best = {}
def test(key,p,q,A,odd):
    degree = s.Poly(q,X,Y,Z).total_degree()
    extra = int(A!=1)
    limit = best[key][0] if key in best else 10**8
    if 2*degree+extra>=limit:
        return
    deg = 2*degree+extra+1
    jets = coeffs(q,A,odd)
    for z in zs:
        u,v,w = [specialize(c,int(z.p),int(z.q),deg) for c in jets]
        for k in ms:
            input_degree = k*degree+extra
            if input_degree>=limit:
                break
            h = [a+k*b+k*(k-1)*c for a,b,c in zip(u,v,w)]
            d,sq,lo,hi = counts(h)
            if lo-hi<sq:
                best[key] = (input_degree,p,q,A,odd,k,z,prim(h))
                limit = input_degree
                break

# All actual inputs here were independently certified stable in the
# exhaustive pencil test; a product of copies of one remains stable.
seen = set()
for n in range(4,8):
    for p in sorted(comps(n),key=lambda p:(len(p),p)):
        q = Q(p)
        key = (n%2,q)
        if key in seen:
            continue
        seen.add(key)
        test(("power of tree Q",n%2),p,q,s.Integer(1),n%2)

# A single explicitly stable, star-normalized quadratic for both parities.
# G = (X+lY+hZ)(X+hY+lZ), l+h=3, l*h=1, l,h>0.
G = X**2+3*X*S+S**2+5*Y*Z
for odd in (0,1):
    test(("normalized quadratic",odd),None,G,s.Integer(1) if odd else S,odd)

for key,(degree,p,q,A,odd,k,z,h) in best.items():
    f = s.Poly.from_list(h[::-1],t)
    g = s.Poly(q.subs({X:1,Y:t,Z:z}),t)
    fullsf = (g*f if k>2 else f).sqf_part()
    assert fullsf.count_roots(-s.oo,s.oo)<fullsf.degree()
    print("class",key,"generator composition",p,"q",q,"input",A,"times q^",k,
          "input degree",degree,"z",z,"primitive residual ascending",h,
          "residual (degree,square-free degree,V-,V+)",counts(h),
          "full square-free degree / real count",fullsf.degree(),
          fullsf.count_roots(-s.oo,s.oo),flush=True)

    # Seek an entire infinite family: a negative discriminant for every
    # m >= B, certified by the signs of Delta(B+m)'s monomial coefficients.
    if s.Poly(q,X,Y,Z).total_degree()==2:
        deg = 2*2+int(A!=1)+1
        u,v,w = [specialize(c,int(z.p),int(z.q),deg) for c in coeffs(q,A,odd)]
        symbolic = s.Poly(sum((a+m*b+m*(m-1)*c)*t**i
                              for i,(a,b,c) in enumerate(zip(u,v,w))),t)
        delta = s.Poly(symbolic.discriminant(),m).primitive()[1]
        if delta.LC()<0:
            B = k
            while not all(c<0 for c in delta.shift(B).all_coeffs()):
                B *= 2
            left,right = 2,B
            while left<right:
                mid = (left+right)//2
                if all(c<0 for c in delta.shift(mid).all_coeffs()):
                    right = mid
                else:
                    left = mid+1
            print("uniform non-tree obstruction for all m >=",left,
                  "at z",z,"primitive disc degree",delta.degree(),
                  "all coefficients of Delta(m+B) negative; primitive leading/constant",
                  delta.LC(),delta.eval(left),flush=True)
print("Actual generators tested by parity:",
      dict(Counter(odd for odd,q in seen)),
      "obstruction classes",list(best))
```
