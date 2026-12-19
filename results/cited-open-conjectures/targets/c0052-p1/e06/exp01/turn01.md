```python
from collections import Counter
from functools import cache
from itertools import permutations, product, combinations_with_replacement
from math import comb, gcd, prod
from fractions import Fraction

def triples(d):
    return [(i,j,d-i-j) for i in range(d+1) for j in range(d-i+1)]

@cache
def column(m,e,r):
    p = (1-e,e,e)
    a = tuple(2*i+j for i,j in zip(m,p))
    n = tuple(v+r for v in a)
    out = {}
    for h in triples(r):
        b = tuple(v-2*k for v,k in zip(n,h))
        if min(b)<0:
            continue
        D = [comb(v+k,k) for v,k in zip(b,h)]
        O = [comb(v+k-1,k-1) if k else 0 for v,k in zip(b,h)]
        d0,d1,d2 = D
        u,v,w = O
        det = d0*d1*d2-d0*v*w-d1*u*w-d2*u*v-2*u*v*w
        # Independently evaluate the marked product coefficient.
        C = [Fraction(N*comb(N-k,k),N-k) for N,k in zip(n,h)]
        marked = prod(C)*sum(Fraction(A*k,N) for A,k,N in zip(a,h,n))/r
        assert det == marked and det>=0, (a,r,h,det,marked)
        if det:
            out[tuple(v//2 for v in b)] = det
    return out

def block(P,e,r):
    Q = Counter()
    for m,c in P.items():
        for k,b in column(m,e,r).items():
            Q[k] += c*b
    return Q

def mulform(P,w):
    Q = Counter()
    for m,c in P.items():
        for j,k in enumerate(w):
            if k:
                a = list(m)
                a[j] += 1
                Q[tuple(a)] += c*k
    return Q

def primitive(f):
    while f and f[-1]==0:
        f.pop()
    if not f:
        return []
    g = gcd(*f)
    return [v//g for v in f]

def sturm(f):
    f = primitive(list(f))
    if len(f)<=1:
        return 0,[]
    seq = [f,primitive([i*f[i] for i in range(1,len(f))])]
    while len(seq[-1])>1:
        a,b = seq[-2][:],seq[-1]
        while len(a)>=len(b):
            shift = len(a)-len(b)
            L = abs(b[-1])
            k = a[-1]*(1 if b[-1]>0 else -1)
            a = [L*x for x in a]
            for j,v in enumerate(b):
                a[shift+j] -= k*v
            a = primitive(a)
        if not a:
            break
        seq.append([-v for v in a])
    plus = [s[-1]>0 for s in seq]
    minus = [(s[-1]*(-1)**(len(s)-1))>0 for s in seq]
    V = lambda s: sum(a!=b for a,b in zip(s,s[1:]))
    vm,vp = V(minus),V(plus)
    more,tail = sturm(seq[-1]) if len(seq[-1])>1 else (0,[])
    return vm-vp+more,[(len(f)-1,vm,vp)]+tail

assert sturm([0,0,1,0,1])[0]==2
unit = {(0,0,0):1}
ex = block(block(unit,0,2),0,2)
assert ex == {(1,1,0):3,(1,0,1):3,(0,2,0):1,(0,1,1):10,(0,0,2):1}

def conv(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j] += x*y
    return c

@cache
def line_monomial(m,A,B):
    f = [1]
    for k,a,b in zip(m,A,B):
        f = conv(f,[comb(k,i)*a**(k-i)*b**i for i in range(k+1)])
    return f

def line(P,A,B):
    d = sum(next(iter(P)))
    f = [0]*(d+1)
    for m,c in P.items():
        for j,v in enumerate(line_monomial(m,A,B)):
            f[j] += c*v
    return f

lines = list(dict.fromkeys((a,(1,1,1)) for t in [(0,0,1),(0,1,2),(0,1,4),(0,1,10)]
                           for a in permutations(t)))
lines += [((0,1,0),(1,2,3)),((0,0,1),(2,5,1)),((1,0,2),(3,1,2))]
forms = [(1,1,0),(0,1,1),(1,0,1),(1,1,1),(3,1,1),(1,3,1),(1,1,3),
         (1,5,0),(0,1,5),(5,0,1),(1,2,4),(4,2,1)]
weights = [(1,1),(1,3),(3,1),(1,10),(10,1)]

def inputs(kind):
    if kind in ('XY','YZ'):
        for d in range(4):
            for m in triples(d):
                for a,b in weights:
                    w = (a,b,0) if kind=='XY' else (0,a,b)
                    yield (m,w),mulform({m:1},w)
    else:
        for d in (2,3):
            for ws in combinations_with_replacement(forms,d):
                P = unit
                for w in ws:
                    P = mulform(P,w)
                yield ws,P

for e,r in product(range(2),(2,3,4)):
    for d in range(7):
        for m in triples(d):
            column(m,e,r)
print("determinant = marked product: both parities, r=2,3,4, all reduced monomials through degree 6")
for kind in ('XY','YZ','products'):
    for e,r in product(range(2),(2,3,4)):
        ntests = 0
        witness = None
        for desc,P in inputs(kind):
            Q = block(P,e,r)
            for A,B in lines:
                f = line(Q,A,B)
                nr,cert = sturm(f)
                ntests += 1
                if nr<len(f)-1:
                    witness = (desc,A,B,f,nr,cert)
                    break
            if witness is not None:
                break
        print(kind,"input parity",e,"r",r,"lines tested",ntests,
              "first failure (input,offset,direction,coeffs ascending,real count,Sturm data):",witness,flush=True)
```
