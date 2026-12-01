```python
from fractions import Fraction
from math import comb, factorial
from sympy import primerange

def rows(q, R):
    G = [[1]]
    for n in range(1, R + 1):
        a = G[-1] + [0]
        G.append([a[j-1] + q**j*a[j] for j in range(n+1)])
    return G

def interval(n, counts, pg):
    diff = [0]*(n+2)
    for j in range(1, n+1):
        w = (-1)**(j+1)*counts[j]
        for k, c in enumerate(pg[n-j]):
            v = w*c
            diff[k] += v
            diff[k+j+1] -= v
    h, acc = [], 0
    for v in diff[:n+1]:
        acc += v
        h.append(acc)
    h[n] += (-1)**n
    assert h[n] == 0 and h[:n] == h[:n][::-1]
    return h[:n]

def gamma(h):
    n = len(h)-1
    g = []
    for i in range(n//2+1):
        g.append(h[i]-sum(c*comb(n-2*j,i-j) for j,c in enumerate(g)))
    return g

def variations(b):
    s = [v > 0 for v in b if v]
    return sum(a != c for a,c in zip(s,s[1:]))

def split(box):
    lo, hi, b = box
    if lo == hi:
        return [box]
    m, mid = len(b)-1, (lo+hi)/2
    left, right = [], []
    for k in range(m+1):
        left.append(b[0] << (m-k))
        right.append(b[-1] << (m-k))
        b = [v+w for v,w in zip(b,b[1:])]
    result = []
    if variations(left):
        result.append((lo,mid,left))
    if left[-1] == 0:
        result.append((mid,mid,[]))
    right.reverse()
    if variations(right):
        result.append((mid,hi,right))
    return result

def isolate(g, q):
    # Bernstein coefficients on 0<=y<=1 of
    # (1-y)^m Gamma(-q*y/(1-y)), up to a common positive scale.
    m = len(g)-1
    scale = factorial(m)
    b = [v*(-q)**i*(scale//comb(m,i)) for i,v in enumerate(g)]
    boxes = []
    def visit(box, depth):
        lo, hi, coeff = box
        if lo == hi or variations(coeff) == 1:
            boxes.append(box)
        elif depth < 100 and variations(coeff):
            for sub in split(box):
                visit(sub, depth+1)
    visit((Fraction(0),Fraction(1),b), 0)
    return boxes

def certificate(a,c,q):
    if min(a+c) <= 0:
        return "nonpositive gamma coefficient"
    X,Y = isolate(a,q),isolate(c,q)
    m = len(a)-1
    if len(X) != m or len(Y) != m:
        return ("endpoint root counts",len(X),len(Y),m)
    # Seek a rational separator after root i for BOTH endpoints.
    # Their evaluations there have the same strict sign, so this also
    # certifies every convex combination, not just integer t.
    for i in range(m-1):
        for iteration in range(100):
            if max(X[i][1],Y[i][1]) < min(X[i+1][0],Y[i+1][0]):
                break
            if max(X[i][0],Y[i][0]) > min(X[i+1][1],Y[i+1][1]):
                return ("no common separator",i)
            for boxes in (X,Y):
                for j in (i,i+1):
                    sub = split(boxes[j])
                    assert len(sub) == 1
                    boxes[j] = sub[0]
        else:
            return ("separator unresolved",i)
    return None

primes = list(map(int,primerange(2,114))) + [251,997,65537,2147483647]
failures, passed, integer_cases = [], 0, 0
for q in primes:
    R = 48 if q in (2,3,7,31,997,65537,2147483647) else 32
    G = rows(q,R)
    pg = [[1]]
    for n in range(1,R+1):
        pg.append(interval(n,G[n],pg))
    for r in range(8,R+1):
        b = G[r-1]+[0]
        k = G[r-2]+[0,0]
        a = gamma(interval(r,[v-s for v,s in zip(G[r],k)],pg))
        c = gamma(interval(r,[v-(q-1)*w+(q-2)*s
                              for v,w,s in zip(G[r],b,k)],pg))
        reason = certificate(a,c,q)
        if reason is None:
            passed += 1
            integer_cases += q
        else:
            failures.append((r,q,reason))
    if q in (2,997,2147483647):
        print("completed p =",q,"through rank",R,"failures so far",len(failures),flush=True)
print("certified (rank,prime) intervals:",passed,"integer triples:",integer_cases)
print("unresolved or incompatible:",len(failures),failures[:25])
```
