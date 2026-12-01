```python
from functools import cache
from fractions import Fraction
from math import comb, gcd, lcm
from time import monotonic

# Fill the untested ranks above 75, including all off-diagonal shapes.
R = 120
start = monotonic()
C = [[comb(n, i) for i in range(n+1)] for n in range(R+1)]
gammas = {r: {} for r in range(76, R+1)}

def addpal(dst, a, degree, weight):
    for i, x in enumerate(a):
        y = weight*x
        dst[i] += y
        if degree-i != i:
            dst[degree-i] += y

def palhalf(S, d):
    out, x = [], 0
    for i in range(d//2+1):
        h = d+1-i
        x += S[i] - (S[h] if h < len(S) else 0)
        out.append(x)
    return out

def gamma(a, d):
    for i, x in enumerate(a):
        row = C[d-2*i]
        for j in range(i+1, len(a)):
            a[j] -= x*row[j-i]
    return a

hist = {}
q = [1]
for k in range(R-3):
    if k:
        q = [1]+[q[i-1]+(q[i] << i) for i in range(1,k)]+[1]
    free = {}
    for p in range(1, R-k+1):
        r = p+k
        weights = [q[i] << (p*(k-i)) for i in range(k)]
        for i in range(k-1,-1,-2):
            weights[i] = -weights[i]
        for circ in ((False,True) if p >= 4 else (False,)):
            hh = hist.setdefault((p,circ), [])
            B = [0]*(r+1)
            for i, (a, w) in enumerate(zip(hh, weights)):
                addpal(B, a, p+i, w)
            S = [-x for x in B]
            S[0] += 1 if r%2 else -1
            for b in range(1,p):
                w = C[p+int(circ)][b] if p+int(circ) <= R else comb(p+1,b)
                if (p-b)%2 == 0:
                    w = -w
                for h, x in enumerate(free[b]):
                    S[h] += w*x
            a = palhalf(S,r)
            hh.append(a)
            if not circ:
                addpal(B,a,r,1)
                free[p] = B
            elif k >= 2 and (r > 75 or (p,k) == (4,2)):
                g = gamma(palhalf(S,r-1),r-1)
                if r <= 75:
                    assert g == [1860,25073,27519]
                else:
                    gammas[r][p+1] = tuple(g)
            if p+k == R:
                del hist[p,circ]
print("Exact polynomials computed for",sum(map(len,gammas.values())),
      "new parameter pairs; seconds",round(monotonic()-start,1),flush=True)

@cache
def scales(n):
    l = lcm(*C[n])
    return [(-1)**i*(l//x) for i,x in enumerate(C[n])]

def isolate(g):
    # Bernstein subdivision of (1-t)^n G(-t/(1-t)) on (0,1).
    n = len(g)-1
    found = []
    def visit(a,k,h):
        signs = [x > 0 for x in a if x]
        v = sum(x != y for x,y in zip(signs,signs[1:]))
        if v == 0:
            return
        if v == 1:
            found.append((Fraction(k,1<<h),Fraction(k+1,1<<h)))
            return
        if h == 180:
            raise ArithmeticError("unresolved cluster")
        left, right = [], []
        for j in range(n,-1,-1):
            left.append(a[0] << j)
            right.append(a[-1] << j)
            a = [x+y for x,y in zip(a,a[1:])]
        visit(left,2*k,h+1)
        if left[-1] == 0:
            t = Fraction(2*k+1,2 << h)
            found.append((t,t))
        visit(right[::-1],2*k+1,h+1)
    visit([a*b for a,b in zip(g,scales(n))],0,0)
    return found

def probes_ok(g, probes):
    if probes is None:
        return False
    n = len(g)-1
    # Power coefficients in t, evaluated at dyadics via integer Horner.
    a = [(-1)**h*sum(C[n-i][h-i]*g[i] for i in range(h+1))
         for h in range(n+1)]
    for j,(num,shift) in enumerate(probes,1):
        v = a[-1]
        for i in range(n-1,-1,-1):
            v = num*v+(a[i] << ((n-i)*shift))
        if v == 0 or (v < 0) != bool(j%2):
            return False
    return True

count = reused = 0
for r, row in gammas.items():
    assert len(row) == r-5
    probes = None
    for m in sorted(row):
        g = row[m]
        n = len(g)-1
        assert n == (r-1)//2 and min(g) > 0
        D = gcd(*g)
        g = [x//D for x in g]
        if probes_ok(g,probes):
            reused += 1
        else:
            boxes = isolate(g)
            if len(boxes) != n:
                import sympy as sp
                z = sp.Symbol("z")
                P = sp.Poly.from_list(row[m][::-1],z)
                print("INSPECT", (m,r-m+1), "gamma ascending", row[m],
                      "exact real isolating intervals with multiplicities",P.intervals(),
                      flush=True)
                raise SystemExit
            mids = [(a[1]+b[0])/2 for a,b in zip(boxes,boxes[1:])]
            probes = [(v.numerator,v.denominator.bit_length()-1) for v in mids]
        count += 1
    if r%5 == 0 or monotonic()-start > 235:
        print("all shapes through rank",r,"new certified",count,"total",2485+count,
              "reused separator certificates",reused,
              "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start > 235:
        break
```
