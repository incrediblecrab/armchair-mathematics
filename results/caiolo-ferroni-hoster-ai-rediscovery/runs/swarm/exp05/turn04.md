```python
from fractions import Fraction
from math import comb, gcd
from time import monotonic

# Follow the small-m, large-k regime where the rank-75 search found
# the closest gamma roots. Compute in the ordinary x basis independently.
ms = (5, 8, 12)
ps = {m-1 for m in ms}
states = [(p, c) for p in range(1, max(ps)+1) for c in (False, True)
          if (c and p in ps) or (not c and p < max(ps))]
history = {s: [] for s in states}
t0 = monotonic()

def add_symmetric(dst, half, degree, mult):
    for i, x in enumerate(half):
        y = mult*x
        dst[i] += y
        if degree-i != i:
            dst[degree-i] += y

def pal_half(S, degree):
    # First half of (S(x)-x^(degree+1)S(1/x))/(1-x).
    a, v = [], 0
    for i in range(degree//2+1):
        h = degree+1-i
        v += S[i] - (S[h] if h < len(S) else 0)
        a.append(v)
    return a

def gamma(h, degree):
    h = h[:]
    for i in range(len(h)):
        for t in range(i+1, len(h)):
            h[t] -= h[i]*comb(degree-2*i, t-i)
    return h

def certify(g):
    # Count distinct negative zeros by exact sign changes on dyadic intervals.
    D = gcd(*g)
    g = [x//D for x in g]
    n = len(g)-1
    assert min(g) > 0
    diffs = [a.bit_length()-b.bit_length() for a,b in zip(g,g[1:])]
    emin, emax = min(diffs)-2, max(diffs)+2
    signs = {}
    def sign(a,e):
        shift = (a & -a).bit_length()-1
        a, e = a >> shift, e+shift
        if (a,e) in signs:
            return signs[a,e]
        v = g[-1]
        if e >= 0:
            z = -(a << e)
            for x in reversed(g[:-1]):
                v = v*z+x
        else:
            for j,x in enumerate(reversed(g[:-1]),1):
                v = (x << (-e*j))-a*v
        s = (v>0)-(v<0)
        signs[a,e] = s
        return s

    for level in range(9):
        boxes = []
        N = 1 << level
        for e in range(emin,emax):
            h = e-level
            left = sign(N,h)
            for a in range(N,2*N):
                right = sign(a+1,h)
                if left == 0:
                    boxes.append((a,a,h,0))
                elif left*right < 0:
                    boxes.append((a,a+1,h,left))
                left = right
        if len(boxes) == n:
            break
    else:
        return None, (len(boxes), n, emin, emax)

    intervals = []
    for a,b,e,s in boxes:
        for _ in range(10):
            if a == b:
                break
            mid = a+b
            a, b, e = 2*a, 2*b, e-1
            u = sign(mid,e)
            if not u:
                a = b = mid
            elif u == s:
                a = mid
            else:
                b = mid
        scale = Fraction(2)**e
        intervals.append((a*scale,b*scale))
    lows = [c/b for (a,b),(c,d) in zip(intervals,intervals[1:])]
    highs = [d/a for (a,b),(c,d) in zip(intervals,intervals[1:])]
    lo, hi = min(lows), min(highs)
    return n, (10000*lo.numerator//lo.denominator,
               -(-10000*hi.numerator//hi.denominator))

qrow = [1]
tested = 0
targets = {2, 68, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224}
for k in range(225):
    if k:
        qrow = [1]+[qrow[i-1]+(qrow[i] << i) for i in range(1,k)]+[1]
    full_free = {}
    for p,circ in states:
        r = p+k
        # B sums over kernel subspaces for one fixed projection.
        B = [0]*(r+1)
        for i,half in enumerate(history[p,circ]):
            N = qrow[i] << (p*(k-i))
            add_symmetric(B,half,p+i,-N if (k-i)%2 else N)
        S = [-x for x in B]
        S[0] += 1 if r%2 else -1
        for b in range(1,p):
            N = comb(p+int(circ), b)
            if (p-b)%2 == 0:
                N = -N
            for t,x in enumerate(full_free[b]):
                S[t] += N*x
        F = pal_half(S,r)
        history[p,circ].append(F)
        if not circ:
            add_symmetric(B,F,r,1)
            full_free[p] = B
        elif k in targets:
            g = gamma(pal_half(S,r-1),r-1)
            if (p,k) == (4,2):
                assert g == [1860,25073,27519]
            n, bounds = certify(g)
            print("m,k", (p+1,k), "rank",r,"gamma roots",n,
                  "10000*min adjacent magnitude ratio enclosed by", bounds,
                  "seconds",round(monotonic()-t0,1),flush=True)
            if n is None:
                print("unresolved at dyadic resolution; not a counterexample", flush=True)
                raise SystemExit
            tested += 1
    if monotonic()-t0 > 210:
        break
print("completed target k:", sorted(t for t in targets if t <= k),
      "for all m =",ms,"certified pairs",tested,flush=True)
```
