```python
from collections import Counter, defaultdict
from itertools import permutations, accumulate

H = {(0, 0, 0, 0): 1}
for i, l in permutations(range(3), 2):
    for e in (0, 1):
        nxt = defaultdict(int, H)
        for key, c in H.items():
            w = list(key)
            w[i] += 1
            w[l] -= 1
            w[3] += e
            nxt[tuple(w)] -= c
        H = {key: c for key, c in nxt.items() if c}
orb = defaultdict(Counter)
for (x, y, z, e), c in H.items():
    orb[tuple(sorted((x, y, z)))][e] += c

# Finite polynomial identity for the first correction to the Durfee limit.
D, M = Counter(), Counter()
bounds, exceptional = [], []
for delta, h in orb.items():
    L = sum(i*i for i in delta)//2
    d, B = max(delta), max(map(abs, delta))
    for e, c in h.items():
        D[L+e] += c
        for i in delta:
            M[L+e-i] += c
    # Both bounds are minimized over integer v>=0 at v=0 or 1.
    for v in (0, 1):
        quadratic = L-2*B+2+v*(v+d-2)
        denominator = L-d+1+v*(v+d-2)
        bounds.append((quadratic, denominator))
        if denominator == 0:
            exceptional.append((delta, v))
assert all(M[j] == sum(D[j-i] for i in (0, 2, 4))
           for j in set(M) | {j+i for j in D for i in (0, 2, 4)})
print("M=(1+z^2+z^4)D; D =", [D[j] for j in range(max(D)+1)])
print("minimum quadratic and denominator error offsets relative to 2s:",
      min(x for x,y in bounds), min(y for x,y in bounds),
      "denominator equality cases:", exceptional, flush=True)

def factor(f, n, inverse=False):
    if inverse:
        for i in range(n, len(f)):
            f[i] += f[i-n]
    else:
        for i in range(len(f)-1, n-1, -1):
            f[i] -= f[i-n]

def qint(f, n, cap=None):
    length = len(f)+n-1
    if cap is not None:
        length = min(length, cap+1)
    g = []
    a = 0
    for i in range(length):
        if i < len(f):
            a += f[i]
        if i >= n:
            a -= f[i-n]
        g.append(a)
    return g

def test(s):
    # Independent forward projection: each branching summand is just its
    # three Gaussians, with NO pv or norm shift in this direction.
    raw = [0]*(s*s+7)
    for delta, h in orb.items():
        e, f, d = delta
        x, y = s+e, s+f
        if x < 0 or d > s:
            continue
        deg = d*(s-d)+x*y
        b = [1]+[0]*deg
        for n, r in ((s,d), (x+y,x)):
            r = min(r,n-r)
            for i in range(1,r+1):
                factor(b,n-r+i)
                factor(b,i,True)
        T = b.copy()
        for v in range(min(s-d,x,y)):
            p = v+d
            r, c = x-v, y-v
            deg -= p+v+1
            del b[deg+1:]
            # B_(v+1)/B_v for B_v = {s;p}{s;v}{r+c;r}.
            for n in (s-p,s-v,r,c):
                factor(b,n)
            for n in (p+1,v+1,r+c,r+c-1):
                factor(b,n,True)
            assert b[0] == b[-1] == 1
            for i, a in enumerate(b):
                T[i] += a
        for j, c in h.items():
            if c:
                for i, a in enumerate(T):
                    raw[i+j] += c*a
    assert all(c % 6 == 0 for c in raw)
    A = [c//6 for c in raw]
    for i in range(2,s+1):
        for n in (i,i+2,i+4):
            A = qint(A,n)
    E = (5*s*s+9*s)//2
    assert len(A) == E+1 and A[-1] == 1

    # Compare against a stronger upper-edge formula, including j=2s.
    F = [1]
    for n in range(1,3*s+1):
        F = qint(F,n,2*s)
    prefix = list(accumulate(F))
    for j in range(2*s+1):
        pred = F[j] - sum(prefix[j-s-1-i] for i in (0,2,4) if j>=s+1+i)
        pred += int(j == 2*s)
        assert A[E-j] == pred, (s,j,A[E-j],pred)

    lo = next(i for i,c in enumerate(A) if c)
    neg = [(i,c) for i,c in enumerate(A) if c < 0]
    return (lo,E,A[lo],A[-1],sum(c==0 for c in A[lo:]),
            sum(c<0 for c in raw),neg[:1],A[E-s-1])

tot = Counter()
print("s lo E endpoint_coeffs holes inner_negatives first_negative first_unprotected", flush=True)
for s in list(range(2,33))+[36,40,48,64,80]:
    lo,E,left,right,holes,innerneg,neg,edge = test(s)
    tot.update(cases=1, inspected=E+1, below_support=lo, holes=holes,
               inner_negatives=innerneg, cases_with_negative=bool(neg))
    if neg or s in (2,8,16,24,32,36,40,48,64,80):
        print(s,lo,E,(left,right),holes,innerneg,neg,edge,flush=True)
print("TOTAL",dict(tot))
```
