```python
from functools import cache
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, lcm

def shapes(k, w):
    panels = []
    for j in range(k):
        b = 2*k + 2 + (k-1-j)*(w-2)
        panels.extend([(b, b+w-1)] * 2)
    shifted = panels + [(2*k+1+r, 2*k+3) for r in range(3)]
    control = panels + [(2*k+1, 2*k+3-r) for r in range(3)]
    lam = tuple(u-i+1 for i, (l, u) in enumerate(shifted, 1))
    mu = tuple(l-i for i, (l, u) in enumerate(shifted, 1))
    assert all(a > b for a, b in zip(lam, lam[1:]))
    assert all(a > b or a == b == 0 for a, b in zip(mu, mu[1:]))
    assert all(0 <= b <= a for a, b in zip(lam, mu))
    assert sum(lam)-sum(mu) == 2*k*w+6
    return shifted, control, lam, tuple(x for x in mu if x)

def engine(t, s):
    @cache
    def rows(h):
        gen = combinations if s else combinations_with_replacement
        return tuple(gen(range(t), h))

    @cache
    def index(h):
        return {x: i for i, x in enumerate(rows(h))}

    @cache
    def projection(width, offset, h, subtract):
        ix = index(h)
        return tuple(ix.get(tuple(v-subtract for v in x[offset:offset+h]), len(ix))
                     for x in rows(width))

    @cache
    def sweeps(h):
        result = []
        for j in reversed(range(h)):
            pairs = []
            for i, x in enumerate(rows(h)):
                if x[j] > 0 and (j == 0 or x[j]-1 >= x[j-1]+s):
                    y = x[:j] + (x[j]-1,) + x[j+1:]
                    pairs.append((i, index(h)[y]))
            result.append(pairs)
        return result

    def transfer(old, ways, new):
        l, u = old
        L, U = new
        start = max(l, L)
        h = min(u, U)-start+1
        assert h > 0
        if h == u-l+1:
            a = ways.copy()
        else:
            a = [0]*len(rows(h))
            for i, count in zip(projection(u-l+1, start-l, h, 0), ways):
                a[i] += count
        # Enlarge later coordinates first: every intermediate tuple stays sorted.
        for pairs in sweeps(h):
            for i, pred in pairs:
                a[i] += a[pred]
        a.append(0)
        return [a[i] for i in projection(U-L+1, start-L, h, s)]

    @cache
    def shifted_tail(b, c):
        # Given top tail row (a,b,c), fix the rightmost entry e in row two.
        return sum((e-b+1-2*s)*(t-e-s) for e in range(c+s, t))

    return rows, transfer, shifted_tail

def interpolate(vals, m):
    d = 2*m
    den = factorial(d)
    dif = [vals[x] for x in range(-m, m+1)]
    a, basis = [0]*(d+1), [1]
    for j in range(d+1):
        scale = dif[0]*(den//factorial(j))
        for i, b in enumerate(basis):
            a[i] += scale*b
        dif = [v-u for u, v in zip(dif, dif[1:])]
        basis = [u+(m-j)*v for u, v in zip([0]+basis, basis+[0])]
    return a, den

def evaluate(a, x):
    result = 0
    for v in reversed(a):
        result = result*x+v
    return result

def control_det(intervals, t):
    mat = []
    for i, (_, alpha) in enumerate(intervals):
        row = []
        for j, (left, _) in enumerate(intervals):
            z = alpha-(left-1)
            n, r = t-1+z, z-i+j
            row.append(comb(n, r) if 0 <= r <= n else 0)
        mat.append(row)
    prev, sign = 1, 1
    for k in range(len(mat)-1):
        if not mat[k][k]:
            p = next((p for p in range(k+1, len(mat)) if mat[p][k]), None)
            if p is None:
                return 0
            mat[p], mat[k] = mat[k], mat[p]
            sign = -sign
        pivot = mat[k][k]
        for i in range(k+1, len(mat)):
            f = mat[i][k]
            for j in range(k+1, len(mat)):
                mat[i][j] = (pivot*mat[i][j]-f*mat[k][j])//prev
            mat[i][k] = 0
        prev = pivot
    return sign*mat[-1][-1]

cases = {(k,w): shapes(k,w) for w in (3,4) for k in range(3,7)}
values = {(k,w,kind): {0: 0} for k,w in cases for kind in ("shifted","control")}
for t in range(1,28):
    for s in (0,1):
        rows, transfer, tail = engine(t,s)
        for (k,w), (sh, ct, lam, mu) in cases.items():
            d = 2*k*w+6
            if t > d//2:
                continue
            ways = [1]*len(rows(w))
            for i in range(1,2*k+1):
                ways = transfer(sh[i-1], ways, sh[i])
            for kind, intervals in (("shifted",sh), ("control",ct)):
                v = transfer(intervals[-3], ways, intervals[-2])
                count = sum(transfer(intervals[-2], v, intervals[-1]))
                if kind == "shifted":
                    assert count == sum(n*tail(b,c) for (_,b,c), n in zip(rows(3), ways))
                values[k,w,kind][-t if s else t] = (-1)**(s*d)*count

best = None
total_pos = {"shifted":0, "control":0}
for (k,w), (sh, ct, lam, mu) in cases.items():
    d, m = 2*k*w+6, k*w+3
    for kind in ("shifted","control"):
        vals = values[k,w,kind]
        a, den = interpolate(vals, m)
        assert a[0] == 0 and a[-1] > 0
        assert all(evaluate(a,x) == den*y for x,y in vals.items())
        if kind == "control":
            assert all(evaluate(a,t) == den*control_det(ct,t) for t in range(1,d+2))
        slope = Fraction(a[1],den)
        assert slope == sum(Fraction((-1)**(j-1)*comb(d,m-j)*(vals[j]-vals[-j]),
                                     j*comb(d,m)) for j in range(1,m+1))
        pos = sum(x > 0 for x in a[1:])
        total_pos[kind] += pos
        height = next(j for j in range(1,m+1) if vals[-j])
        print(k,w,kind,"d",d,"positive",pos,"height",height,
              "slope",slope,"Omega(2)",vals[2])
        neg = [(r, str(Fraction(x,den))) for r,x in enumerate(a) if x<0]
        if neg:
            print("NEGATIVE",kind,k,w,"coefficients",neg,"intervals",sh if kind=="shifted" else ct,
                  "samples from -m through m",[vals[x] for x in range(-m,m+1)])
        if kind == "shifted" and (best is None or slope < best[0]):
            best = (slope,k,w,lam,mu)
print("positive nonconstant coefficient totals:",total_pos)
slope,k,w,lam,mu = best
D = lcm(*range(1,2*k*w+7))
print("minimum shifted slope:",slope,"k,w:",k,w,"lambda:",lam,"mu:",mu,
      "D:",D,"D*slope:",D*slope)
```
