```python
from itertools import product
from math import comb, prod
from collections import Counter
from sympy import Matrix

def ci(degrees):
    h = [1]
    for d in degrees:
        new = [0] * (len(h) + d - 1)
        for i, a in enumerate(h):
            for j in range(d):
                new[i+j] += a
        h = new
    return tuple(h)

def macaulay(a, i):
    result = 0
    for j in range(i, 0, -1):
        if not a:
            break
        n = j
        while comb(n+1, j) <= a:
            n += 1
        a -= comb(n, j)
        result += comb(n+1, j+1)
    assert a == 0
    return result

def profiles(degrees, e, k, cap):
    # Quotient of the given CI. After killing linear relations the ideal
    # also contains e regular cubics: its degree-three part is base-free.
    bounds = tuple(map(min, zip(ci(degrees), ci((3,)*e))))
    def extend(h):
        if len(h)-1 <= k and sum(h) > cap:
            return
        if not h[-1] or len(h) == len(bounds):
            yield h
            return
        i = len(h)-1
        # Corollary 2.12: strict Macaulay growth already from 2 to 3.
        top = min(bounds[i+1], macaulay(h[-1], i) - int(i >= 2))
        for v in range(top+1):
            yield from extend(h+(v,))
    yield from extend((1,e) if e else (1,))

omega = sorted((a for a in product(range(4), repeat=5)
                if sum(a) == 3 and 3 not in a[1:4]), reverse=True)
w = omega[19-3-1]
print("omega'_16, H'_16:", w, sum(w[i]*3**(3-i) for i in range(4)))

z = [h+(0,)*(9-len(h)) for e in range(5)
     for h in profiles((3,3,3,3), e, 3, 16)]
print("Z: max length if h(3)<=3:", max(sum(h) for h in z if h[3]<=3))
print("Z: max H(2) if length=22:", max(sum(h[:3]) for h in z if sum(h)==22))

for ds, cap, targets in [((2,2,3,3), 7, (14,)), ((3,3,3), 4, (5,6,7,8))]:
    hx = ci(ds)
    print("CI:", ds, "h_X:", hx, "length:", sum(hx), "H_X(2):", sum(hx[:3]))
    allh = []
    for e in range(len(ds)+1):
        hs = list(profiles(ds, e, 2, cap))
        best = max(hs, key=sum)
        allh.extend(hs)
        print("  e:", e, "length upper bound:", sum(best), "bounding profile:", best)
    print("  surviving numerical profiles by target length:",
          {n: sum(sum(h)==n for h in allh) for n in targets})

def rank_at(scheme, k):
    # Affine-chart representatives. Multiplicity two is a double point
    # tangent to the last coordinate, so evaluation includes its first jet.
    m = len(scheme[0][0])
    mons = [v for v in product(range(k+1), repeat=m) if sum(v)<=k]
    rows = []
    for p, mult in scheme:
        for j in range(mult):
            rows.append([comb(v[-1],j) * p[-1]**(v[-1]-j) *
                         prod(a**b for a,b in zip(p[:-1],v[:-1]))
                         if v[-1]>=j else 0 for v in mons])
    return Matrix(rows).rank()

# Independent liaison index check on nonreduced projective CIs over Q.
# Each prefix coordinate has simple roots 0,...,d_i-1. The final cubic
# has roots 0,1,1+x_1. There are no points at infinity. Locally the colon
# by a selected reduced point lowers its multiplicity by exactly one.
for ds, sizes in [((2,2,3,3), (22,)), ((3,3,3), (22,21,20,19))]:
    X = Counter()
    for p in product(*(range(d) for d in ds[:-1])):
        for t in (0,1,1+p[0]):
            X[p+(t,)] += 1
    for n in sizes:
        Z = Counter(sorted(X, key=lambda p: (X[p], p))[:n])
        Y = X-Z
        hz = rank_at(list(Z.items()), 3)
        hy = rank_at(list(Y.items()), 2)
        rhs = sum(ci(ds)[:3])-n+hz
        assert max(Y.values()) == 2 and hy == rhs
        print("jet check (CI, |Z|, len Y, double points in Y, H_Z(3), H_Y(2), RHS):",
              ds, n, Y.total(), sum(v==2 for v in Y.values()), hz, hy, rhs)

control = [((0,a,b,c),1) for a,b,c in product(range(3), repeat=3) if a*(a-1)*b==0]
rank = rank_at(control, 3)
print("21-point control over Q at lambda=2: points, H(3), kernel dimension:",
      len(control), rank, comb(7,3)-rank)
```
