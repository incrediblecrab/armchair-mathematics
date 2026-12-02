```python
from math import comb

def invert_control(tight):
    # Orbits under permutations of the first nine elements; b records the tenth.
    flats = [(s, b) for s in range(10) for b in (0, 1)
             if ((s < 8 or s == 9) if tight else (s+b < 9 or (s,b) == (9,1)))]
    def rank(t):
        s, b = t
        return (min(s, 8) if tight else s - int(t == (9, 1))) + b

    flats.sort(key=lambda t: (rank(t), t))
    r = list(map(rank, flats))
    n = len(flats)
    assert r[0] == 0 and r[-1] == 9
    # Z_ij counts upper flats in orbit j above one fixed flat in orbit i.
    Z = [[comb(9-s, t-s) if s <= t and b <= c else 0
          for t,c in flats] for s,b in flats]
    M = [[int(i == j) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            M[i][j] = -sum(M[i][h]*Z[h][j] for h in range(i,j))

    H = [None]*n
    H[-1] = [1]
    for i in reversed(range(n-1)):
        H[i] = [0]*(9-r[i])
        for j in range(i+1, n):
            if not Z[i][j]:
                continue
            d = r[j]-r[i]
            assert d > 0
            # chi^rev = mu^rev * zeta, then sign-twist and divide by x-1.
            p = [0]*(d+1)
            for h in range(i, j+1):
                p[r[h]-r[i]] += M[i][h]*Z[h][j]
            assert sum(p) == 0
            partial = 0
            for u in range(d):
                partial += p[u]
                B_u = -((-1)**d)*partial
                for v, c in enumerate(H[j]):
                    H[i][u+v] += B_u*c
    return H[0]

loose = invert_control(False)
tight = invert_control(True)
delta = [b-a for a,b in zip(loose,tight)]
D = [-1,-494,-11616,-34304,-7936]
expanded = [sum(D[j]*comb(8-2*j,i-j) for j in range(5) if j <= i <= 8-j)
            for i in range(9)]
assert delta == expanded
print("Kernel inversion, coefficients ascending:")
print("U_9,10:", loose)
print("U_8,9 plus coloop:", tight)
print("Tight minus loose:", delta)

A = {2:[5266,1285925,19959054,42990356,7651048],
     3:[120769,26426351,389484540,808384511,139588495],
     8:[211728574,47344782281,699029660670,1447288493456,248923891480]}
points = [(-10,1),(-1,1),(-1,4),(-1,20),(0,1)]
print("Common separators:", points)
for m,a in A.items():
    margins = []
    for i,(p,q) in enumerate(points):
        margins.append(min((-1)**i * sum((a[j]+k*D[j])*p**j*q**(4-j)
                                          for j in range(5))
                           for k in (0,m**8)))
    print("m =", m, "minimum signed, denominator-cleared endpoint values:", margins)
    assert min(margins) > 0
```
