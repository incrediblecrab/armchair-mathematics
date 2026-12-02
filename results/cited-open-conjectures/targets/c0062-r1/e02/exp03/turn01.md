```python
from itertools import accumulate, combinations, permutations, product
from math import comb

J = 16
rho = (4, 3, 2, 1, 0)
roots = list(combinations(range(5), 2))
zero = (0, 0, 0, 0)

def pref(x):
    return tuple(accumulate(x))[:4]

def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))

def le(x, y):
    return all(a <= b for a, b in zip(x, y))

def parity(p):
    return sum(p[i] > p[j] for i, j in roots) % 2

weyl = [(p, (-1)**parity(p)) for p in permutations(range(5))]

def test(m):
    lam = (3*m+1, 2*m+1, m, 1, 0)
    mu = (2*m, m+1, m+1, m+1, m)
    B = pref(sub(lam, mu))
    H = sum(B)
    grid = list(product(*(range(b+1) for b in B)))

    # Kostant partition polynomials: t marks the number of positive roots.
    part = {g: [0]*(sum(g)+1) for g in grid}
    part[zero][0] = 1
    for i, j in roots:
        root = tuple(int(i <= s < j) for s in range(4))
        for g in grid:
            if le(root, g):
                for d, a in enumerate(part[sub(g, root)], 1):
                    part[g][d] += a

    # z is the vector of prefix gaps from lambda to an intermediate shape.
    shifts = {}
    for z in grid:
        if sum(z) > J:
            continue
        zz = (0,) + z + (0,)
        nu = tuple(lam[i] + zz[i] - zz[i+1] for i in range(5))
        if min(nu) < 0 or any(nu[i] < nu[i+1] for i in range(4)):
            continue
        v = tuple(a+b for a, b in zip(nu, rho))
        shifts[z] = []
        for p, sign in weyl:
            loss = pref(sub(v, tuple(v[i] for i in p)))
            if le(loss, sub(B, z)):
                shifts[z].append((loss, sign))

    def kost(z, y):
        gap = sub(y, z)
        ans = [0]*(sum(gap)+1)
        for loss, sign in shifts[z]:
            if le(loss, gap):
                for i, a in enumerate(part[sub(gap, loss)]):
                    ans[i] += sign*a
        assert ans[-1] == 1 and min(ans) >= 0
        return ans

    # Solve K(t)b = K(t^-1), reversing each entry through its own height.
    U = {}
    revK = {}
    for z in sorted(shifts, key=sum, reverse=True):
        L = J - sum(z)
        revK[z] = kost(z, B)[::-1][:L+1]
        row = revK[z].copy()
        for y, lower in U.items():
            if not le(z, y):
                continue
            shift = sum(y) - sum(z)
            for i, a in enumerate(kost(z, y)):
                if a and shift+i <= L:
                    for j, b in enumerate(lower[:L-shift-i+1]):
                        row[shift+i+j] -= a*b
        U[z] = row

    # Check the inverse-Kostka row independently using the finite-variable
    # Hall-Littlewood alternant; all five parts, including zero, are distinct.
    check = [0]*(J+1)
    for mask in range(1 << len(roots)):
        v = [a+b for a, b in zip(lam, rho)]
        r = mask.bit_count()
        for h, (i, j) in enumerate(roots):
            if mask & (1 << h):
                v[i] -= 1
                v[j] += 1
        if len(set(v)) < 5:
            continue
        p = sorted(range(5), key=v.__getitem__, reverse=True)
        nu = tuple(v[i]-rho[s] for s, i in enumerate(p))
        z = pref(sub(lam, nu))
        shift = sum(z) + r
        if z in revK and shift <= J:
            sign = (-1)**(r + parity(p))
            for j, a in enumerate(revK[z][:J-shift+1]):
                check[shift+j] += sign*a
    assert check == U[zero]

    # The four nonzero parts of lambda are distinct, so the remaining
    # normalization factor is (1-t)^(-(size(lambda)-4)).
    e = sum(lam)-4
    R = [sum(check[i]*comb(e+j-i-1, j-i) for i in range(j+1))
         for j in range(J+1)]
    assert R[:2] == [1, 6*m+2]
    print(f"m={m} lambda={lam} mu={mu} H={H} retained_shapes={len(U)}")
    print("t^H b(t^-1,t), offsets 0..16:", check)
    print("normalized coefficients, offsets 1..16:", R[1:])
    print("negative offsets:", [j for j in range(1, J+1) if R[j] < 0])

for m in (3, 4, 5):
    test(m)
```
