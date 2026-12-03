```python
from math import comb, factorial

def vp(x, p):
    assert x != 0
    e = 0
    while x % p == 0:
        e += 1
        x //= p
    return e

def profiles(p, q, block):
    s = (p - 1) // 2
    g = s*q
    v = [0] + [vp(i, p) for i in range(1, p*q + 1)]
    f = [0]
    for k in range(1, g + 1):
        f.append(f[-1] + v[k])

    # State: merger genus used, length of trailing s-run modulo p.
    # Keep the largest possible denominator exponent and its multiplicity.
    dp = {(0, 0): (0, 1)}
    maxima = []
    for j in range(1, q + 1):
        nxt = {}
        for (h, r), (score, count) in dp.items():
            for k in range(g - h + 1):
                z = h + k
                run = r + 1 if block and k == s else 0
                val = score + f[k] + v[j + 2*z] - (run == p)
                key = (z, run % p)
                old, num = nxt.get(key, (-1, 0))
                if val > old:
                    nxt[key] = (val, count)
                elif val == old:
                    nxt[key] = (val, count + num)
        dp = nxt
        best = max(score + f[g-h] for (h, r), (score, _) in dp.items())
        num = sum(count for (h, r), (score, count) in dp.items()
                  if score + f[g-h] == best)
        maxima.append((best, num))
    return maxima

def evaluate(p, q, amax, bmax, y):
    # Evaluate at amax copies of 1 and bmax copies of y.
    # A[h] = 12^h (2h+n-1)! (sum x)^2 F_h mod M.
    # R is the exact sum of merger-weight products for the uniform k_j=s profile.
    s = (p - 1)//2
    g = s*q
    u = vp(factorial(q), p)
    precision = u + 4
    M = p**precision
    assert amax + bmax == q + 1 and (amax + bmax*y) % p
    B = [[1]]
    for i in range(1, p*q + 1):
        prev = B[-1]
        B.append([1] + [(prev[j-1] + prev[j]) % M for j in range(1, i)] + [1])
    A, R = {}, {}
    for a in range(amax + 1):
        for b in range(bmax + 1):
            n, X = a+b, a+b*y
            if not n:
                continue
            row = [0]*(g+1)
            raw = 0
            if n == 1:
                row[0] = raw = 1
            else:
                for i in range(a+1):
                    for j in range(b+1):
                        I, J = (i,j), (a-i,b-j)
                        d = i+j
                        if d == 0 or d == n or I > J:
                            continue
                        mult = comb(a,i)*comb(b,j)
                        if I == J:
                            assert mult % 2 == 0
                            mult //= 2
                        Y = i+j*y
                        raw += (mult * comb(n-2,d-1) * R[I] * R[J]
                                * X * (X*Y*(X-Y))**s)
                        c = mult*X % M
                        if not c:
                            continue
                        U, V = A[I], A[J]
                        for h in range(g+1):
                            bh = B[2*h+n-2]
                            row[h] += c*sum(bh[2*k+d-1]*U[k]*V[h-k]
                                            for k in range(h+1))
            row[0] %= M
            for h in range(1, g+1):
                row[h] = (row[h] + (2*h+n-2)*X**3*row[h-1]) % M
            A[a,b], R[a,b] = row, raw

    # L_j=pj. The integrating-factor exponential at a merger contributes
    # (-XY(X+Y)/8)^s/s!, and the normalization above contributes 12^g.
    unit = factorial(p*q) // (p**q * factorial(q))
    resonant = (R[amax,bmax] * unit * pow(-3,g,M)
                * pow(2**g * factorial(s)**q, -1, M)) % M
    total = A[amax,bmax][g]
    assert (total-resonant) % p == 0
    den_exp = q + u - vp(total,p) if total else f"<= {q+u-precision}"
    print(f"  weights 1^{amax},{y}^{bmax}: modulus={M}, "
          f"uniform={resonant}, full={total}, "
          f"v_p(uniform history sum)={vp(R[amax,bmax],p)}, "
          f"evaluated F denominator exponent={den_exp}", flush=True)

for p,q,a,b,y in [(5,4,2,3,2), (5,5,3,3,2), (5,6,3,4,2),
                  (5,9,4,6,2), (7,7,4,4,2),
                  (5,25,13,13,2), (7,49,48,2,2)]:
    u = vp(factorial(q),p)
    raw = profiles(p,q,False)
    # A consecutive block of p uniform mergers supplies a factor p after
    # summing histories with fixed entering and exiting clusters. For several
    # output components it comes from the interleaving multinomial; for one
    # component it is the Frobenius ranked-history cancellation.
    grouped = profiles(p,q,True)
    assert raw[-1] == (q+u,1) and all(z < q+u for z,_ in raw[:-1])
    print(f"p={p} q={q} g={(p-1)*q//2}: "
          f"(maximum,number of allocations) at m=q: "
          f"raw={raw[-1]}, after p-blocks={grouped[-1]}; "
          f"m still permitting excess after p-blocks="
          f"{[m for m,(z,_) in enumerate(grouped,1) if z>q]}", flush=True)
    evaluate(p,q,a,b,y)
```
