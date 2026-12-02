```python
from itertools import accumulate
from math import factorial
from time import monotonic

N = 600
start = monotonic()
choose = [[1]]
for _ in range(N):
    a = choose[-1]
    choose.append([1] + [u + v for u, v in zip(a, a[1:])] + [1])

def rows():
    c, S = [0, 1], [0, 1]
    R = [None, [1]]
    H2, Z2 = [0, 1], [0, 1]
    for n in range(2, N + 1):
        c = [0] + [(n-1)*c[k] + c[k-1] for k in range(1, n)] + [1]
        S = [0] + [k*S[k] + S[k-1] for k in range(1, n)] + [1]

        # Independent check at x=2 directly from Definitions 2.4, 2.8, 3.1.
        # On block counts the twisted reverse kernel is C_x D, where
        # C_x[n,j]=c(n,j)x^(n-j), D[j,k]=(-1)^(j-k)S(j,k).
        # Thus Z=D H and (C_2 D - 2I) H = -e_1 for the top column.
        a = sum((-1 if (n-k) % 2 else 1)*S[k]*H2[k] for k in range(1, n))
        b = sum((c[k]*Z2[k]) << (n-k) for k in range(1, n))
        H2.append(a+b)
        Z2.append(H2[n]+a)

        mid, d = (n-1)//2, n-2
        diff, h = [0]*n, [0]*(mid+1)
        for k in range(1, n):
            ck, gap = c[k], n-k
            for j, v in enumerate(R[k][:mid+1]):
                w = ck*v
                h[j] += w
                if gap > 1:
                    diff[j+1] += w
                    diff[j+gap] -= w
        half = list(accumulate(diff[:mid+1]))
        R.append(half + (half[-2::-1] if n % 2 else half[::-1]))
        if n < 487 and n not in (8, 9):
            continue
        g = []
        for i in range(d//2 + 1):
            g.append(h[i]+half[i]-sum(g[k]*choose[d-2*k][i-k] for k in range(i)))
        assert min(g) > 0 and g[0] == factorial(n-1)
        assert sum((v << i)*3**(d-2*i) for i, v in enumerate(g)) == H2[n]
        yield n, g

def certify(g, p):
    # Positive scaling t -> t/2^h balances the first and last coefficients
    # without changing either endpoint of the negative-root count.
    m = len(g)-1
    h = max(0, (g[-1].bit_length()-g[0].bit_length()+m-1)//m)
    v = [a << (h*(m-i)) for i, a in enumerate(g)][::-1]
    scale = 1 << p

    def normalize(lo, hi):
        j = hi[0].bit_length()
        num, bias = scale << j, (1 << j)-1
        L, U = num//hi[0], (num+lo[0]-1)//lo[0]
        return ([scale] + [(a*L) >> j for a in lo[1:]],
                [scale] + [(b*U+bias) >> j for b in hi[1:]])

    al, au = normalize(v, v)
    v = [(m-i)*z for i, z in enumerate(v[:-1])]
    bl, bu = normalize(v, v)
    while len(bl) > 1:
        sl, su = al[1]-bu[1], au[1]-bl[1]
        if sl < 0:
            return False
        lo, hi = [], []
        for i in range(2, len(al)):
            l = ((sl*bl[i-1]) >> p) - au[i]
            u = ((su*bu[i-1]+scale-1) >> p) - al[i]
            if i < len(bl):
                l += bl[i]
                u += bu[i]
            if l <= 0:
                return False
            lo.append(l)
            hi.append(u)
        al, au = bl, bu
        bl, bu = normalize(lo, hi)
    return True

last = None
for n, g in rows():
    if n == 8:
        assert g == [5040, 147518, 416724, 85680]
    if n == 9:
        print("K9: G ascending =", g)
        print("G(-1), 8^3 G(-1/8), G(0):",
              sum((-1)**i*v for i, v in enumerate(g)),
              sum((-1)**i*8**(3-i)*v for i, v in enumerate(g)), g[0], flush=True)
    for p in (2*n+128, 4*n+128, 8*n+256, 16*n+512):
        if certify(g, p):
            break
    else:
        print("Unresolved enclosure, not a counterexample: n =", n, flush=True)
        break
    last = n
    m = len(g)-1
    if n <= 9 or n == 487 or n % 16 == 0:
        print("n, deg Q, V(-inf), V(0), elapsed:", n, m, m, 0,
              round(monotonic()-start, 1), flush=True)
    if monotonic()-start > 225:
        break
if last is not None and last >= 487:
    print("Every n from 487 through", last,
          "has deg G = deg Q = V(-inf) = (n-2)//2 and V(0)=0;",
          "the independent kernel check at x=2 agreed throughout.")
```
