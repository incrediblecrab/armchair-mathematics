```python
from functools import cache
from math import factorial, prod

@cache
def moment(n):
    p = [1]
    for j in range(1, n + 1):
        q = [0] * (len(p) + 1)
        for k, x in enumerate(p):
            q[k] += j * x
            q[k + 1] += (n + 1 - j) * x
        p = q
    return p

def full_minor(m, h):
    J = list(range(0, 2*m, 2)) + list(range(2*h+1, 2*h+2*m, 2))
    r = len(J)
    # F[mask] uses the first |mask| rows and the selected columns in order.
    F = {0: [1]}
    for mask in range(1, 1 << r):
        i = mask.bit_count() - 1
        cols = [b for b in range(r) if mask & (1 << b)]
        S = i * (i+1) // 2 + sum(J[b] for b in cols)
        d = [0] * (S+1)
        for pos, b in enumerate(cols):
            sign = (-1)**(i-pos)
            p = moment(i+J[b])
            for k, x in enumerate(F[mask ^ (1 << b)]):
                v = sign*x
                for j, y in enumerate(p):
                    d[k+j] += v*y
        F[mask] = d
    d = F[(1 << r)-1]
    assert d[0] == prod(factorial(b) for b in J) * prod(
        b-a for i, b in enumerate(J) for a in J[:i])
    assert d == d[::-1]
    return d

total = negative = zero = 0
for h in (4, 5, 6):
    d = full_minor(4, h)
    S = len(d)-1
    dp, dm = sum(d), sum(d[::2])-sum(d[1::2])
    total += len(d)
    negative += sum(x < 0 for x in d)
    zero += d.count(0)
    print("m,h,S:", 4,h,S, "D(1),D(-1):",dp,dm)
    print("minimum, minimizing degrees:", min(d), [k for k,x in enumerate(d) if x == min(d)])
    print("central coefficient:", d[S//2], "strict increase to center:",
          all(d[k] < d[k+1] for k in range(S//2)))
    for L in (4,8):
        v = [sum(d[k::L]) for k in range(L)]
        print("L, minimizing residue, floor(10^6 * minimum / mean):",
              L, v.index(min(v)), 10**6*L*min(v)//dp)
    if min(d) < 0:
        k = next(k for k,x in enumerate(d) if x < 0)
        print("certificate (m,h,k,d_k):", 4,h,k,d[k])
print("individual coefficients examined, negative, zero:",total,negative,zero)
```
