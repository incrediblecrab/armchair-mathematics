```python
from math import gcd, isqrt
from sympy import Matrix

S = (2, 3, 5, 7, 11, 13, 17)

# Starting exponent ceiling: a deliberately loose specialization of the
# explicit Gyory--Yu S-unit height bound over Q, with s=8 and P_S=17.
# Reduce it by certifying that no short signed exponent vector can give
# a product congruent to either +1 or -1 modulo a sufficiently high p-power.
def local_logs(p, k):
    s = 2 if p == 2 else 1
    mod, M = p**k, p**(k-s)
    b = 1+p**s
    primes = [l for l in S if l != p]
    start = [(l if l % 4 == 1 else -l) % mod if p == 2
             else pow(l, p-1, mod) for l in primes]
    rem, logs = start[:], [0]*6
    inv, place, unit = pow(b, -1, mod), 1, p**s
    for _ in range(k-s):
        factors = [1]
        for j in range(1, p):
            factors.append(factors[-1]*inv % mod)
        for j, r in enumerate(rem):
            digit = ((r-1)//unit) % p
            logs[j] += digit*place
            rem[j] = r*factors[digit] % mod
        inv = pow(inv, p, mod)
        place *= p
        unit *= p
    assert rem == [1]*6 and all(pow(b,h,mod) == a for h,a in zip(logs,start))
    assert gcd(M, *logs) == 1
    return logs

def short_basis(logs, p, h):
    # Lift the full kernel a few digits at a time. LLL on truncated
    # coordinates is only a basis-selection heuristic; certify on exact rows.
    A = [[int(i == j) for j in range(6)] for i in range(6)]
    M, done = 1, 0
    stride = 1
    while p**(stride+1) <= 8192:
        stride += 1
    while done < h:
        e = min(stride, h-done)
        f = p**e
        dots = [sum(x*y for x,y in zip(row,logs)) for row in A]
        assert all(z % M == 0 for z in dots)
        val = [(z//M) % f for z in dots]
        i = next(i for i,v in enumerate(val) if v % p)
        inv = pow(val[i], -1, f)
        pivot = A[i]
        lifted = []
        for j,row in enumerate(A):
            if j == i:
                lifted.append([x*f for x in row])
            else:
                t = (val[j]*inv + f//2) % f - f//2
                lifted.append([x-t*y for x,y in zip(row,pivot)])
        shift = max(0, max(abs(x).bit_length() for row in lifted for x in row)-32)
        small = Matrix([[x >> shift for x in row] for row in lifted])
        _, T = small.lll_transform()
        U = T.tolist()
        A = [[sum(int(U[i][j])*lifted[j][l] for j in range(6))
              for l in range(6)] for i in range(6)]
        M *= f
        done += e
    assert all(sum(x*y for x,y in zip(row,logs)) % M == 0 for row in A)
    A = Matrix(A)
    assert abs(A.det(method="bareiss")) == M
    return A

def certify(p, k, B):
    s = 2 if p == 2 else 1
    A = short_basis(local_logs(p,k), p, k-s)
    G = A*A.T
    prev, margins = 1, []
    for i in range(1,7):
        curr = int(G[:i,:i].det(method="bareiss"))
        assert curr > 6*B*B*prev
        margins.append(isqrt(curr//(6*B*B*prev)))
        prev = curr
    return min(margins)

B = 10**200
for stage in range(1,4):
    print("stage", stage, "starting exponent bound", B, flush=True)
    ks = []
    for p in S:
        s = 2 if p == 2 else 1
        if stage < 3:
            target = 1 << (6*B.bit_length()+24)
            h, m = 0, 1
            while m < target:
                h += 1
                m *= p
            k = h+s
        else:
            k, m = 0, 1
            while m*p <= 2**72:
                k += 1
                m *= p
        margin = certify(p,k,B)
        ks.append(k)
        print("p", p, "excluded valuation >=", k,
              "floor certified norm margin", margin, flush=True)
    B = max(ks)-1
    print("new uniform exponent bound", B, flush=True)
print("Every prime-power block is now strictly below 2**72;"
      " the zero exponent-vector case is 1+1=2.")
```
