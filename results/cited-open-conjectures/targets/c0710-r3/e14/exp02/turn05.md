```python
from math import gcd
from sympy import Matrix

S = (2, 3, 5, 7, 11, 13, 17)
s, P, H = 8, 17, 10

# Gyory--Yu, Acta Arith. 123 (2006), Theorem 1, over Q.
# For unit coefficients take H=10. Here d=1, R_S=prod(log p)<3^7,
# log^* P >= 1, and 1 + log^* R_S/log^* P <= 1 + 3^7.
# For a reduced triple a+b=z the logarithmic height of a/z is log z;
# each individual exponent is <= log z/log 2 < 2 log z.
R = 3**7
B = 2 * (16*s)**(2*(s+3)) * P * R * (1+R) * H
assert B < 10**200
print("integer starting exponent ceiling:", B, flush=True)

# Independent local certificate: if the rows of A span the congruence
# kernel, any exponent row e in it has e*A^-1 integral. Bound every
# coordinate of that row strictly below one using exact column sums.
def certificate(p, k, B):
    shift = 2 if p == 2 else 1
    h, modulus, base = k-shift, p**k, 1+p**shift
    starts = [(l if l % 4 == 1 else -l) % modulus if p == 2
              else pow(l, p-1, modulus) for l in S if l != p]
    logs = []
    for value in starts:
        residual, power, inverse, log = value, 1, pow(base, -1, modulus), 0
        for _ in range(h):
            digit = (residual-1)//(power*p**shift) % p
            log += digit*power
            residual = residual*pow(inverse, digit, modulus) % modulus
            inverse = pow(inverse, p, modulus)
            power *= p
        assert residual == 1 and pow(base, log, modulus) == value
        logs.append(log)
    assert gcd(p**h, *logs) == 1

    A, M = Matrix.eye(6), 1
    stride = 1
    while p**(stride+1) <= 8192:
        stride += 1
    for done in range(0, h, stride):
        f = p**min(stride, h-done)
        dots = [int(x) for x in A*Matrix(logs)]
        assert all(x % M == 0 for x in dots)
        vals = [x//M % f for x in dots]
        i = next(i for i,v in enumerate(vals) if v % p)
        inv = pow(vals[i], -1, f)
        L = Matrix.eye(6)
        for j in range(6):
            if j != i:
                L[j,i] = -((vals[j]*inv+f//2) % f-f//2)
        L[i,i] = f
        A = L*A
        bits = max(0, max(abs(int(x)).bit_length() for x in A)-32)
        small = A.applyfunc(lambda x: int(x) >> bits)
        _, T = small.lll_transform()
        A = T*A
        M *= f
    assert M == p**h and abs(A.det(method="bareiss")) == M
    assert all(int(x) % M == 0 for x in A*Matrix(logs))
    V = A.inv()
    norm = max(sum(abs(V[i,j]) for i in range(6)) for j in range(6))
    assert B*norm < 1
    return int(1/(B*norm))

for stage in (1, 2, 3):
    ks, margins = [], []
    for p in S:
        if stage < 3:
            h, m = 0, 1
            while m < (1 << (6*B.bit_length()+30)):
                h, m = h+1, m*p
            k = h+(2 if p == 2 else 1)
        else:
            k, m = 0, 1
            while m*p <= 2**72:
                k, m = k+1, m*p
        margins.append(certificate(p, k, B))
        ks.append(k)
    B = max(ks)-1
    print("stage", stage, "excluded valuations >=", ks,
          "dual certificate floor margins", margins, "next B", B, flush=True)

assert all(p**(k-1) < 2**72 for p,k in zip(S,ks))
print("Global height ceiling connected to the enumerated prime-power cap.")
```
