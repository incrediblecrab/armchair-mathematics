```python
from fractions import Fraction as Q
from itertools import product
from math import gcd

def inside(f, num, den):
    # Schur recursion for all roots strictly inside |x| < num/den.
    d = len(f) - 1
    v = [c * num**(d-i) * den**i for i, c in enumerate(f)]
    while len(v) > 1:
        a, b = v[0], v[-1]
        if abs(b) >= abs(a):
            return False
        w = [a*v[i] - b*v[-1-i] for i in range(len(v)-1)]
        g = gcd(*w)
        v = [c//g for c in w]
    return True

def candidates():
    # |trace| <= 100/71 + 71/100; Vieta bounds are 6, 13, 9.
    for a,b,c in product(range(-6,7), range(-13,14), range(-9,10)):
        T = lambda y: ((y+a)*y+b)*y+c
        disc = a*a*b*b - 4*b**3 - 4*a**3*c - 27*c*c + 18*a*b*c
        if disc >= 0 or not T(-2) < 0 < T(2) or any(T(i)==0 for i in (-1,0,1)):
            continue
        f = (1,a,b+3,c+2*a,b+3,a,1)
        if inside(f,100,71):
            yield (a,b,c), f

def root_certificate(f):
    k = max(i for i in range(128,182) if not inside(f,i,128))
    assert k > 128
    # rho >= k/128 and 256 log2(rho) >= L.
    L = ((k**256)//(128**256)).bit_length()-1
    u = Q(128,k)
    K = 1
    while u**(K+1)/(1-u) >= Q(1,2):
        K += 1
    B = 1-u**(K+1)/(1-u)
    for d in range(1,K+1):
        B *= 1-u**d
    # Every off-circle root loses at most C bits in the Mobius product.
    C = 0
    while B*(1<<C) < 1:
        C += 1
    return k,L,K,C

def coarse_cutoff(L,C):
    # 2^omega(t) <= 5 D^(1/3), since product of 8/(p-1) over p<9 is <125.
    # On [2^j,2^(j+1)), twice the log2 A_t loss is <= H*(2*j+4).
    # Three steps increase H by 2x, the loss by <8x, the growth by 8x.
    for j in (20,21,22):
        H = 5 * (1 << ((j+3)//3))
        loss = H*(2*j+4) + 8*j+10 + 4*C + 6
        assert 2*L*(1<<j) > 256*loss
    U = (1<<20)-1
    small_primes = (2,3,5,7,11,13,17,19,23,29)
    while True:
        v,k = 1,0
        for p in small_primes:
            if v*(p-1) > U:
                break
            v *= p-1
            k += 1
        else:
            raise AssertionError("extend prime list")
        # t/D <= k+1; 2 log2 A_t <= 2^k log2(2t).
        T = (k+1)*U
        loss = 4*T.bit_length() + (1<<k)*(2*T).bit_length() + 4*C + 6
        tighter = min(U,256*loss//(2*L))
        if tighter == U:
            return U
        U = tighter

rows = []
for trace,f in candidates():
    k,L,K,C = root_certificate(f)
    rows.append((trace,k,L,K,C,coarse_cutoff(L,C)))
print("Number of sextics:",len(rows))
print("Trace representatives up to T(y) -> -T(-y); columns: (a,b,c), k, L, K, C, upper D")
for row in rows:
    a,b,c = row[0]
    if (a,b,c) >= (-a,b,-c):
        print(*row)
print("Maximum common-totient cutoff:",max(row[-1] for row in rows))
```
