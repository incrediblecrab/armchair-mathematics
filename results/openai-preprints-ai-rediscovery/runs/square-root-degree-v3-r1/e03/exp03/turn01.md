```python
from itertools import product
from math import comb, prod
from fractions import Fraction as F
from collections import Counter

def profiles(n):
    for a in range(n + 1):
        for b in range(n - a + 1):
            for c in range(n - a - b + 1):
                yield (a, b, c, n - a - b - c)

def majority_coeffs(n):
    # Return 2^(n+1) times each coefficient of majority on n+2 bits.
    m = (n + 1) // 2
    c = [0] * (n + 3)
    for j in range(m + 1):
        v, rem = divmod((-1)**j * comb(2*m, m) * comb(m, j), comb(2*m, 2*j))
        assert rem == 0
        c[2*j + 1] = v
    return c

def terms(N, k, c):
    # Class order: neither, A only, B only, both.
    s = sum(k)
    a = s + N[1] + N[3] - 2*(k[1] + k[3])
    b = s + N[2] + N[3] - 2*(k[2] + k[3])
    ab = s + N[1] + N[2] - 2*(k[1] + k[2])
    return c[s], c[a+1], c[b+1], c[ab+2]

def alias(t, e, h):
    return t[0] + e*t[1] + h*t[2] + e*h*t[3]

def energy(N, nums, den, q):
    if any(v and not p for v,p in zip(nums,q)):
        return None
    return sum((F(m*v*v, den*den)/p for m,v,p in zip(N,nums,q) if v), F(0))

def search(n):
    c, den = majority_coeffs(n), 2**(n+1)
    methods, degrees = Counter(), Counter()
    unresolved = []
    worst = (F(-1), None)
    for N in profiles(n):
        single = [terms(N, tuple(int(i==j) for j in range(4)), c) if N[i]
                  else (0,0,0,0) for i in range(4)]
        rows = [(k, terms(N,k,c)) for k in product(*(range(m+1) for m in N))
                if sum(k) >= n-2]
        for e,h in product((-1,1), repeat=2):
            nums = tuple(abs(alias(t,e,h)) for t in single)
            high = [k for k,t in rows if alias(t,e,h)]
            assert high
            d = max(map(sum,high))
            degrees[d] += 1
            assert sum(m*v for m,v in zip(N,nums))**2 <= d*den**2
            # Uniform permutation of a supported mask gives q_i=k_j/N_j.
            certs = []
            for k in high:
                q = [F(x,m) if m else F(0) for x,m in zip(k,N)]
                E = energy(N,nums,den,q)
                if E is not None:
                    certs.append((E,'one orbit'))
            if not certs or min(certs)[0] > 1:
                for cutoff in range(n-2,d+1):
                    pool = [k for k in high if sum(k)>=cutoff]
                    sizes = [prod(comb(m,x) for m,x in zip(N,k)) for k in pool]
                    q = [F(sum(w*k[j] for w,k in zip(sizes,pool)),sum(sizes)*m)
                         if m else F(0) for j,m in enumerate(N)]
                    E = energy(N,nums,den,q)
                    if E is not None:
                        certs.append((E,'orbit mixture'))
            key = (N,e,h)
            if certs and min(certs)[0] <= 1:
                E,method = min(certs)
                methods[method] += 1
                if E > worst[0]:
                    worst = (E,key)
            else:
                unresolved.append((key,nums, min(certs) if certs else None))
    print("n",n,"degree counts",dict(sorted(degrees.items())),
          "certificates",dict(methods),"worst certified energy",worst,
          "unresolved",len(unresolved),"examples",unresolved[:5])

for n in (11,13,15):
    search(n)
```
