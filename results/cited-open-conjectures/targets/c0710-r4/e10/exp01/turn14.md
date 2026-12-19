```python
from fractions import Fraction
from itertools import combinations
from functools import reduce
from operator import xor
from math import prod
from sympy import factorint

samples = [
    (0,1,2,31,53,55), (0,1,11,12,23,24), (0,2,24,26,53,55),
    (0,3,22,25,51,54), (0,1,3,13,53,54), (0,1,23,41,52,54),
    (0,1,2,12,53,55), (0,1,11,30,41,52)
]

# Independent descent audit: impose membership in each local Kummer
# image directly, without Hilbert-symbol orthogonality or a parity formula.
def insert(B, x):
    while x:
        k = x.bit_length()-1
        if k not in B:
            B[k] = x
            return True
        x ^= B[k]
    return False

def rem(B, x):
    for k in sorted(B, reverse=True):
        if (x >> k) & 1:
            x ^= B[k]
    return x

def sc(x,p):
    assert x
    if not p:
        return int(x < 0)
    v = 0
    while x % p == 0:
        x //= p
        v ^= 1
    if p == 2:
        return 4*v + {1:0,3:3,5:2,7:1}[x % 8]
    return 2*v + int(pow(x % p,(p-1)//2,p) != 1)

def root_values(e,j):
    a = [e[j]-b if i != j else 1 for i,b in enumerate(e)]
    a[j] = prod(a)
    return a

def pack(c):
    return sum(int(z) << (3*i) for i,z in enumerate(c))

for S in samples:
    L = prod(S[1:])
    e = tuple(-L//i for i in S[1:])
    G = [-1] + sorted({2}.union(*(factorint(abs(b-a)) for a,b in combinations(e,2))))
    w = len(G)
    H = {}
    progress = []
    affine_witnesses = []
    for p in [0] + G[1:]:
        A = {}
        dim = 2 if not p else 6 if p == 2 else 4
        for j in range(5):
            c = [sc(x,p) for x in root_values(e,j)]
            assert reduce(xor,c) == 0
            insert(A,pack(c))
        if p:
            for k in range(-2,33):
                if len(A) == dim:
                    break
                for j,b in enumerate(e):
                    if len(A) == dim:
                        break
                    for u in range(1,16 if p==2 else 2*p):
                        if len(A) == dim:
                            break
                        if u % p == 0:
                            continue
                        x = Fraction(b) + Fraction(p)**k*u
                        vals = [x-a for a in e]
                        if 0 in vals:
                            continue
                        c = [sc(v.numerator*v.denominator,p) for v in vals]
                        if reduce(xor,c) == 0 and insert(A,pack(c)):
                            affine_witnesses.append((p,j,k,u))
        assert len(A) == dim
        # A global generator at coordinate i also occurs at coordinate
        # 4, since the norm in the five squareclasses must be square.
        images = [rem(A, (s << (3*i)) | (s << 12))
                  for i in range(4) for s in (sc(z,p) for z in G)]
        for bit in range(15):
            row = sum(((v >> bit)&1) << j for j,v in enumerate(images))
            insert(H,row)
        progress.append((p,len(H)))

    def globalclass(a):
        vs = []
        for x in a:
            v = int(x<0)
            x = abs(x)
            for k,p in enumerate(G[1:],1):
                while x%p == 0:
                    x //= p
                    v ^= 1 << k
            assert x == 1
            vs.append(v)
        assert reduce(xor,vs) == 0
        return sum(z << (i*w) for i,z in enumerate(vs[:4]))

    tors = {}
    for j in range(5):
        v = globalclass(root_values(e,j))
        assert all((row & v).bit_count()%2 == 0 for row in H.values())
        insert(tors,v)
    assert len(tors) == 4 and 4*w-len(H) == 5
    # In the odd chart the infinities become (0,+/- L^2).
    P = globalclass([-b for b in e])
    assert all((row & P).bit_count()%2 == 0 for row in H.values())
    independent = insert(tors,P)
    print(S, "columns/constraint-rank", (4*w,len(H)),
          "ranks by place",progress,
          "P adds fifth rational class",independent)
    if S == samples[0]:
        print("First curve's affine local witnesses (p,root index,k,u):",affine_witnesses)
```
