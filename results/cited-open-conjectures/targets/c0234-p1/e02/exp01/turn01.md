```python
import numpy as np
from random import Random

def field(q):
    x = np.arange(q, dtype=np.uint8)
    if q == 4:  # 2 = a, 3 = a+1, a^2 = a+1
        add = x[:, None] ^ x
        mul = np.array([[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]], dtype=np.uint8)
    else:
        assert q == 5
        add, mul = (x[:, None] + x) % q, (x[:, None] * x) % q
    neg = np.argmin(add, axis=1)
    return add, mul, neg, add[mul[:, :, None], x]

# Independent replay: solve (1) in increasing coordinate order.
def move(edge, left, d, F):
    add, mul, neg, _ = F
    l, r = edge
    k = len(l) - 1
    if left:
        x = add[l[0], d]
        l = [x, add[mul[r[0], x], neg[r[2]]]] + [0] * (k-1)
    else:
        r = [add[r[0], d], 0] + [0] * (k-1)
    for i in range(2, k+1):
        rhs = mul[r[0], l[i-2]] if i % 4 >= 2 else mul[l[0], r[i-2]]
        if left:
            l[i] = add[rhs, neg[r[i]]]
        else:
            r[i] = add[rhs, neg[l[i]]]
        assert add[l[i], r[i]] == rhs
    assert l[1] == l[2] and r[1] == 0
    return l, r

def encode(edge):
    l, r = edge
    return [1]+r[2::4], [0,r[0]]+r[3::4], l[0::4], [1]+l[1::4]

def shear(M, left, d, f):
    A, C, B, D = M  # R=(A,C), L=(B,D), coefficients in ascending degree
    if left:
        return A, C, [f[d,a,b] for a,b in zip(A,B)], [f[d,c,e] for c,e in zip(C,D)]
    return ([A[0]]+[f[d,b,a] for b,a in zip(B,A[1:])],
            [C[0]]+[f[d,e,c] for e,c in zip(D,C[1:])], B, D)

def check_encoding(q, F):
    rng = Random(107)
    checks = 0
    for k in range(2, 23, 2):
        s = k//4
        cuts = (s+1,s+2,s+1,s+1) if k%4 == 0 else (s+2,s+2,s+1,s+2)
        for _ in range(8):
            r = [rng.randrange(q) for _ in range(k+1)]
            r[1] = 0
            e = move(([0]*(k+1), r), True, rng.randrange(q), F)
            M = encode(e)
            assert tuple(map(len,M)) == cuts
            for left in (True, False):
                for d in range(1,q):
                    assert shear(M,left,d,F[3]) == encode(move(e,left,d,F))
                    checks += 1
    print("encoding agrees with (1): q, exact one-step comparisons =", q, checks, flush=True)

# A bijective ordering of all (q-1)^n words, not a symmetry restriction.
# Rank first chooses two independent scales; remaining digits choose
# the tail of a word normalized to start 1,1. Reverse the order for R-start.
def word(rank, n, q, left, mul):
    b = q-1
    scales = [1+rank%b, 1+(rank//b)%b]
    tail = rank//(b*b)
    w = [mul[scales[i%2], 1 if i<2 else 1+(tail//b**(n-1-i))%b] for i in range(n)]
    return w if left else w[::-1]

def keys(lo, hi, n, q, left, F):
    k = 2*n-4
    assert q**(k+2) <= 2**64
    rank = np.arange(lo, hi, dtype=np.int64)
    M = encode(([0]*(k+1), [0]*(k+1)))
    for i,d in enumerate(word(rank,n,q,left,F[1])):
        M = shear(M, left != bool(i%2), d, F[3])
    A,C,B,D = M
    # Base-q digits of every retained coefficient except fixed constants.
    out = np.zeros(hi-lo, dtype=np.uint64)
    for v in A[1:]+C[1:]+B+D[1:]:
        out = out*q + v
    return out

def replay(n, q, a, b, F):
    k = 2*n-4
    zero = ([0]*(k+1), [0]*(k+1))
    w = list(map(int,word(a,n,q,True,F[1])))
    z = list(map(int,word(b,n,q,False,F[1])))
    def walk(w, first):
        e = zero
        for i,d in enumerate(w):
            e = move(e,first != bool(i%2),d,F)
        return e
    assert walk(w,True) == walk(z,False)
    circuit = w + [int(F[2][d]) for d in reversed(z)]
    e, vertices = zero, set()
    for i,d in enumerate(circuit):
        assert d != 0
        left = i%2 == 0
        vertices.add((left,tuple(e[1] if left else e[0])))
        e = move(e,left,d,F)
    assert e == zero and len(vertices) == 2*n
    print(f"HIT q={q} n={n} k={k} ranks=({a},{b}) "
          f"distinct_vertices={len(vertices)} final=zero increments="
          + ''.join(map(str,circuit)), flush=True)

def search(n,q,F,limit):
    total = (q-1)**n
    limit = min(limit,total)
    L = np.empty(limit,dtype=np.uint64)
    R = np.empty_like(L)
    lo, hi = 0, min(256,limit)
    while True:
        for j in range(lo,hi,8192):
            end = min(j+8192,hi)
            L[j:end] = keys(j,end,n,q,True,F)
            R[j:end] = keys(j,end,n,q,False,F)
        order = np.argsort(L[:hi])
        sorted_L = L[order]
        for j in range(0,hi,8192):
            r = R[j:min(j+8192,hi)]
            pos = np.minimum(np.searchsorted(sorted_L,r),hi-1)
            hit = np.flatnonzero(sorted_L[pos] == r)
            if hit.size:
                h = int(hit[0])
                replay(n,q,int(order[pos[h]]),j+h,F)
                return
        if hi == limit:
            if hi == total:
                print("EMPTY k,q,distinct_L,distinct_R =",2*n-4,q,
                      np.unique(L).size,np.unique(R).size,flush=True)
            else:
                print("PARTIAL, not an emptiness certificate: n,q,words/side,total =",
                      n,q,hi,total,flush=True)
            return
        lo,hi = hi,min(4*hi,limit)

fields = {q:field(q) for q in (4,5)}
for q,F in fields.items():
    check_encoding(q,F)
for n in (10,11,12,13):
    for q,F in fields.items():
        search(n,q,F,(q-1)**n if n==10 else 262144)
```
