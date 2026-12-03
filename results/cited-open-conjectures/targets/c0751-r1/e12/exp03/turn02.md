```python
from sympy import primerange

# Exact Laurent arithmetic over F_2; a set stores the exponents with coefficient 1.
def prod(A, B):
    out = set()
    for a in A:
        out ^= {a+b for b in B}
    return out

def E(k):
    return {-k, k}

def xor_mask(columns, mask):
    out = columns[0] ^ columns[0]
    for i, col in enumerate(columns):
        if mask >> i & 1:
            out ^= col
    return out

# Group algebra F_2[X]/(X^p-1), stored as a bit vector.
def bits(A, p):
    out = 0
    for a in A:
        out ^= 1 << (a % p)
    return out

def support(v):
    while v:
        t = v & -v
        yield t.bit_length()-1
        v ^= t

def dil(v, k, p):
    return bits((k*a for a in support(v)), p)

def mul(v, w, p):
    if v.bit_count() > w.bit_count():
        v, w = w, v
    mask = (1 << p)-1
    out = 0
    for a in support(v):
        out ^= ((w << a) & mask) | (w >> (p-a))
    return out

# Pair the centers c and -c, then sum all matching equations in characteristic 2.
# The resulting three Fourier columns have the form L*A_i+C_i,
# L the nonresidue indicator. Compute the sparse remainders for both chi(3).
A = [prod(E(2), E(1)), prod(E(3), E(2)), prod(E(4), E(3)^E(1))]
def remainders(sign):
    return [prod(E(2), {0,1}), prod(E(3), {0,2}), prod(E(4), {1,sign*3})]

for sign in (1,-1):
    C = remainders(sign)
    widths = []
    for mask in range(1,8):
        a, h = xor_mask(A,mask), xor_mask(C,mask)
        assert len(a) % 2 == 0 and h
        norm = prod(h, {-i for i in h})
        w = max(h)-min(h)
        assert min(norm) == -w and max(norm) == w
        widths.append(w)
    print("chi(3), sparse remainder supports, norm extreme exponents (+/-) for masks 1..7:",
          sign, list(map(sorted,C)), widths)

primes = [p for p in primerange(79,4944) if p%16 == 15]
sign_counts = {1:0, -1:0}
direct_centers = 0
for p in primes:
    Q = {i*i%p for i in range((p+1)//2)}
    L = bits(set(range(p))-Q,p)
    J = (1<<p)-1
    sign = 1 if 3 in Q else -1
    sign_counts[sign] += 1
    assert mul(L, dil(L,-1,p), p) == J

    def normalized(c):
        return {t for t in range(1,p)
                if c*(1+t)%p in Q and c*(1-t)%p in Q}
    R, N = normalized(1), normalized(-1)
    assert len(R) == len(N) == (p+1)//4
    W = bits(R^N,p)
    assert W == mul(bits(E(1),p),L,p) ^ bits({0,1},p)

    V = [mul(bits(E(2),p), W, p),
         mul(bits(E(3),p), dil(W,2,p), p),
         mul(bits(E(4),p), W ^ dil(W,3,p), p)]
    C = remainders(sign)
    assert V == [mul(L,bits(a,p),p) ^ bits(h,p) for a,h in zip(A,C)]
    assert all(xor_mask(V,m) for m in range(1,8))

    # Independent check directly from the actual chords. The slope column for
    # sine mode k, multiplied by 2, is (X^kc+X^-kc) sum_j X^((k-1-2j)r).
    if p in (79,127):
        for c in range(1,(p+1)//2):
            active = [r for r in range(1,(p+1)//2)
                      if (((c+r)%p in Q and (c-r)%p in Q) ^
                          ((-c+r)%p in Q and (-c-r)%p in Q))]
            for k, v in zip((2,3,4), V):
                raw = bits((s*k*c+(k-1-2*j)*r
                            for r in active for j in range(k) for s in (-1,1)),p)
                assert raw == dil(v,c,p)
            direct_centers += 1
print("exact rank-three paired-center tests:", len(primes),
      "chi(3) distribution:", sign_counts, "direct center-pair checks:",direct_centers)
```
