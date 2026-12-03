```python
from collections import Counter
from functools import cache
from hashlib import sha256
from math import comb, factorial, prod

P, n, N = 998244353, 32, 496
A = (2, 2, 2, 12, 920, 228992, 15529728)
B = (2, 880, 3907200, 224852352)
params = ((3, 1021, (421,593,39,817,159)),
          (7, 65521, (3911,681,503,17011,27827)))

def decode(word):
    stack = []
    for bit in bin(word)[2:]:
        if bit == "1":
            stack.append([])
        else:
            assert stack
            root = tuple(stack.pop())
            if stack:
                stack[-1].append(root)
    assert not stack
    return root

# Count edge subsets by component sizes, without the conditional-color
# polynomials, field dot products, or pruning recursion used in the sieve.
@cache
def marked(root):
    states = {(1, ()): 1}
    for child in root:
        new = Counter()
        for (i, a), x in states.items():
            for (j, b), y in marked(child).items():
                tail = a+b
                new[i+j, tuple(sorted(tail))] += x*y
                new[i, tuple(sorted(tail+(j,)))] += x*y
        states = new
    return states

def histogram(root):
    counts = Counter()
    for (i, tail), v in marked(root).items():
        counts[tuple(sorted(tail+(i,)))] += v
    assert sum(counts.values()) == 1 << (n-1)
    assert all(sum(lam) == n for lam in counts)
    return counts

# Path cut sets correspond to ordered compositions, an independent check
# of the entire histogram, including the unique central-edge cut.
path = ()
for _ in range(n-1):
    path = (path,)
path_counts = histogram(path)
assert all(v == factorial(len(lam))//prod(map(factorial, Counter(lam).values()))
           for lam, v in path_counts.items())
assert path_counts[16,16] == 1 and len(path_counts) == 8349

den = tuple(prod(1-pow(q,j,P) for j in range(1,n+1)) % P for q in (3,9))
print("Independent denominator residues:", den, flush=True)

def signature(counts):
    result = []
    for q,p,weights in params:
        inv = [0]+[pow(1-pow(q,j,p),-1,p) for j in range(1,6)]
        c = [1]+[0]*5
        for lam,v in counts.items():
            r = n-lam[-1]
            if 1 <= r <= 5:
                # The unique large component has 31-r edges. Among the
                # remaining vertices exactly r-(len(lam)-1) edges are kept.
                c[r] += (-1)**(r+1-len(lam))*v*prod(inv[j] for j in lam[:-1])
        d = [0]
        for j in range(1,6):
            d.append((j*c[j]-sum(d[k]*c[j-k] for k in range(1,j))) % p)
        result.append(sum(x*y for x,y in zip(d[1:],weights)) % p)
    return tuple(result)

# Recover the entire INTEGER numerator by signed Kronecker substitution.
# For i<=496, |[q^i]D32*S| <= 2^32*binom(496+31,31) < base/2.
bits = 34+comb(N+31,31).bit_length()
base = 1 << bits
factors = [0]+[1-(1 << (bits*j)) for j in range(1,n+1)]
Db = prod(factors[1:])
def numerator(counts):
    value = 0
    for lam,v in counts.items():
        term,rem = divmod(Db, prod(factors[j] for j in lam))
        assert not rem
        value += (-1)**(n-len(lam))*v*term
    out = []
    for i in range(N+1):
        digit = value % base
        if digit > base//2:
            digit -= base
        value = (value-digit)//base
        out.append(digit)
    assert value == 0 and sum(out) == factorial(n)
    return out

def evaluate(poly,q):
    v = 0
    for x in reversed(poly):
        v = (v*q+x) % P
    return v

polys, signatures, residues = [], [], []
for name,limbs in (("A",A),("B",B)):
    counts = histogram(tuple(map(decode,limbs)))
    assert not counts[16,16]
    sig = signature(counts)
    poly = numerator(counts)
    vals = tuple(evaluate(poly,q)*pow(d,-1,P)%P for q,d in zip((3,9),den))
    signatures.append(sig)
    residues.append(vals)
    polys.append(poly)
    print(name, "nonzero partition types:",len(counts),
          "pruning signature:",sig, "S(3),S(9):",vals,
          "numerator SHA256 (ASCII comma-separated ascending coefficients):",
          sha256(",".join(map(str,poly)).encode("ascii")).hexdigest(), flush=True)

# Undo D32 through the first unequal weight for exact coloring counts.
d = next(j for j in range(N+1) if polys[0][j] != polys[1][j])
low = []
for poly in polys:
    z = poly[:d+1]
    for k in range(1,d+1):
        for j in range(k,d+1):
            z[j] += z[j-k]
    low.append(z)
print("First differing weight:",d,"stable coefficients:",low[0][d],low[1][d],
      "common prefix:",low[0][:d],flush=True)
print("Agreement with logged witness:",
      signatures == [(774,281)]*2 and
      residues == [(2923514,682503606),(2923514,717889398)] and
      (d,low[0][d],low[1][d]) == (14,6,0),flush=True)
```
