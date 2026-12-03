```python
# Lift the one-parameter test to Q[t]. Bound each determinant's degree,
# certify enough rational roots with multiplicities, and fix its value at 0.
from math import prod, isqrt
from fractions import Fraction
from base64 import b64decode
from zlib import decompress
from sympy import nextprime
import numpy as np

packed = "eJwFwTEOgkAQBdBMxuXnZ7OZSxhsKSw4mjfwIgZbCkIoCC2FBSUFBR3eACQC+t5JIoGcJZGr3KWVk0Z61kSvmmrk4O6udZ07IQJwRowLElyR4oY7HsjwRI4CJSrUaNDihQ49BoyY8MaMBR+s+GLDjgM/nBgRPDPmhQmvTHnjnQ9mfDJnwZIVazZs+WLHngNHTnxz5sIPV365cefBHxOf+pv/+NW34RW6MIQ1fENqN3tZZ4N9bLWvxXKRh2TylFwKKaWXSd4yyyKxPjTTXAsttdJaG5101kNjd3GZe7rejW5ybze7xeW+8KWvfO0bP/vN7/7wfRjDHJawhT0c4Rcqq62x3kabbbHNdjvsZ39NPHpC"
F = np.frombuffer(decompress(b64decode(packed)), dtype="<u2").astype(np.int64)
U = F[:112]
Y = 1 << 11
assert len(set(F)) == len(F) == 176 and all(F & (1 << 8))
h = [5,7,11,13,17,19,23,29]
P = prod(h)
D = prod(1-a*a for a in h)
weights = h+[1,2,3,1]
base = [prod(a for i,a in enumerate(weights) if m>>i&1) for m in range(4096)]

def table(t):
    b = Fraction(t)/6
    return [v*(b.numerator if m&Y else b.denominator) for m,v in enumerate(base)]

def rankdet(A,p):
    A = A.copy()
    n,m = A.shape
    r,d = 0,1
    for j in range(m):
        nz = np.flatnonzero(A[r:,j])
        if not len(nz):
            continue
        i = r+int(nz[0])
        if i != r:
            A[[i,r]] = A[[r,i]]
            d = -d
        v = int(A[r,j])
        d = d*v%p
        f = A[r+1:,j]*pow(v,-1,p)%p
        A[r+1:,j+1:] = (A[r+1:,j+1:]-f[:,None]*A[r,j+1:])%p
        r += 1
        if r==n:
            break
    return r, d if r==n==m else 0

def certify(label, rows, cols, t, *, rank=None, determinant=None):
    assert (rank is None) != (determinant is None)
    sep = rows[:,None]^cols
    vals = table(t)
    B = max(abs(vals[int(i)]) for i in np.unique(sep))
    k = len(rows) if rank is None else rank+1
    # Every k-minor of the integer matrix is bounded by Hadamard.
    bound = ((isqrt(k-1)+1)*B)**k
    if determinant is not None:
        assert len(rows)==len(cols) and (Fraction(t)/6).denominator==1
        bound += abs(determinant)
    q, modulus, count, maxrank = 1000000000,1,0,0
    while modulus <= bound:
        q = int(nextprime(q))
        assert q*q < 2**63
        r,d = rankdet(np.array([v%q for v in vals],dtype=np.int64)[sep],q)
        if rank is not None:
            assert r<=rank, (label,q,r,rank)
        else:
            assert d==determinant%q, (label,q,d,determinant%q)
        maxrank = max(maxrank,r)
        modulus *= q
        count += 1
    # A nonzero integer minor (or determinant difference) divisible by
    # the whole modulus would exceed the bound. A modular pivot minor
    # gives the complementary lower bound on rational rank.
    assert rank is None or maxrank==rank
    print(label, "certified:", f"rank {rank}" if rank is not None else "exact constant",
          "| primes:",count,"| bound bits:",bound.bit_length(),
          "| modulus bits:",modulus.bit_length(), flush=True)

# V' has zero diagonal blocks and off-diagonal blocks C/6, C^T/6
# in the partition by y-sign. Thus deg det(V) <= rank(V') = 2 rank(C).
certify("full cross-block C",F[(F&Y)!=0],F[(F&Y)==0],6,rank=56)
assert len(set(map(int,F & ~Y)))==120
print("V(6) has at most 120 distinct rows, hence nullity at least 56.")
certify("U(1)",U,U,1,rank=91)
certify("U(6)",U,U,6,rank=92)
certify("U(1/P)",U,U,Fraction(1,P),rank=97)

full0 = D**35 * 24**56
unbounded0 = (D*24)**20
certify("det V(0) = D^35 * 24^56",F,F,0,determinant=full0)
certify("det U(0) = (24*D)^20",U,U,0,determinant=unbounded0)

# For both pencils, t -> -t is conjugation by the diagonal of y-signs.
# Nullity k forces determinant multiplicity >= k. For V the two roots
# exhaust degree 112; for U the six roots exhaust its dimension 112.
assert 2*(21+20+15) == len(U) == 2*56
print("P =",P,"D =",D)
print("Over Q[t], det V = D^35 * 24^56 * (1-t^2/36)^56")
print("Over Q[t], det U = (24*D)^20 * (1-t^2/36)^20 * (1-t^2)^21 * (1-P^2*t^2)^15")
lead = Fraction((-2)**21*(1-P**2)**15,D**15) / Fraction(70,3)**36
p = 1000003
residue = (lead.numerator*pow(lead.denominator,-1,p))%p
assert residue==440072
print("Exact normalized Jacobi ratio at 1: (-2)^21*(1-P^2)^15 / (D^15*(70/3)^36)")
print("Its residue modulo 1000003:",residue)
```
