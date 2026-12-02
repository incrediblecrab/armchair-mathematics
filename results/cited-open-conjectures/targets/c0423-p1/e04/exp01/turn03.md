```python
from math import isqrt
from itertools import product
from collections import Counter
import numpy as np

# n=3k+2, M=10k+7, t=6M. On the unique integral axis, change signs
# to make the axis (1,1,1). The three coordinates agree mod 3.
# Write their mean as 2h and their successive differences as 3d,3e.
def pair(h, d, e):
    c = 2*h
    b = (c+2*d+e, c-d+e, c-d-2*e)
    return b, tuple(2*c-x for x in b)

def good(b):
    return any(x % 5 == 0 for x in b)

local = Counter()
for h,d,e in product(range(5), repeat=3):
    M = 2*h*h + d*d+d*e+e*e
    if M % 5 != 2:
        continue
    b,v = pair(h,d,e)
    assert sum(x*x for x in b) == sum(x*x for x in v) == 6*M
    ng = int(good(b)) + int(good(v))
    assert ng == (2 if h%5 == 0 else 0 if h%5 in (1,4) else 1)
    local[h%5, ng] += 1
print("(h mod 5, good endpoints) -> residue triples:", sorted(local.items()))

# An escaping pair thus exists exactly when M-2h^2 is an Eisenstein
# norm for some h = +/-2 mod 5. All these differences end in 9.
B = 100_000_000
K = (B-2)//3
L = isqrt(10*K+9)
sieve = bytearray(b"\1")*(L+1)
for p in range(2,isqrt(L)+1):
    if sieve[p]:
        sieve[p*p::p] = bytes((L-p*p)//p+1)
primes = [p for p in range(2,L+1) if sieve[p]]

def bits(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

# For N=10j+9, count inert primes <= L having odd valuation.
oddval = np.zeros(K+1, dtype=np.int8)
for p in primes:
    if p%3 != 2 or p in (2,5):
        continue
    q,sign = p,1
    while q <= 10*K+9:
        j = -9*pow(10,-1,q) % q
        oddval[j::q] += sign
        q,sign = q*p,-sign
norm = (oddval == 0)
del oddval
# At most one inert prime above L can divide N. Once smaller inert
# valuations are even, its presence is detected by the 3-free unit mod 3.
q = 1
while q <= 10*K+9:
    m = 3*q
    j = (2*q-9)*pow(10,-1,m) % m
    norm[j::m] = False
    q = m

small = 1000
lim = isqrt(4*(10*small+9)//3)
brute = {d*d+d*e+e*e for d in range(-lim,lim+1) for e in range(-lim,lim+1)}
assert all(bool(norm[j]) == (10*j+9 in brute) for j in range(small+1))
normbits = bits(norm)
del norm

# Precisely the squarefree t=6M: M is odd, squarefree, and prime to 3.
sf = np.ones(K+1,dtype=np.bool_)
sf[2::3] = False
for p in primes:
    if p in (2,3,5):
        continue
    q = p*p
    sf[-7*pow(10,-1,q)%q::q] = False
target = bits(sf)
del sf
print("Squarefree 3|t shells through n =", B, ":", target.bit_count())

# k=0,7 are the two small controls from the previous computation.
for k in (0,7):
    M = 10*k+7
    candidates = [(h,M-2*h*h) for h in range(isqrt(M//2)+1) if h%5 in (2,3)]
    assert not any((normbits >> ((r-9)//10)) & 1 for h,r in candidates)
    print("No-escape control n =", 3*k+2, "; exhaustive (h,N):", candidates)

pending = target & ~((1<<0)|(1<<7))
hist = {}
last = None
for h in range(2,isqrt((10*K+7)//2)+1):
    if h%5 not in (2,3):
        continue
    # M-2h^2 = 10j+9 iff k = j+(2h^2+2)/10.
    shift = (2*h*h+2)//10
    hit = pending & (normbits << shift)
    if hit:
        hist[h] = hit.bit_count()
        last = h,hit.bit_length()-1
        pending ^= hit
    if not pending:
        break
print("Additional shells without an escaping pair:", pending.bit_count())
print("Cumulative escaping shells by |h|:",
      [(v,sum(c for h,c in hist.items() if h<=v)) for v in (10,25,50,100,250,500)])
print("Largest least |h|, number first hit there, example n:",
      last[0],hist[last[0]],3*last[1]+2)

h,k = last
n,M = 3*k+2,10*k+7
N = M-2*h*h
# Recover a norm witness in the sector d>=e>=0 (units and conjugation).
for e in range(isqrt(N//3)+1):
    D = 4*N-3*e*e
    r = isqrt(D)
    if r*r == D and (r-e)%2 == 0:
        d = (r-e)//2
        if d >= e:
            break
else:
    raise ArithmeticError(("norm witness missing",N))
assert d*d+d*e+e*e == N
b,v = pair(h,d,e)
if good(b):
    b,v = v,b
assert not good(b) and good(v) and sum(x*x for x in v) == 20*n+2
u,vv = [x for x in v if x%5]
w, = [x//5 for x in v if x%5 == 0]
if u%2 == 0:
    u,vv = vv,u
u = u if u%5 == 1 else -u
vv = vv if vv%5 == 1 else -vv
x,y,z = (u-1)//10,(vv+5*w-1)//10,(vv-5*w-1)//10
assert x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2 == n
print("Hardest-shell certificate (n,M,h,d,e,b,H(b),P witness):",
      (n,M,h,d,e,b,v,(x,y,z)))
```
