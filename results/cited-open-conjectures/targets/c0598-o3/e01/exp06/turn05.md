```python
from itertools import combinations
from math import comb
from fractions import Fraction
import sympy as sp

# Find a reproducible unmarked seed in KG(13,6). Only the seed and the
# tie-breaking salt are needed to reconstruct arbitrarily large witnesses.
U = (1 << 13) - 1
V = [a for a in range(U + 1) if a.bit_count() == 6]
idx = {a: i for i, a in enumerate(V)}
def bits(z):
    while z:
        b = z & -z
        yield b
        z ^= b

N = [sum(1 << idx[(U ^ a) ^ b] for b in bits(U ^ a)) for a in V]
def mix(x):
    mask = (1 << 64) - 1
    x = ((x ^ (x >> 30)) * 0xbf58476d1ce4e5b9) & mask
    x = ((x ^ (x >> 27)) * 0x94d049bb133111eb) & mask
    return x ^ (x >> 31)

def walk(salt):
    rank = [mix((salt << 13) + a) for a in V]
    p, free = [0], (1 << len(V)) - 2
    while True:
        u = p[-1]
        cand = free & N[u]
        if not cand:
            return [V[i] for i in p]
        free &= ~(N[u] | (1 << u))
        opts = (b.bit_length()-1 for b in bits(cand))
        p.append(max(opts, key=lambda v: ((free & N[v]).bit_count(), rank[v])))

P, salt = [], None
for t in range(256):
    p = walk(t)
    if len(p) > len(P):
        P, salt = p, t
assert len(set(P)) == len(P)
assert all((not (a & P[j])) == (j == i+1)
           for i,a in enumerate(P) for j in range(i+1,len(P)))
print("KG(13,6) seed: salt", salt, "certified order",len(P),flush=True)

# Double any unmarked rank-r induced path: use alternating new labels,
# bridge by the old endpoint's complement, then reverse with labels swapped.
# Cross-copy pairs of opposite parity share a new label; same-parity pairs
# already intersect. The bridge misses only the two copies of the endpoint.
def lift(p,r):
    n = 2*r+1
    return ([a | 1 << (n+i%2) for i,a in enumerate(p)] +
            [((1 << n)-1) ^ p[-1]] +
            [p[i] | 1 << (n+1-i%2) for i in reversed(range(len(p)))])
p = P
for d in (7,8):
    n = 2*(d-1)+1
    for s in range(d+1):
        if s == 0:
            vs = [(A | (1 << (n + i%2)),0) for i,A in enumerate(p)]
        else:
            vs = [(A | (1<<n), (1<<n) | sum(list(bits(A))[:s-1])) for A in p]
        assert len(set(vs)) == len(vs)
        for i,(A,X) in enumerate(vs):
            assert A.bit_count()==d and X.bit_count()==s and X & A == X
            for j in range(i+1,len(vs)):
                B,Y = vs[j]
                I = A & B
                assert (A==B or not I or (I.bit_count()==1 and bool(X&Y))) == (j==i+1)
    print("Every mark count at d",d,"has certified order",len(p),flush=True)
    p = lift(p,d-1)

# Uniform deterministic static cop bound: greedily cover every d-subset
# of [m] by a DISJOINT cop support. With M=C(m,d), Q=C(m-d,d), each
# cop covers Q targets and each target has Q possible cops. Charging
# 1/g per newly covered target in a greedy step of gain g gives at most
# H_Q total charge on each cop's targets, hence at most (M/Q)*H_Q cops.
# An outside robber's intersection with [m] extends to such a target.
assert sum(Fraction(1,i) for i in range(1,33)) < Fraction(41,10)
assert sum(Fraction(7,10)**i / sp.factorial(i) for i in range(5)) > 2
def h10(q):
    # H_q <= H_32 + max(0,ceil(log2(q))-5)*log(2).
    return 41 + 7*max(0,(q-1).bit_length()-5)

def threshold(d,c):
    return min(3*d,(8*d+2)//3+c)

def bounds(d,c):
    m = threshold(d,c)
    Q = comb(m-d,d)
    return (comb(m,d)*h10(Q)//(10*Q), ((len(P)+1) << (d-7))-1)

# For large d advance by three. Certify the inequalities M'/Q' <=
# 7 M/Q and Q' <= 32 Q as integer polynomial inequalities on each
# residue class, by nonnegative coefficients after shifting the origin.
x = sp.symbols("x")
def rising(a,n):
    return sp.prod(a+j for j in range(1,n+1))
def tail(c):
    for i in range(3):
        d0 = 300+i
        m0 = (8*d0+2)//3+c
        assert m0 <= 3*d0
        d,m = d0+3*x,m0+8*x
        a,b = m-d,m-2*d
        polys = [7*rising(a,5)**2-rising(m,8)*rising(b,2),
                 32*rising(d,3)*rising(b,2)-rising(a,5)]
        if any(min(sp.Poly(f,x).all_coeffs())<0 for f in polys):
            return False
        # Q increases, so h10(Q)>=245 forever. Then
        # 7*(h10(Q)+35) <= 8*h10(Q), matching three path doublings.
        if h10(comb(m0-d0,d0))<245:
            return False
    return True

for c in range(16):
    if all(b <= L-2 for b,L in (bounds(d,c) for d in range(7,303))) and tail(c):
        # The induction uses the real cover bound growing by at most 8;
        # floor(B)<=L-2 implies B<L-1 and L'+1=8*(L+1).
        print("All d>=7, all s,k excluded at n >= min(3d,ceil(8d/3)+c), c =",c)
        print("(d, sufficient n, cop upper bound, path lower bound):",
              [(d,threshold(d,c),*bounds(d,c)) for d in (7,8,9,10,12,16,24)])
        break
else:
    print("No uniform threshold certified by this comparison.")
```
