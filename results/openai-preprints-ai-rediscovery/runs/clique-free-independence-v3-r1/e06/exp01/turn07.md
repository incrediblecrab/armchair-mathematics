```python
from math import comb
from fractions import Fraction
from itertools import combinations

# Points (x,y) form I. The other vertices are two signed copies of each
# nonvertical line (s,t), adjacent to their incident points. For each
# slope, join every positive line to every negative line.
def affine_exchange(b):
    m = b*b
    adj = [0]*(3*m)
    def edge(u,v):
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    for s in range(b):
        for t in range(b):
            k = s*b+t
            for x in range(b):
                i = x*b+(s*x+t)%b
                edge(i,m+k)
                edge(i,2*m+k)
            for u in range(b):
                edge(m+k,2*m+s*b+u)
    assert all(a.bit_count() == 2*b for a in adj)
    return adj

# Exact joint profile of rank, intersection, union of maximum sets at b=2.
b = 2
m = b*b
adj = affine_exchange(b)
I = (1<<m)-1
n = len(adj)
rank = [0]*(1<<n)
core = [0]*(1<<n)
hull = [0]*(1<<n)
for S in range(1,1<<n):
    v = S & -S
    T = S ^ v
    U = T & ~adj[v.bit_length()-1]
    a, d = rank[T], 1+rank[U]
    rank[S] = max(a,d)
    core[S] = core[T] if a>d else (v|core[U]) if d>a else core[T] & (v|core[U])
    hull[S] = hull[T] if a>d else (v|hull[U]) if d>a else hull[T] | v | hull[U]
pure = [S for S in range(1<<n) if S.bit_count()==rank[-1] and rank[S]==rank[-1]]
assert I in pure and len(pure)==1+2**b and core[-1]==0
assert all(S==I or S&I==0 for S in pure)
for J in pure:
    if J==I:
        continue
    seen = 1
    while True:
        new = seen
        for v in range(n):
            if seen >> v & 1:
                new |= adj[v] & (I|J)
        if new==seen:
            break
        seen=new
    assert seen==I|J
den = 1<<n
print("b=2, uniform half-sample")
print("E core on I, E total core:",
      Fraction(sum((C&I).bit_count() for C in core),den),
      Fraction(sum(C.bit_count() for C in core),den))
destroyed = [S for S in range(den) if not any(J!=I and J&S==J for J in pure)]
print("P(all old outside exchanges destroyed):",Fraction(len(destroyed),den))
print("P(all destroyed, some I retained, no I vertex in ANY new optimum):",
      Fraction(sum(bool(S&I) and not (hull[S]&I) for S in destroyed),den))

# Compare the two pure phases exactly for larger prime orders. This
# comparison alone does not exclude mixed optimal sets after thinning.
def conv(x,y):
    z = [0]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,c in enumerate(y):
            z[i+j] += a*c
    return z

def phase_prob(b):
    B = [comb(b,j) for j in range(b+1)]
    H, cumul = [], 0
    for a in B:
        H.append((cumul+a)**2-cumul**2)
        cumul += a
    # index b+j represents a phase difference j for one slope group
    one = conv(B,H[::-1])
    counts = [1]
    for _ in range(b):
        counts = conv(counts,one)
    assert sum(counts) == 1<<(3*b*b)
    return Fraction(sum(counts[b*b:]),sum(counts))

for b in (2,3,5,7,11,17,31,53):
    p = phase_prob(b)
    print("b =", b, "P(retained I ties/beats best pure outside) =",
          p if b<=3 else format(float(p),".10g"))
```
