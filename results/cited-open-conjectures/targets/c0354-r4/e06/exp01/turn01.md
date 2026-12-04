```python
from collections import Counter
from math import comb, isqrt

s = 4
U = range(16)
w = [u.bit_count() for u in U]
H = [[max((u & ((1 << j)-1)).bit_count() + (v & ((1 << j)-1)).bit_count() - j
          for j in range(5)) for v in U] for u in U]
Z = [[H[u][v] + 4 - w[u] - w[v] for v in U] for u in U]

def L(d, h):
    return sum(comb(d, i) for i in range(h+1))

# Coefficients (a,b,c) represent twice the cardinality: a*k^2+b*k+c.
def poly(f):
    x, y, z = (f(k) for k in range(3))
    a = z - 2*y + x
    return a, 2*(y-x)-a, 2*x

def val(P, k):
    a, b, c = P
    return (a*k+b)*k+c

def K(d, t):
    r = d - ((d-t) % 2)
    return 2**(d-r) * L(r, (r-t)//2)

M = poly(lambda k: L(2*k+4, 2))
split = [poly(lambda k: K(2*k+i, 2*k)*K(k+4-i, k)) for i in range(5)]
print("twice product scores, split offsets 0..4:", split)

states = [(u,a,b) for u in U for a in range(H[u][u]//2+1)
          for b in range(Z[u][u]//2+1) if a+b]
assert all(a+b <= 2 for u,a,b in states)
W = [poly(lambda k: L(2*k,a)*L(k,b)) for u,a,b in states]

def compat(x, y):
    u,a,b = x
    v,c,d = y
    return u != v and a+c <= H[u][v] and b+d <= Z[u][v]

links = [sum(1 << j for j,y in enumerate(states) if compat(x,y)) for x in states]
zeros = [sum(1 << v for v in U if compat(x,(v,0,0))) for x in states]
hist, example = Counter(), {}
positive_skeletons = 0

def visit(avail, free, chosen, A, B, C):
    global positive_skeletons
    positive_skeletons += 1
    # All zero-budget traces in free are mutually compatible.
    m = free.bit_count()
    used, rem = 0, free
    for t in range(m+1):
        P = A, B, C+2*t
        hist[P] += comb(m,t)
        if P not in example:
            example[P] = chosen, used
        bit = rem & -rem
        used |= bit
        rem ^= bit
    while avail:
        bit = avail & -avail
        avail ^= bit
        i = bit.bit_length()-1
        d,e,f = W[i]
        visit(avail & links[i], free & zeros[i], chosen | bit, A+d, B+e, C+f)

visit((1 << len(states))-1, (1 << 16)-1, 0, 0, 0, 0)

def table(P):
    x,y = example[P]
    return sorted([row for i,row in enumerate(states) if x >> i & 1] +
                  [(u,0,0) for u in U if y >> u & 1])

# Find any positive value, or certify nonpositivity on all integers k>=1.
def winning_k(G):
    a,b,c = G
    if a > 0 or (a == 0 and b > 0):
        k = 1
        while val(G,k) <= 0:
            k *= 2
        return k
    candidates = [1]
    if a < 0:
        t = (-b)//(2*a)
        candidates += [max(1,t), max(1,t+1)]
    return next((k for k in candidates if val(G,k)>0), None)

def roots(G):
    a,b,c = G
    if a == 0:
        return {-c//b} if b and (-c)%b == 0 and -c//b >= 1 else set()
    disc = b*b-4*a*c
    if disc < 0 or isqrt(disc)**2 != disc:
        return set()
    h = isqrt(disc)
    return {x//(2*a) for x in (-b+h,-b-h) if x%(2*a)==0 and x//(2*a)>=1}

def diff(P,Q):
    return tuple(x-y for x,y in zip(P,Q))

assert all(winning_k(diff(P,M)) is None for P in split)
ties, wins = Counter(), []
mins = [None]*3
for P, count in hist.items():
    G = diff(P,M)
    k = winning_k(G)
    if k is not None:
        wins.append((k,P))
    if G != (0,0,0):
        for k0 in roots(G):
            ties[k0] += count
    D = diff(M,P)
    for i,x in enumerate((val(D,1), val(D,2)-val(D,1), 2*D[0])):
        mins[i] = x if mins[i] is None else min(mins[i],x)

print("nonzero states, positive-budget skeletons, total formal tables (incl empty), score polynomials:",
      len(states), positive_skeletons, sum(hist.values()), len(hist))
print("minima for twice deficit: D(1), first forward difference at 1, second difference:", mins)
print("winning polynomials:", len(wins), "identical ties:", hist[M],
      "additional tie tables by k:", sorted(ties.items()))
print("representative identical tie (bit 0 = first middle coordinate):", table(M))
one_below = (M[0],M[1],M[2]-2)
print("tables exactly one below for all k:", hist[one_below])

if wins:
    k,P = min(wins)
    T = table(P)
    p,q,n = 2*k,k,3*k+4
    ds = (p,1,1,1,1,q)
    types = [(p-a, *((u>>j)&1 for j in range(4)), b)
             for u,A,B in T for a in range(min(p,A)+1) for b in range(min(q,B)+1)]
    from math import prod
    size = sum(prod(comb(d,x) for x,d in zip(t,ds)) for t in types)
    I = min(sum(max(0,x+y-d) for x,y,d in zip(t,v,ds)) for t in types for v in types)
    O = min(sum(max(0,d-x-y) for x,y,d in zip(t,v,ds)) for t in types for v in types)
    best = max(K(d,p)*K(n-d,q) for d in range(p,n-q+1))
    print("candidate k,table:", k,T)
    print("direct size, min common ones, min common zeros, best product:", size,I,O,best)
    assert 2*size == val(P,k) and I>=p and O>=q and size>best
```
