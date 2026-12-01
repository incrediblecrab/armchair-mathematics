```python
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb

# Independent whole-matroid check: q=5, s=4, without single-line recursion.
q, s = 5, 4
points = [(u,v) for u in range(4) for v in range(q) if u != 3 or v >= s]
n = len(points)
E = (1 << n) - 1
def mask(pred):
    return sum(1 << k for k,p in enumerate(points) if pred(*p))

rows = [mask(lambda u,v: u == a) for a in range(4)]
rows = [L for L in rows if L.bit_count() >= 3]
traces = [mask(lambda u,v: (v-t*u-b) % q == 0) for t in range(q) for b in range(q)]
four = [L for L in traces if L.bit_count() == 4]
three = [L for L in traces if L.bit_count() == 3]
assert (len(four),len(three)) == (5,20)
assert all((L & K).bit_count() <= 1 for L,K in combinations(rows+traces,2))

@cache
def euler(k):
    if k == 0:
        return (1,)
    A = euler(k-1)
    return tuple((j+1)*(A[j] if j < len(A) else 0)
                 + (k-j)*(A[j-1] if j else 0) for j in range(k))

def direct(lines):
    primal = [min(3,S.bit_count()) for S in range(E+1)]
    for L in lines:
        S = L
        while S:
            if S.bit_count() >= 3:
                primal[S] = 2
            S = (S-1) & L
    rk = [S.bit_count()-3+primal[E^S] for S in range(E+1)]
    H = {}
    dependent_proper = 0
    for T,r in enumerate(rk):
        missing = E ^ T
        while missing:
            bit = missing & -missing
            if rk[T|bit] == r:
                break
            missing ^= bit
        if missing:
            continue
        if r == T.bit_count():
            H[T] = euler(r)
            continue
        dependent_proper += (T != E)

        # Boolean upper Mobius transform of the spanning-set indicator:
        # for each flat F <= T this gives mu(F,T) of the flat lattice.
        subs = [0]
        bits = T
        while bits:
            bit = bits & -bits
            subs += [S|bit for S in subs]
            bits ^= bit
        mu = [int(rk[S] == r) for S in subs]
        h = 1
        while h < len(mu):
            for start in range(0,len(mu),2*h):
                for k in range(start,start+h):
                    mu[k] -= mu[k+h]
            h *= 2

        # Theorem 4.1 grouped by penultimate flat F.
        groups = defaultdict(int)
        for F,m in zip(subs,mu):
            if F in H:
                gap = r-rk[F]
                assert (-1)**gap*m > 0
                if gap >= 2:
                    groups[gap,H[F]] += abs(m)
        P = [abs(mu[0])] + [0]*(r-1)
        for (gap,A),w in groups.items():
            for j,c in enumerate(A):
                for t in range(1,gap):
                    P[j+t] += w*c
        assert P == P[::-1]
        H[T] = tuple(P)

    P = list(H[E])
    p = rk[E]-1
    g = []
    for k in range(p//2+1):
        g.append(P[k])
        for j in range(p-2*k+1):
            P[k+j] -= g[-1]*comb(p-2*k,j)
    assert not any(P)
    return tuple(g),len(H),dependent_proper

G = {}
for i,j,order in [(0,0,1),(5,0,1),(0,20,1),(5,20,1),(3,11,1),(3,11,-1)]:
    g,nf,nd = direct(rows + four[::order][:i] + three[::order][:j])
    if (i,j) in G:
        assert g == G[i,j]
    G[i,j] = g
    print((i,j,order), "flats", nf, "dependent proper flats", nd, "gamma", g, flush=True)

for (i,j),g in G.items():
    for k,c in enumerate(g):
        b = G[0,0][k]
        assert 20*(c-b) == 4*i*(G[5,0][k]-b) + j*(G[0,20][k]-b)
assert G[5,20] == (385,2502106,351259101,7199463456,32634899000,31519370409,3118641171)
corners = [G[i,j] for i in (0,5) for j in (0,20)]
for t,b in enumerate((4096,64,16,4,1),1):
    margin = min(sum((-1)**(t+k)*c*b**(len(g)-1-k) for k,c in enumerate(g))
                 for g in corners)
    assert margin > 0
    print("cut -1/%d, minimum signed cleared evaluation:" % b, margin)
```
