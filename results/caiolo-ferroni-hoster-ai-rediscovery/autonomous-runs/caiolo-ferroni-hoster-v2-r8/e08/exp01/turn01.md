```python
from itertools import combinations
from collections import Counter
from math import comb

# A point's base-4 digits are coordinates in F_2[w]/(w^2+w+1).
# Addition is XOR; W[v] is scalar multiplication by w.
def geometry(d):
    n = 4**d
    W = [sum((0, 2, 3, 1)[(v >> (2*i)) & 3] << (2*i)
             for i in range(d)) for v in range(n)]
    def line(a, b):
        c = a ^ W[a ^ b]
        return frozenset((a, b, c, c ^ a ^ b))
    return n, line

def mask(points):
    return sum(1 << v for v in points)

def proposed_g(n):
    num = (n-1)*(n-4)*((n-9)*(n-16)+12)
    assert num % 120 == 0
    return num // 120

for d in range(2, 7):
    n, line = geometry(d)
    triple = (0, 1, 4)
    forbidden = set.union(*(set(line(a,b)) for a,b in combinations(triple,2)))
    hist = Counter()
    for v in range(n):
        if v not in forbidden:
            secants = set.union(*(set(line(a,b)) for a,b in combinations((*triple,v),2)))
            hist[16-len(secants)] += 1
    # AGL is transitive on ordered noncollinear triples.
    # After division by n for translations, divide by 5! for orderings.
    num = (n-1)*(n-4)*sum(cnt*(n-16+j) for j,cnt in hist.items())
    assert num == 120*proposed_g(n)
    print("anchored count", d, "opposite-intersection histogram", sorted(hist.items()),
          "g", num//120, flush=True)

for d in (2, 3):
    n, line = geometry(d)
    lines = {line(a,b) for a,b in combinations(range(n),2)}
    collinear = {t for L in lines for t in combinations(sorted(L),3)}
    caps = []
    for a,b,c,e in combinations(range(n),4):
        f = a ^ b ^ c ^ e
        if f > e:
            T = (a,b,c,e,f)
            if all(tr not in collinear for tr in combinations(T,3)):
                caps.append(T)
    assert len(caps) == proposed_g(n) and len(lines)*12 == n*(n-1)
    print("unanchored enumeration", d, "lines", len(lines), "zero-sum caps", len(caps),
          flush=True)
    if d == 2:
        lines16 = {mask(L) for L in lines}
        caps16 = [mask(T) for T in caps]

# For n=16 form the actual rank-5 bases, take their downward closure,
# and obtain each proper flat as the closure of an independent set.
# Compute H* from Definitions 2.4, 2.8, 3.1:
# C_d=(-x)^d, B_d=(-1)^d, k'=C^{-1}B,
# Q=(xC-B)/(x-1), H*=Q^{-1}C. All operations below are over Z[x].
def direct(t):
    n = 16
    top = (1 << n)-1
    excluded5 = set(caps16[:t])
    indep = [set() for _ in range(6)]
    for T in combinations(range(n),5):
        S = mask(T)
        if S not in excluded5 and all(S & L != L for L in lines16):
            indep[5].add(S)
    for k in range(5,0,-1):
        for S in indep[k]:
            bits = S
            while bits:
                e = bits & -bits
                indep[k-1].add(S ^ e)
                bits ^= e
    rank = {top: 5}
    for k in range(5):
        for S in indep[k]:
            rem = top ^ S
            F = S
            while rem:
                e = rem & -rem
                if (S | e) not in indep[k+1]:
                    F |= e
                rem ^= e
            assert F not in rank or rank[F] == k
            rank[F] = k
    F0 = {0: [1]}
    for T in sorted(rank, key=int.bit_count):
        if T == 0:
            continue
        r = rank[T]
        p = [0]*(r+1)
        S = (T-1) & T
        while True:
            if S in F0:
                gap = r-rank[S]
                sg = -((-1)**gap)
                for i,v in enumerate(F0[S]):
                    for j in range(gap+1):
                        p[i+j] += sg*v
            if S == 0:
                break
            S = (S-1) & T
        F0[T] = p
    H = [0]*6
    for S,p in F0.items():
        gap = 5-rank[S]
        for i,v in enumerate(p):
            H[i+gap] += (-1)**gap*v
    A = H[0]
    B = H[1]-4*A
    C = H[2]-6*A-2*B
    assert H == [A,4*A+B,6*A+2*B+C,4*A+B,A,0]
    return (A,B,C), H[:-1], tuple(Counter(rank.values())[i] for i in range(6))

rows = [direct(t) for t in range(len(caps16)+1)]
first = rows[0][0]
step = tuple(v-u for u,v in zip(first, rows[1][0]))
for t, (G,H,ranks) in enumerate(rows):
    A,B,C = G
    assert G == tuple(u+t*v for u,v in zip(first,step))
    assert A > 0 and C > 0 and A-B+C < 0 and B*B > 4*A*C
    if t in (0,1,len(caps16)//2,len(caps16)):
        print("individual flats", "t", t, "rank sizes", ranks, "H", H,
              "Gamma", G, "Gamma(-1)", A-B+C, "D", B*B-4*A*C)
print("all prefixes", len(rows), "exact Gamma increment", step)
```
