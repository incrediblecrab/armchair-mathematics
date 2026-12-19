```python
from itertools import combinations
from collections import Counter
import base64, zlib

k, m = 6, 4
# Nibbles, least significant first: reversed, equal second, one cross, disjoint.
# Bit d in each nibble means cyclic distance d is present, including d=0.
V = [(i,a,b) for a in range(m) for i in range(k) for b in range(m) if a != b]
n = len(V)
U = (1 << n) - 1
base = [0]*n
relation = [[-1]*n for _ in V]
unit = [[0]*n for _ in range(16)]
for u,(i,a,b) in enumerate(V):
    for v,(j,c,e) in enumerate(V):
        d = min((i-j)%k, (j-i)%k)
        if a == c:
            if d == 1:
                base[u] |= 1 << v
        else:
            t = 0 if (a,b)==(e,c) else 1 if b==e else 2 if a==e or b==c else 3
            f = 4*t + d
            relation[u][v] = f
            unit[f][u] |= 1 << v
tables = [[[sum(unit[4*t+d][u] for d in range(4) if h>>d & 1)
            for u in range(n)] for h in range(16)] for t in range(4)]

def graph(h):
    return [b|r|s|x|j for b,r,s,x,j in zip(base,*(
        tables[t][h>>(4*t)&15] for t in range(4)))]

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def extension(A):
    # Every vertex can be mapped to vertex 0 by rotation and label permutation.
    root = 0
    S = U & ~(A[root] | 1)
    for v in bits(A[root]):
        T = S & ~A[v]
        for w in bits(A[v] & S):
            H = T & ~A[w]  # outside N[root,v,w]; w is already excluded from T
            if not H:
                continue
            for x in bits(A[w] & T):
                Z = H & ~A[x]
                if not Z:
                    continue
                for y in bits(H & A[x]):
                    E = A[y] & Z
                    if E:
                        return (root,v,w,x,y,(E & -E).bit_length()-1)
    return None

M = 1 << 16
ALL = (1 << M)-1
planes = [(ALL // ((1 << (1<<j))+1)) << (1<<j) for j in range(16)]
todo = ALL ^ 1
free = []
witnesses = 0
example = None
while todo:
    lo = todo & -todo
    h = lo.bit_length()-1
    A = graph(h)
    p = extension(A)
    if p is None:
        free.append(h)
        todo ^= lo
        continue
    assert len(set(p)) == k
    cube = ALL
    for i,j in combinations(range(k),2):
        u,v = p[i],p[j]
        edge = (j == i+1)
        assert bool(A[u] >> v & 1) == edge
        f = relation[u][v]
        if f >= 0:
            cube &= planes[f] if edge else ~planes[f]
    assert cube & lo
    if example is None:
        example = (f"{h:04x}", [V[u] for u in p], (cube & todo).bit_count())
    todo &= ~cube
    witnesses += 1

def domination(A):
    C = [s | (1<<u) for u,s in enumerate(A)]
    for v in range(n):
        S = U & ~(C[0] | C[v])
        if not S:
            return (0,v)
        for w in range(v,n):
            if not S & ~C[w]:
                return (0,v,w)
    return None

hist = Counter()
undominated = []
for h in free:
    D = domination(graph(h))
    if D is None:
        undominated.append(h)
    hist[len(D) if D else ">3"] += 1

def encode(L):
    if len(L) <= 200:
        return " ".join(f"{h:04x}" for h in L)
    s = sum(1<<h for h in L)
    return "zlib/base85 little-endian bitset: " + base64.b85encode(
        zlib.compress(s.to_bytes(8192,"little"),9)).decode()

print("k,m,n =",k,m,n)
print("nonempty mask tuples =",M-1,"with induced P6 =",M-1-len(free),
      "P6-free =",len(free),"verified path cubes =",witnesses)
print("example (mask, Qxyz, masks excluded by this path) =",example)
print("P6-free masks:",encode(free))
print("sizes of first dominating certificates (not necessarily minimum):",dict(hist))
print("P6-free masks without a dominating triple:",encode(undominated))
```
