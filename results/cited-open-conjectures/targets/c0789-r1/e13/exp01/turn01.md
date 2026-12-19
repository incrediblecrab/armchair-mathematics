```python
from itertools import combinations, product
from collections import Counter

# 0 = infinity; 1+5*l+i = layer l, index i (layers A,B,C).
V = tuple(range(16))
def perm(a, b, swap):
    return (0,) + tuple(1 + 5*((0,2,1)[l] if swap else l) + (a*i+b)%5
                        for l in range(3) for i in range(5))
S = perm(1,1,False)
H = perm(2,0,True)
G = [perm(pow(2,j,5),b,j%2) for j in range(4) for b in range(5)]
assert len(set(G)) == 20
E = list(combinations(V,2))
idx = {e:i for i,e in enumerate(E)}
def edge(x,y):
    return 1 << idx[tuple(sorted((x,y)))]
def bits(n):
    while n:
        q = n & -n
        yield q.bit_length()-1
        n ^= q
T = [[edge(g[x],g[y]) for x,y in E] for g in G]
def image(m,t):
    return sum(t[i] for i in bits(m))
pairs = {tuple(sorted({tuple(sorted((g[x],g[y]))) for g in G}))
         for x,y in combinations(V[1:],2)}
print("neighbor-pair orbits (length, first pair):",
      sorted((len(o),o[0]) for o in pairs))

pencil = [(1<<120) | sum(edge(v,w) for w in V if w!=v) for v in V]
def ranks(rows):
    # Independent variable per flag; bit 0 is the affine RHS.
    flags = {}
    for r,m in enumerate(rows):
        for p in bits(m):
            flags[r,p] = 1 << (1+len(flags))
    piv = {}
    contradiction = 0
    for i,j in combinations(range(len(rows)),2):
        a,b = bits(rows[i] & rows[j])
        eq = 1 ^ flags[i,a] ^ flags[i,b] ^ flags[j,a] ^ flags[j,b]
        while eq > 1:
            k = eq.bit_length()-1
            if k not in piv:
                piv[k] = eq
                break
            eq ^= piv[k]
        else:
            contradiction |= eq
    return len(piv), len(piv)+contradiction

cycles = []
seen = set()
for x in V:
    if x in seen:
        continue
    c = []
    while x not in seen:
        seen.add(x)
        c.append(x)
        x = H[x]
    if len(c)==4:
        cycles.append(c)
assert len(cycles)==3
square = edge(0,6)|edge(6,1)|edge(1,11)|edge(11,0)
CP = list(combinations(range(3),2))
match = [[sum(edge(cycles[a][i],cycles[b][(i+d)%4]) for i in range(4))
          for d in range(4)] for a,b in CP]
choices = [ds for n in range(3) for ds in combinations(range(4),n)]
seeds = set()
for selections in product(choices, repeat=3):
    deg = [0]*3
    m = square
    for j,((a,b),ds) in enumerate(zip(CP,selections)):
        deg[a] += len(ds)
        deg[b] += len(ds)
        for d in ds:
            m |= match[j][d]
    if max(deg)>2:
        continue
    for c,d in zip(cycles,deg):
        if d==0:
            m |= sum(edge(c[i],c[(i+1)%4]) for i in range(4))
        elif d==1:
            m |= edge(c[0],c[2]) | edge(c[1],c[3])
    assert m.bit_count()==16 and all((m&p).bit_count()==2 for p in pencil)
    assert image(m,T[5])==m
    seeds.add(m)
assert len(seeds)==143
intersections, rank_hist = Counter(), Counter()
survivors = []
for m in sorted(seeds):
    orbit = [image(m,t) for t in T[:5]]
    assert len(set(orbit))==5
    profile = tuple((m & n).bit_count() for n in orbit[1:3])
    intersections[profile] += 1
    if profile != (2,2):
        continue
    assert all((x&y).bit_count()==2 for x,y in combinations(orbit,2))
    r = ranks(pencil+orbit)
    rank_hist[r] += 1
    if r[0]==r[1]:
        survivors.append(hex(m))
print("h four-cycles:", cycles)
print("143 seeds; intersection counts at shifts +1,+2:", sorted(intersections.items()))
print("independent-flag (coefficient, augmented) ranks:", sorted(rank_hist.items()))
print("short seeds passing both filters:", len(survivors), survivors)
```
