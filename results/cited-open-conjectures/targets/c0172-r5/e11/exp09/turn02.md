```python
from itertools import product, permutations
from functools import cache
from collections import defaultdict, Counter
import numpy as np

# Three two-column slabs make the 3x6 array. Test for a single proper
# core witness per geometry that works for EVERY subset of marked faces.
# Slab type order: first column top to bottom, then second column.
C = [c for c in product(range(4), repeat=4) if all(a != b for a,b in zip(c,c[1:]))]
def canon(c):
    d = {}
    return tuple(d.setdefault(v,len(d)) for v in c)
adj = [[j for j,r in enumerate(C) if all(a != b for a,b in zip(l,r))] for l in C]
triples = [(i,j,k) for i,l in enumerate(C) if l == canon(l)
           for j in adj[i] for k in adj[j]
           if l[0] != C[k][0] and l[3] != C[k][3]]
P = np.array([tuple(1<<v for v in C[i]+C[j]+C[k]) for i,j,k in triples], dtype=np.uint8)
base = np.zeros_like(P)
for v in range(12):
    x,y = divmod(v,4)
    for X,Y in ((x-1,y),(x+1,y),(x,y-1),(x,y+1)):
        if 0 <= X < 3 and 0 <= Y < 4:
            base[:,v] |= P[:,4*X+Y]
pop = np.array([m.bit_count() for m in range(16)])
tiles = []
for x,y in product(range(2), range(3)):
    a = 4*x+y
    b,c,d = a+4,a+5,a+1
    union = P[:,a] | P[:,b] | P[:,c] | P[:,d]
    z = 15 ^ union
    tiles.append([
        (P[:,a] != P[:,c], [(a,P[:,c]),(c,P[:,a])]),
        (P[:,b] != P[:,d], [(b,P[:,d]),(d,P[:,b])]),
        (pop[union] == 3, [(v,z) for v in (a,b,c,d)])
    ])

# A seam token names both apex colors, all four seam colors, and
# the colors still requested at the two nonretained seam vertices.
# Quotient the WHOLE token by a simultaneous color permutation.
perms = list(permutations(range(4)))
maps = [tuple(sum(1<<p[j] for j in range(4) if m>>j&1) for m in range(16)) for p in perms]
@cache
def renamings(t,b,i):
    seq = (t,b)+C[i]
    imgs = [tuple(p[v] for v in seq) for p in perms]
    best = min(imgs)
    return best,[maps[k] for k,img in enumerate(imgs) if img == best]
token_ids = {}
equal = []
@cache
def token(t,b,i,m,n):
    best,rr = renamings(t,b,i)
    key = best + min((r[m],r[n]) for r in rr)
    if key not in token_ids:
        token_ids[key] = len(equal)
        equal.append(t == b)
    return token_ids[key]
subs = [[q for q in range(16) if q & ~m == 0] for m in range(16)]
@cache
def endpoint(t,b,i,m,n):
    s = C[i]
    # Properness means every required neighborhood must contain all
    # three non-self colors. Vertical neighbors occur in both slabs.
    miss1 = 15 ^ ((1<<s[1]) | m)
    miss2 = 15 ^ ((1<<s[2]) | n)
    opt1 = m & ~((1<<s[0]) | (1<<s[2]))
    opt2 = n & ~((1<<s[1]) | (1<<s[3]))
    accepts = frozenset(token(t,b,i,p,q) for p in subs[opt1] for q in subs[opt2])
    return (not (miss1 or miss2), token(t,b,i,miss1,miss2),
            accepts, sum(1<<u for u in accepts))
@cache
def caps(i,k):
    return [(t,b) for t,b in product(range(4), repeat=2)
            if t not in (C[i][0],C[k][0]) and b not in (C[i][3],C[k][3])]

geoms = list(product(range(3), repeat=6))
prefix, middle, suffix = [], [], []
for g in geoms:
    rules = [T[h] for T,h in zip(tiles,g)]
    ids = np.flatnonzero(np.logical_and.reduce([ok for ok,adds in rules]))
    N = base[ids].copy()
    for ok,adds in rules:
        for v,mask in adds:
            N[:,v] |= mask[ids]
    good = np.flatnonzero((pop[N[:,4:8]] >= 3).all(axis=1))
    records = set()
    for j in good:
        i,_,k = triples[ids[j]]
        records.add((i,k,int(N[j,1]),int(N[j,2]),int(N[j,9]),int(N[j,10])))
    left, right, rel = set(), set(), defaultdict(int)
    for i,k,m,n,p,q in records:
        for t,b in caps(i,k):
            lf, ld, la, _ = endpoint(t,b,i,m,n)
            rf, rd, _, rb = endpoint(t,b,k,p,q)
            if lf: left.add(rd)
            if rf: right.add(ld)
            for u in la: rel[u] |= rb
    prefix.append(frozenset(left))
    middle.append(dict(rel))
    suffix.append(frozenset(right))

groups = defaultdict(list)
for a,P0 in enumerate(prefix):
    groups[P0].append(a)
final_words = [0]*len(equal)
for c,Q in enumerate(suffix):
    for u in Q: final_words[u] |= 1<<c
ALL = (1<<len(geoms))-1
@cache
def completions(bits):
    out = 0
    while bits:
        bit = bits & -bits
        out |= final_words[bit.bit_length()-1]
        if out == ALL: break
        bits ^= bit
    return out

counts = Counter()
examples = []
for b,rel in enumerate(middle):
    finish = {u:completions(bits) for u,bits in rel.items()}
    for req,aa in groups.items():
        eq = ne = 0
        for u in req:
            if equal[u]: eq |= finish.get(u,0)
            else: ne |= finish.get(u,0)
            if eq == ne == ALL: break
        miss = ALL ^ (eq|ne)
        for name,bits in [('both',eq&ne),('equal_only',eq&~ne),
                          ('unequal_only',ne&~eq),('neither',miss)]:
            counts[name] += len(aa)*bits.bit_count()
        if miss and len(examples)<10:
            c = (miss & -miss).bit_length()-1
            examples.append((geoms[aa[0]],geoms[b],geoms[c]))
assert sum(counts.values()) == 3**18
print('slabs, seam tokens, distinct prefix sets:', len(geoms),len(equal),len(groups))
print('two-sided marking-independent proper-core witnesses, by apex relation:',dict(counts))
print('first geometries needing a weaker test (not counterexamples):',examples)
if not counts['neither']:
    print('all individually marked arrays covered:',24**18)
```
