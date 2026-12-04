```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
import base64, json, zlib

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def pairbits(n):
    return list(combinations(range(n),2))

# At 42 edges, incidence capacity is exactly 21: all seven footprints
# are triples, and every H vertex has degree 7 minus its multiplicity.
# Enumerate the nonsingleton columns up to row permutation. Singletons
# fill each row to size 3; zero columns then fill H to order 15.
P = list(permutations(range(7)))
im = np.array([[sum(1<<p[i] for i in bits(s)) for s in range(128)]
               for p in P],dtype=np.uint8)
allp = np.arange(len(P))
sizes = {r:[s for s in range(1,127) if s.bit_count()==r] for r in range(2,7)}
tables = defaultdict(list)

def generate(cols, room, spent, last, layer, group, stab):
    if spent >= 6:
        ns = [0]*7
        for s in cols:
            for i in bits(s):
                ns[i] |= s^(1<<i)
        if all(v.bit_count()>=3 for v in ns):
            C = cols + tuple(1<<i for i in range(7) for _ in range(room[i])) + (0,)*(spent-6)
            assert len(C)==15 and sum(v.bit_count() for v in C)==21
            tables[spent-6].append(C)
    for r in range(2,min(last,10-spent,6)+1):
        fresh = r!=last
        G = stab if fresh else group
        seen = set()
        for s in sizes[r]:
            if (not fresh and s<layer[-1]) or s in seen or any(room[i]==0 for i in bits(s)):
                continue
            orbit = im[stab,s]
            seen.update(map(int,orbit))
            if s!=int(orbit.min()):
                continue
            L = (s,) if fresh else layer+(s,)
            # Only permutations preserving the larger column layers
            # can improve this sorted layer.
            Z = np.sort(im[np.ix_(G,L)],axis=1)
            I = np.arange(len(G))
            ok = True
            for j,u in enumerate(L):
                v = Z[I,j]
                if int(v.min())<u:
                    ok = False
                    break
                I = I[v==u]
            if ok:
                room1 = tuple(v-((s>>i)&1) for i,v in enumerate(room))
                generate(cols+(s,),room1,spent+r-1,r,L,G,G[I])
generate((),(3,)*7,0,7,(),allp,allp)
print("42-edge tables by number of degree-seven vertices, strata 0..3",
      {i:len(tables[i]) for i in range(4)},flush=True)

# For each induced six-set, encode the graph on its vertices by a
# lexicographic 15-bit edge mask. Mark exactly the 360 labelled P6s.
def edgeword(H,I):
    return sum(((H[i]>>j)&1)<<k for k,(i,j) in enumerate(combinations(I,2)))

bad1 = np.zeros((1024,32),dtype=bool)
bad2 = np.zeros((64,16,16),dtype=np.uint8)
for p in permutations(range(6)):
    H = [0]*6
    for i,j in zip(p,p[1:]):
        H[i] |= 1<<j
        H[j] |= 1<<i
    bad1[edgeword(H,range(5)),H[5]] = True
    bad2[edgeword(H,range(4)),H[4]&15,H[5]&15] |= 1<<((H[4]>>5)&1)
assert int(bad1.sum())==360
edges = pairbits(7)
I4,I5 = list(combinations(range(8),4)),list(combinations(range(8),5))
def projections(sets):
    return np.array([[sum(((s>>i)&1)<<k for k,i in enumerate(I)) for s in range(128)]
                     for I in sets],dtype=np.int16)
p4,p5 = projections(I4),projections(I5)
P6words = set()
for p in permutations(range(6)):
    H = [0]*6
    for i,j in zip(p,p[1:]):
        H[i] |= 1<<j
        H[j] |= 1<<i
    P6words.add(edgeword(H,range(6)))

@lru_cache(maxsize=4096)
def rootdata(mask):
    B = [128]*7+[127]
    for k in bits(mask):
        i,j = edges[k]
        B[i] |= 1<<j
        B[j] |= 1<<i
    if any(edgeword(B,I) in P6words for I in combinations(range(8),6)):
        return None
    d4 = np.array([edgeword(B,I) for I in I4],dtype=np.int16)
    d5 = np.array([edgeword(B,I) for I in I5],dtype=np.int16)
    return d4,d5

def completions(C):
    T = [sum(1<<j for j,s in enumerate(C) if s>>i&1) for i in range(7)]
    need = sum(1<<k for k,(a,b) in enumerate(edges) if not T[a]&T[b])
    d = [0]*7
    for k in bits(need):
        a,b = edges[k]
        d[a] += 1
        d[b] += 1
    assert max(d)<=3
    opt = [k for k,(a,b) in enumerate(edges) if not need>>k&1 and d[a]<3 and d[b]<3]
    def walk(l,m):
        yield m
        for j in range(l,len(opt)):
            k = opt[j]
            a,b = edges[k]
            if max(d[a],d[b])==3: continue
            d[a] += 1
            d[b] += 1
            yield from walk(j+1,m | (1<<k))
            d[a] -= 1
            d[b] -= 1
    yield from walk(0,need)

def degree_filter(forbid,required):
    n = len(required)
    must,may = [],[]
    for i in range(n):
        must.append(sum(1<<j for j in range(n) if i!=j and forbid[i,j]&1))
        may.append(sum(1<<j for j in range(n) if i!=j and not forbid[i,j]&2))
    while True:
        changed = False
        for i,k in enumerate(required):
            if must[i]&~may[i] or must[i].bit_count()>k or may[i].bit_count()<k:
                return False
            if may[i]==must[i]: continue
            if must[i].bit_count()==k:
                drop = may[i]^must[i]
                may[i] = must[i]
                for j in bits(drop): may[j] &= ~(1<<i)
                changed = True
            elif may[i].bit_count()==k:
                take = may[i]^must[i]
                must[i] = may[i]
                for j in bits(take): must[j] |= 1<<i
                changed = True
        if not changed: return True

for empty in (0,1):
    counts = Counter()
    alive = []
    for C0 in tables[empty]:
        C = np.array(C0)
        required = [7-s.bit_count() for s in C0]
        once = p5[:,C]
        twice = p4[:,C]
        for M in completions(C0):
            counts["A_choices"] += 1
            d = rootdata(M)
            if d is None: continue
            counts["root_free"] += 1
            d4,d5 = d
            if bad1[d5[:,None],once].any(): continue
            counts["one_H_free"] += 1
            f = np.bitwise_or.reduce(bad2[d4[:,None,None],twice[:,:,None],twice[:,None,:]],axis=0)
            np.fill_diagonal(f,0)
            if (f==3).any(): continue
            counts["two_H_pairwise_feasible"] += 1
            if not degree_filter(f,required): continue
            counts["degree_propagation_pass"] += 1
            alive.append((C0,M))
    print("degree-seven vertices",empty,dict(counts),"surviving tables",len({C for C,M in alive}),flush=True)
    if alive:
        print("surviving layouts [column masks, lex A edge mask]",
              base64.b85encode(zlib.compress(json.dumps(alive).encode(),9)).decode(),flush=True)
```
