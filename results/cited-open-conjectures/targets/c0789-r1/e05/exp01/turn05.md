```python
from itertools import combinations, product
from collections import Counter, defaultdict

shorts = [
    (5,32,0,36,192,0,0), (5,32,0,66,192,0,0),
    (5,32,24,36,0,0,0), (5,32,24,66,0,0,0),
    (33,2,0,12,160,0,0), (33,2,0,192,160,0,0),
    (33,2,20,12,0,0,0), (33,2,20,192,0,0,0),
]

def ones(m):
    while m:
        x = m & -m
        yield x.bit_length()-1
        m ^= x

def rot(m,j,n):
    j %= n
    return ((m << j) | (m >> (n-j))) % (1 << n)

def endpoints(e):
    d,a = divmod(e,16)
    return (a,(a+d+1)%16)

def translate(M,D,j):
    return sum(rot(m,j,16) << (16*d) for d,m in enumerate(M)) | (rot(D,j,8) << 112)

def pack(t):
    return sum(x << (5*j) for j,x in enumerate(t))

def triples(n):
    return [(x,y,n-x-y) for x in range(n+1) for y in range(n-x+1)]

pencil = [1<<120 for _ in range(16)]
for e in range(120):
    for a in endpoints(e):
        pencil[a] |= 1<<e

def projected(S):
    H = [i for i in range(7) if S[i].bit_count()==2]
    Z = [i for i in range(7) if not S[i]]
    active = [1]+H
    alt = lambda m: (m&85).bit_count()-(m&170).bit_count()
    options = defaultdict(list)
    for i,m in product(range(7),range(256)):
        d = i+1
        if alt(m) != -(d%2==0)-alt(S[i]): continue
        deg = pack(((m>>a)&1)+((m>>((a-d)%8))&1) for a in range(8))
        auto = pack((m&rot(m,j,8)).bit_count() for j in range(1,5))
        cross = pack((m&rot(S[i],j,8)).bit_count() for j in range(8))
        options[i,m.bit_count()].append((m,deg,auto,cross))
    deg0 = pack(2 if a in (0,2) else 4 for a in range(8))
    auto0 = pack(4-2*(5&rot(5,j,8)).bit_count() for j in range(1,5))
    cross0 = pack(2-(5&rot(17,j,8)).bit_count() for j in range(8))
    for h,z in product(triples(5),triples(7)):
        counts = dict(zip(active+Z,(2,)+h+z))
        if sum(c*c for c in counts.values())!=38: continue
        if sum(counts[i] for i in (0,2,4,6))%2: continue
        if not all(options[i,c] for i,c in counts.items()): continue
        table = defaultdict(list)
        for t in product(*(options[i,counts[i]] for i in Z)):
            table[sum(x[1] for x in t),sum(x[2] for x in t)].append(tuple(x[0] for x in t))
        for t in product(*(options[i,counts[i]] for i in active)):
            if sum(x[3] for x in t)!=cross0: continue
            key = deg0-sum(x[1] for x in t),auto0-sum(x[2] for x in t)
            for u in table.get(key,()):
                masks = dict(zip(active+Z,tuple(x[0] for x in t)+u))
                yield tuple(masks[i] for i in range(7))

# Independently enumerate lifts by all 2^13 choices rather than degree DFS.
def orbit_seeds(masks):
    es = [16*i+a for i,m in enumerate(masks) for a in ones(m)]
    assert len(es)==14
    degcode = lambda e: sum(1 << (5*a) for a in endpoints(e))
    start = sum(degcode(e) for e in es+[112,114])
    target = sum(2 << (5*a) for a in range(16))
    deltas = [degcode(e+8)-degcode(e) for e in es[1:]]
    def sums(ds):
        out=[(0,0)]
        for k,d in enumerate(ds):
            out += [(x+d,y|(1<<k)) for x,y in out]
        return out
    table = defaultdict(list)
    for x,y in sums(deltas[:6]): table[x].append(y)
    for x,z in sums(deltas[6:]):
        for y in table.get(target-start-x,()):
            lift = (y<<1)|(z<<7)
            M = [0]*7
            for k,e in enumerate(es):
                i,a=divmod(e,16)
                M[i] |= 1<<(a+8*((lift>>k)&1))
            orb = [translate(M,5,j) for j in range(16)]
            if all((t&orb[0]).bit_count()==2 for t in orb[1:]):
                yield tuple(M),orb

def rectangle_witness(rows):
    basis = {}
    for i in range(len(rows)):
        for j in range(i):
            t=rows[i]&rows[j]
            assert t.bit_count()==2
            q = 1 | (t<<(1+121*i)) | (t<<(1+121*j))
            p = 1<<(i*(i-1)//2+j)
            while q>1 and q.bit_length() in basis:
                a,b=basis[q.bit_length()]
                q ^= a
                p ^= b
            if q==1: return p
            if q: basis[q.bit_length()]=(q,p)
    return 0

def decode_rows(p):
    return [(i,j) for i in range(41) for j in range(i) if p>>(i*(i-1)//2+j)&1]

stats = Counter()
for idx,S in enumerate(shorts,1):
    base = pencil+[65535<<16]+[translate([m*257 for m in S],17,j) for j in range(8)]
    n=0
    for masks in projected(S):
        for M,orb in orbit_seeds(masks):
            n += 1
            rows = base+orb
            assert all((a&b).bit_count()==2 for a,b in combinations(rows,2))
            seen = {}
            triples_found = []
            for i,j in combinations(range(len(rows)),2):
                t = rows[i]&rows[j]
                if t in seen:
                    I = sorted(set((i,j)+seen[t]))
                    assert len(I)>=3 and all(rows[k]&t==t for k in I)
                    triples_found.append((tuple(I[:3]),tuple(ones(t))))
                else:
                    seen[t]=(i,j)
            if triples_found:
                cert = min(triples_found)
                stats["three-rectangle"]+=1
                if stats["three-rectangle"]==1:
                    print("Explicit triple: class, full masks, three row IDs, two column IDs",idx,M,*cert)
            else:
                p=rectangle_witness(rows)
                assert p
                stats["longer"]+=1
                print("No repeated column pair on three rows:",idx,M,"XOR length",p.bit_count())
            if idx==3 and M==(553,4608,0,128,33024,12290,49152):
                p=rectangle_witness(rows)
                print("Decoded previous 3-equation witness:",
                      [(i,j,tuple(ones(rows[i]&rows[j]))) for i,j in decode_rows(p)])
    print("class",idx,"unsigned orbit count",n,flush=True)
assert sum(stats.values())==28
print("Certificate types over all 28:",dict(stats))
```
