```python
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, product
from operator import xor

shorts = [
    (5,32,0,36,192,0,0), (5,32,0,66,192,0,0),
    (5,32,24,36,0,0,0), (5,32,24,66,0,0,0),
    (33,2,0,12,160,0,0), (33,2,0,192,160,0,0),
    (33,2,20,12,0,0,0), (33,2,20,192,0,0,0),
]
assert all(len(s) == 7 and sum(m.bit_count() for m in s) == 7 for s in shorts)

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def rot(m,j,n):
    j %= n
    return ((m << j) | (m >> (n-j))) & ((1 << n)-1)

def factor(M,D,j):
    return sum(rot(m,j,16) << (16*k) for k,m in enumerate(M)) | (rot(D,j,8) << 112)

def ends(e):
    k,i = divmod(e,16)
    return i,(i+k+1)%16

pencil = [1 << 120 for _ in range(16)]
for e in range(120):
    for v in ends(e):
        pencil[v] |= 1 << e
assert all(R.bit_count() == 16 for R in pencil)

# Use Lemma 2.7 directly: no gauge fixing, and different flags of
# different translates are independent. Retain the source equations.
def extend_signing(oldrows, oldbasis, oldeqs, more):
    rows, basis, eqs = oldrows.copy(), oldbasis.copy(), oldeqs.copy()
    for R in more:
        i = len(rows)
        for j,S in enumerate(rows):
            common = R & S
            assert common.bit_count() == 2
            q = 1 | (common << (1+121*i)) | (common << (1+121*j))
            p = 1 << len(eqs)
            eqs.append(q)
            while q > 1:
                k = q.bit_length()
                if k not in basis:
                    basis[k] = (q,p)
                    break
                a,b = basis[k]
                q ^= a
                p ^= b
            if q == 1:
                assert p.bit_count() % 2 == 1
                assert reduce(xor,(eqs[t] for t in bits(p)),0) == 1
                return None,p
        rows.append(R)
    return (rows,basis,eqs),0

def triples(n):
    return [(x,y,n-x-y) for x in range(n+1) for y in range(n+1-x)]

# Base 32 is carry-free here: at most 14 projected edges, each
# contributing at most one to any given coordinate.
def pack(values):
    return sum(v << (5*j) for j,v in enumerate(values))

D = 0b101
target_deg = pack(2 if i in (0,2) else 4 for i in range(8))
target_corr = pack(4-2*(D & rot(D,j,8)).bit_count() for j in range(1,5))
target_short = pack(2-(D & rot(17,j,8)).bit_count() for j in range(8))
total = Counter()
best = None

def search(idx,short):
    global best
    H = [d for d,m in enumerate(short,1) if m.bit_count()==2]
    Z = [d for d,m in enumerate(short,1) if not m]
    active = [2]+H
    assert len(H)==len(Z)==3 and short[1].bit_count()==1
    base_rows = pencil+[65535 << 16]+[factor([257*m for m in short],17,j) for j in range(8)]
    base,p = extend_signing([],{},[],base_rows)
    assert base is not None and not p
    opts = defaultdict(list)
    for d,sm in enumerate(short,1):
        # Alternating sum of the eight diameter columns against a step-d column.
        h = (sm & 85).bit_count()-(sm & 170).bit_count()
        b = -int(d%2==0)-h
        for m in range(256):
            if (m & 85).bit_count()-(m & 170).bit_count()!=b:
                continue
            deg = pack(((m>>i)&1)+((m>>((i-d)%8))&1) for i in range(8))
            corr = pack((m & rot(m,j,8)).bit_count() for j in range(1,5))
            sh = pack((m & rot(sm,j,8)).bit_count() for j in range(8))
            opts[d,m.bit_count()].append((m,deg,corr,sh))
    ct = Counter()
    witnesses = []
    cache = {}
    for ht,zt in product(triples(5),triples(7)):
        counts = dict(zip(active+Z,(2,)+ht+zt))
        if sum(v*v for v in counts.values()) != 38: continue
        if sum(counts[d] for d in (1,3,5,7))%2: continue
        if any(not opts[d,c] for d,c in counts.items()): continue
        ct['profiles'] += 1
        if zt not in cache:
            table = defaultdict(list)
            for x in product(*(opts[d,counts[d]] for d in Z)):
                table[sum(t[1] for t in x),sum(t[2] for t in x)].append(tuple(t[0] for t in x))
            cache[zt] = table
        for x in product(*(opts[d,counts[d]] for d in active)):
            if sum(t[3] for t in x) != target_short: continue
            key = target_deg-sum(t[1] for t in x),target_corr-sum(t[2] for t in x)
            for z in cache[zt].get(key,()):
                masks = dict(zip(active+Z,tuple(t[0] for t in x)+z))
                ee = [(d,i) for d in range(1,8) for i in bits(masks[d])]
                assert len(ee)==14
                ct['projected'] += 1
                degree = [int(i%8 in (0,2)) for i in range(16)]
                M = [0]*7
                def lift(k):
                    global best
                    if k == 14:
                        assert degree == [2]*16
                        ct['two-factors'] += 1
                        orb = [factor(M,D,j) for j in range(16)]
                        if any((orb[0]&S).bit_count()!=2 for S in orb[1:]): return
                        assert len(set(orb))==16
                        assert all((S&T).bit_count()==2 for S in orb for T in base_rows)
                        ct['unsigned-orbits'] += 1
                        state,p = extend_signing(*base,orb)
                        if state is not None:
                            ct['signed-orbits'] += 1
                            print("SIGNABLE EXTENSION",idx,tuple(M),flush=True)
                        else:
                            ct['certified-inconsistent'] += 1
                            witnesses.append(p.bit_count())
                            w = (p.bit_count(),idx,tuple(M),p)
                            if best is None or w < best: best = w
                        return
                    d,i = ee[k]
                    for a in ((i,i+8) if k else (i,)):
                        v = (a+d)%16
                        if degree[a]==2 or degree[v]==2: continue
                        degree[a]+=1; degree[v]+=1; M[d-1] |= 1<<a
                        lift(k+1)
                        degree[a]-=1; degree[v]-=1; M[d-1] ^= 1<<a
                lift(0)
    total.update(ct)
    print("class",idx,dict(ct),"XOR witness sizes",sorted(witnesses),flush=True)

for idx,short in enumerate(shorts,1):
    search(idx,short)
print("TOTAL",dict(total),"signed",total['signed-orbits'])
if best:
    n,idx,M,p = best
    print("Smallest recovered contradiction: equations, class (1-based), full seed masks, equation bitset (hex)")
    print(n,idx,M,hex(p))
    print("Bit i*(i-1)//2+j selects row pair (i,j), 0<=j<i. Row order: pencil 0..15,"
          " fixed step 2, short translates 0..7, full translates 0..15.")
```
