```python
from itertools import product, permutations
from collections import Counter, defaultdict
import numpy as np

def canon(row):
    return min(tuple(sorted(x ^ a for x in row)) for a in row)

def orbit(rows):
    out = set()
    for a,b,c in permutations(range(1,8),3):
        if c == a ^ b:
            continue
        L = [0,a,b,a^b,c,a^c,b^c,a^b^c]
        out.add(tuple(sorted((canon(tuple(L[x] for x in r)) for r in rows),
                             key=lambda r:(len(r),r))))
    return out

# X=2Y, 0<=Y<=3. At lambda=0 the right origin can be subtracted
# independently in each row. Write each remaining label mod 4 as p+2w.
# The automorphism I+2L over Z/4 can set w=0 on three independent p's.
def check(rows):
    used = {0}
    coords = {}
    free = []
    pivots = []
    for i,r in enumerate(rows):
        for j,p in enumerate(r):
            if p not in used:
                pivots.append((i,j))
                used |= {x ^ p for x in used}
            elif p:
                coords[i,j] = len(free)
                free.append((i,j))
    assert len(used)==8 and len(free)==6
    rowplans = []
    for i,r in enumerate(rows):
        bank = defaultdict(list)
        for y in product(range(4), repeat=len(r)):
            n = sum(y)
            if n%4:
                continue
            v = tuple(sum(h*((p>>d)&1) for h,p in zip(y,r))%4 for d in range(3))
            mask = sum((h&1)<<coords[i,j] for j,h in enumerate(y) if (i,j) in coords)
            bank[n].append((v,mask,y))
        rowplans.append(bank)

    # For each mask m, list exactly the attainable divided carries.
    # A profile with this (m,c) survives iff XOR_{j in m} w_j = c.
    C = [0]*64
    counts = Counter()
    reps = {}
    for n in product(*(bank.keys() for bank in rowplans)):
        if sum(n)!=28:
            continue
        for parts in product(*(bank[k] for bank,k in zip(rowplans,n))):
            v = tuple(sum(s[0][d] for s in parts)%4 for d in range(3))
            if any(h&1 for h in v):
                continue
            m = 0
            for _,u,_ in parts:
                m ^= u
            c = sum((h//2)<<d for d,h in enumerate(v))
            C[m] |= 1<<c
            counts[m,c] += 1
            reps.setdefault((m,c),tuple(s[2] for s in parts))
    num = 8**6
    idx = np.arange(num,dtype=np.uint32)
    ws = [((idx>>(3*j))&7).astype(np.uint8) for j in range(6)]
    hits = np.zeros(num,dtype=np.int32)
    for m,cs in enumerate(C):
        if not cs:
            continue
        z = np.zeros(num,dtype=np.uint8)
        for j,w in enumerate(ws):
            if (m>>j)&1:
                z ^= w
        hits += np.asarray([counts[m,c] for c in range(8)],dtype=np.int32)[z]
    gaps = np.flatnonzero(hits==0)
    print("rows:",rows,"GL-orbit size:",len(orbit(rows)),"pivots/free:",pivots,free)
    print("number of feasible (mask,carry) pairs:",len(counts),
          "carry-count histogram across masks:",sorted(Counter(v.bit_count() for v in C).items()))
    print("even zero-sum profiles per normalized lift: min/max",int(hits.min()),int(hits.max()),
          "; failures among",num,":",len(gaps),
          "; first failing lifts:",[[int(w[k]) for w in ws] for k in gaps[:5]])
    hard = int(hits.argmin())
    print("hardest free w:",[int(w[hard]) for w in ws])
    if hits[hard]:
        for (m,c),ys in reps.items():
            val = 0
            for j,w in enumerate(ws):
                if (m>>j)&1:
                    val ^= int(w[hard])
            if val!=c:
                continue
            X = [tuple(2*y for y in rr) for rr in ys]
            v = [0]*3
            for i,(r,xx) in enumerate(zip(rows,X)):
                for j,(p,x) in enumerate(zip(r,xx)):
                    w = int(ws[coords[i,j]][hard]) if (i,j) in coords else 0
                    for d in range(3):
                        v[d] += x*(((p>>d)&1)+2*((w>>d)&1))
            assert sum(map(sum,X))==56 and all(sum(xx)%8==0 for xx in X) and not any(h%8 for h in v)
            print("one hardest-lift X:",X,"right integer sums:",v)
            break

check(((0,1),(0,2),(0,1,4),(0,1,4),(0,1,4,5)))
check(((0,1),(0,2,4),(0,2,4),(0,2,4),(0,2,4)))
```
