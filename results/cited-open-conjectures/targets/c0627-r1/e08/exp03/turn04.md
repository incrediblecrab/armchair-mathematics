```python
from itertools import product, combinations, combinations_with_replacement, permutations
from functools import lru_cache, reduce
from operator import xor
from collections import Counter
import numpy as np

def canon(S):
    return min(tuple(sorted(x ^ u for x in S)) for u in S)

def orbit(rows):
    out = set()
    for a,b,c in permutations(range(1,8),3):
        if c != a^b:
            L = [0,a,b,a^b,c,a^c,b^c,a^b^c]
            out.add(tuple(sorted((canon(tuple(L[x] for x in r)) for r in rows),
                                 key=lambda r:(len(r),r))))
    return out

types = {d: sorted({canon(S) for S in combinations(range(8),d)}) for d in (2,3,4)}
bits = [[i for i in range(8) if (s>>i)&1] for s in range(256)]
P = np.array([[sum(1<<z for z in {x^y for x in u for y in v}) for v in bits]
              for u in bits],dtype=np.uint8)

def subs(S,j):
    return sum(1<<z for z in {reduce(xor,c,0) for c in combinations(S,j)})

def plan_bank(rows):
    shape = tuple(map(len,rows))
    groups = sorted(Counter(shape).items())
    frames = np.asarray([sum(parts,()) for parts in product(*(
        combinations_with_replacement(range(len(types[d])),k) for d,k in groups
    ))],dtype=np.int16)
    tables = [np.array([[subs(S,j) for S in types[d]] for j in range(d+1)],
                       dtype=np.uint8)[:,f] for d,f in zip(shape,frames.T)]
    @lru_cache(None)
    def sums(js):
        s = 1
        for T,j in zip(tables,js):
            if j:
                s = P[s,T[j]]
        return s

    span = np.ones(len(frames),dtype=np.uint8)
    for T in tables:
        for _ in range(3):
            span = P[span,T[1]]
    plans = []
    for z in product(*([(b,c) for b in range(d+1) for c in range(d+1)
                         if (b+2*c)%4==0] for d in shape)):
        b,c = zip(*z)
        if sum(b)+2*sum(c)!=28:
            continue
        # X=2B+4C with each row length zero mod 8.
        ok = ((sums(b)&1)!=0) & (sums(c)==span)
        cover = int.from_bytes(np.packbits(ok,bitorder="little").tobytes(),"little")
        if cover:
            plans.append((cover,b,c))
    left = (1<<len(frames))-1
    bank = []
    while True:
        cover,b,c = max(plans,key=lambda p:(left&p[0]).bit_count())
        n = (left&cover).bit_count()
        if not n:
            break
        bank.append((b,c,n))
        left &= ~cover
    exceptional = {tuple(types[d][j] for d,j in zip(shape,f))
                   for i,f in enumerate(frames) if (left>>i)&1}
    assert exceptional == orbit(rows)
    print("shape",shape,"parity frames",len(frames),
          "productive (B row sizes, C row sizes, newly certified):",bank,
          "left = verified GL orbit of size",len(exceptional),flush=True)

def compact_lift_certificate(rows):
    span = {0}
    free = {}
    for i,r in enumerate(rows):
        for j,p in enumerate(r):
            if p not in span:
                span |= {z^p for z in span}
            elif p:
                free[i,j] = len(free)
    assert len(span)==8 and len(free)==6
    # Finite DP for X=2Y. State = (sum Y, free-label odd mask, right sum
    # using the untwisted binary representatives mod 4).
    add4 = [[sum(((((s>>(2*d))&3)+((t>>(2*d))&3))&3)<<(2*d)
                 for d in range(3)) for t in range(64)] for s in range(64)]
    states = {(0,0,0)}
    for i,r in enumerate(rows):
        local = set()
        for ys in product(range(4),repeat=len(r)):
            n = sum(ys)
            if n%4:
                continue
            m = sum((y&1)<<free[i,j] for j,y in enumerate(ys) if (i,j) in free)
            s = sum((sum(y*((p>>d)&1) for p,y in zip(r,ys))%4)<<(2*d)
                    for d in range(3))
            local.add((n,m,s))
        states = {(N+n,M^m,add4[S][s]) for N,M,S in states
                  for n,m,s in local if N+n<=28}
    C = [0]*64
    for N,m,s in states:
        if N==28 and not (s&0b010101):
            c = sum(((s>>(2*d+1))&1)<<d for d in range(3))
            C[m] |= 1<<c
    print("exceptional representative",rows,"free labels (bit order):",tuple(free))
    universal = [m for m,h in enumerate(C) if h==255]
    if universal:
        print("single universal mask",universal[0],"; carries",bits[C[universal[0]]])
        return
    missing = {m:bits[255^h][0] for m,h in enumerate(C) if h.bit_count()==7}
    for a,b in combinations(sorted(missing),2):
        c = a^b
        if c in missing and missing[a]^missing[b]!=missing[c]:
            print("three masks and their unique missing carries:",
                  [(m,missing[m]) for m in (a,b,c)],
                  "; masks xor to zero, missing carries xor to",
                  missing[a]^missing[b]^missing[c])
            return
    print("no three-mask certificate; carry histogram",
          sorted(Counter(h.bit_count() for h in C).items()))

for R in [((0,1),(0,2),(0,1,4),(0,1,4),(0,1,4,5)),
          ((0,1),(0,2,4),(0,2,4),(0,2,4),(0,2,4))]:
    plan_bank(R)
    compact_lift_certificate(R)
```
