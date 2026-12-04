```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import numpy as np

def local(v, letters):
    outcomes = set()
    for flags in product(range(2), repeat=len(letters)):
        s = sum(x*p for x,(p,q) in zip(flags,letters)) % 3
        z = sum(x*q for x,(p,q) in zip(flags,letters)) % 3
        outcomes.add((s, sum(flags), z))
    return v, tuple(tuple(sorted((d,z) for a,d,z in outcomes if a == s)) for s in range(3))

def run(name, descriptions):
    r, T, B, W = 7, 15, 16, 20
    blocks = [local(v, letters) for v,letters,label in descriptions]
    @lru_cache(None)
    def half(ids, right, t):
        if not ids:
            return np.array([[1 << (B if right else 0), 0, 0]], dtype=np.uint32)
        old = half(ids[:-1],right,t)
        v, opts = blocks[ids[-1]]
        new = np.zeros((3,len(old),3), dtype=np.uint32)
        for h in range(3):
            for d,z in opts[(-h-t*v)%3]:
                for a in range(3):
                    x = old[:,(a-z)%3]
                    new[h,:,a] |= (x >> d) if right else (x << d)
        return new.reshape(-1,3)
    @lru_cache(None)
    def packed(ids, right):
        allh, empty = [], []
        for t in range(3):
            p = half(ids,right,t).astype(np.uint64)
            order = [(t-a)%3 if right else a for a in range(3)]
            x = p[:,order[0]] | (p[:,order[1]] << W) | (p[:,order[2]] << (2*W))
            allh.append(x)
            empty.append(int(x[0]))
        return allh, empty

    total = unmarked_free = bad = 0
    worst = 3**r
    sample = None
    for ids in combinations_with_replacement(range(len(blocks)),r):
        total += 1
        L,l0 = packed(ids[:3],False)
        R,r0 = packed(ids[3:],True)
        if any((l << (B-T)) & q for l,q in zip(l0,r0)):
            continue
        unmarked_free += 1
        found = np.zeros((27,81), dtype=bool)
        for p,q in zip(L,R):
            found |= np.bitwise_and.outer(p << (B-T+1),q) != 0
            if found.all():
                break
        reached = int(found.sum())
        worst = min(worst,reached)
        bad += found.size - reached
        if reached < found.size and sample is None:
            i,j = map(int,np.argwhere(~found)[0])
            mark = [i//3**a%3 for a in range(3)] + [j//3**a%3 for a in range(4)]
            sample = ([descriptions[k][2] for k in ids],mark)
            print("CANDIDATE",name,sample,flush=True)
    print(name, "histograms",total,"unmarked N15=0",unmarked_free,
          "minimum marked-layer coverage among survivors",worst,"of",3**r,
          "missing (histogram,mark) pairs",bad,flush=True)
    packed.cache_clear()
    half.cache_clear()

run("two twists (v_i,alpha_i,beta_i)",[
    (v, [(1,0)]*2+[(-1,a),(-1,b)], (v,a,b))
    for v in range(3) for a,b in combinations_with_replacement(range(3),2)
])
run("variable signs, four/site (#positive,#negative,#twisted)",[
    (1, [(1,0)]*a+[(-1,0)]*b+[(-1,1)]*(4-a-b),(a,b,4-a-b))
    for a in range(5) for b in range(5-a)
])
```
