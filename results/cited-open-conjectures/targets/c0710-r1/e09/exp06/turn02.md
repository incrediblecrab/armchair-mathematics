```python
from collections import defaultdict
from itertools import combinations
from math import comb

# Output of the preceding full 2-descent: bit h-1 at position t-2
# certifies rank zero for X(X+dh)(X+dt).
masks = {
    1: [1,3,7,11,29,30,123,223,294,444,1997,2635,8067,11121,24509,34206,56675],
    30: [0,2,4,1,29,16,2,85,234,32,1171,3596,58,13268,28208,36994,108708],
    510: [0,1,0,0,13,40,7,32,134,668,270,2074,2308,567,256,1052,49288],
}

# Any 13-hit candidate must avoid EVERY translate of these triples,
# even outside the five-hit block: all windows through a finite projection
# had <=8 hits for d=1, and no such projection existed for d=30,510.
# Count all masks avoiding the triples, without invoking any logged exclusions.
for d, rows in masks.items():
    pairs = [(1 << (t-1)) | (1 << (t-h-1))
             for t,row in enumerate(rows,2) for h in range(1,t)
             if row >> (h-1) & 1]
    memory = (1 << 18) - 1
    can_add = {}
    # Packed generating polynomial: each coefficient is <=2^57, so base
    # 2^60 guarantees that integer addition cannot carry between degrees.
    dp = {0:1}
    witnesses = {0:0}
    def prefer(dst, state, witness):
        if state not in dst or witness.bit_count() > dst[state].bit_count():
            dst[state] = witness
    for i in range(57):
        nxt, wn = defaultdict(int), {}
        for state,poly in dp.items():
            w = witnesses[state]
            s = (state << 1) & memory
            nxt[s] += poly
            prefer(wn,s,w)
            if state not in can_add:
                can_add[state] = all(state & p != p for p in pairs)
            if can_add[state]:
                nxt[s|1] += poly << 60
                prefer(wn,s|1,w | (1 << i))
        dp,witnesses = nxt,wn
    total = sum(dp.values())
    counts = [(total >> (60*k)) & ((1 << 60)-1) for k in range(58)]
    assert counts[:3] == [1,57,comb(57,2)]
    assert counts[3] == comb(57,3) - sum(
        (57-t)*row.bit_count() for t,row in enumerate(rows,2))
    peak = max(k for k,n in enumerate(counts) if n)
    w = max(witnesses.values(),key=int.bit_count)
    I = [i for i in range(57) if w >> i & 1]
    assert len(I) == peak
    assert all(t-r>18 or not (rows[t-r-2] >> (s-r-1) & 1)
               for r,s,t in combinations(I,3))
    print("d",d,"forbidden triple shapes",len(pairs),
          "max avoiding",peak,"one maximizing mask",I,
          "counts at sizes >=10",[(k,counts[k]) for k in range(10,peak+1)],
          "13-hit masks left",counts[13],flush=True)
```
