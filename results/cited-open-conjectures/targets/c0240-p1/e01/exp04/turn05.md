```python
from collections import Counter
from itertools import combinations
from math import gcd

# Coset-reduced affine representatives whose anchor pool exceeded 2^d.
cases = {
    6: {7: "012345", 8: "012345 012346", 9: "012345 012346",
        10: "012345 012356 012456 012357 023457"},
    7: {8: "0123456", 9: "0123456", 10: "0123456 0123567 0123468",
        11: "0123456 0123457 0123467 0123458",
        12: "0123456 0123567 0123678 012468a"}
}

def powers(p, d, n):
    # Column i represents x^i modulo the monic binary polynomial p.
    v, cols = 1, []
    for _ in range(n):
        cols.append(v)
        v <<= 1
        if v >> d:
            v ^= p
    return cols

def independent(cols, block, d):
    pivots = [0]*d
    for i in block:
        x = cols[i]
        while x:
            j = x.bit_length()-1
            if not pivots[j]:
                pivots[j] = x
                break
            x ^= pivots[j]
        else:
            return False
    return True

def simple_certs(n, D, d, swap):
    units = [u for u in range(1,n) if gcd(u,n) == 1]
    blocks = [tuple((i+t) % n for i in D) for t in range(n)]
    found = {}
    for p in range((1 << d)+1, 2 << d, 2):
        word = powers(p,d,n)
        for i,j in (combinations(range(n),2) if swap else [(0,0)]):
            word[i],word[j] = word[j],word[i]
            for u in units:
                cols = [word[u*k % n] for k in range(n)]
                if all(independent(cols,b,d) for b in blocks):
                    found[p] = (u,i,j,cols)
                    break
            word[i],word[j] = word[j],word[i]
            if p in found:
                break
    return found

def exact_check(n,D,cols,d):
    blocks = {sum(1 << ((i+t) % n) for i in D) for t in range(n)}
    placements = {}
    for t,b in enumerate(sorted(blocks)):
        h = b
        while True:
            placements[h] = placements.get(h,0) | (1 << t)
            if not h:
                break
            h = (h-1) & b
    colors = [0]
    for v in cols:
        colors += [c^v for c in colors]
    assert len(set(colors)) == 1 << d
    pairs = 0
    for x,y in combinations(placements,2):
        if placements[x] & placements[y]:
            assert colors[x] != colors[y]
            pairs += 1
    return pairs

total = Counter()
for d,by_n in cases.items():
    certs = {}
    for n,strings in by_n.items():
        for s in strings.split():
            D = tuple(int(c,16) for c in s)
            assert len(D) == d
            C = simple_certs(n,D,d,False)
            if not C:
                C = simple_certs(n,D,d,True)
            if C:
                certs[n,s] = C
            else:
                print("requires previous general column certificate:",n,s,flush=True)
                total[d,"general"] += 1
    while certs:
        freq = Counter(p for C in certs.values() for p in C)
        p = min(freq, key=lambda p:(-freq[p],p))
        group = []
        for (n,s),C in list(certs.items()):
            if p not in C:
                continue
            u,i,j,cols = C[p]
            pairs = exact_check(n,tuple(int(c,16) for c in s),cols,d)
            total[d,"verified classes"] += 1
            total[d,"compatible distinct pairs"] += pairs
            total[d,"using a swap"] += (i != j)
            group.append((n,s,u,(i,j) if i!=j else None))
            del certs[n,s]
        print("degree",d,"polynomial",hex(p),"(n,D,multiplier,swap):",group,flush=True)
print("independent direct pair checks:",dict(total))
```
