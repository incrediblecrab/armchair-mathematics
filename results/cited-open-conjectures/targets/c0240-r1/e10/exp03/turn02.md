```python
from collections import Counter
from itertools import combinations
from heapq import heappush, heapreplace
from time import monotonic

lo, hi = 25, 60
start = monotonic()
bases = {n: [] for n in range(lo, hi+1)}
for g in range(1025, 2048, 2):
    v = [1]
    for _ in range(hi):
        t = v[-1] << 1
        v.append(t ^ g if t & 1024 else t)
    for n in bases:
        if v[n] == 1:
            bases[n].append((g, v))

def independent(D, v):
    piv = [0]*10
    for x in D:
        t = v[x]
        while t:
            i = t.bit_length()-1
            if not piv[i]:
                piv[i] = t
                break
            t ^= piv[i]
        else:
            return False
    return True

# S[m] is a 1024-bit indicator of the local subsets of the ten-bit mask m.
S = [1]
for m in range(1, 1024):
    b = m & -m
    z = S[m ^ b]
    S.append(z | (z << b))

def overlaps(n, D, p):
    M = [0]*p
    for i, x in enumerate(D):
        b = 1 << i
        for y in D:
            M[(x-y) % p] |= b
    assert M[0] == 1023
    return M

def eligible(M):
    one = two = three = 0
    for m in M[1:]:
        s = S[m]
        three |= two & s
        two |= one & s
        one |= s
    return two, two & ~three

def covers(M, elig, exact):
    # The strongest anchor for the triple 0,h,k is its full intersection.
    # It realizes the triple iff that intersection has exactly three hosts.
    p = len(M)
    e = elig.bit_count()
    pair = [(elig & S[m]).bit_count() for m in M]
    for h in range(1, p):
        for k in range(h+1, p):
            if (h,k) > min((k-h,p-h), (p-k,p+h-k)):
                continue
            I = M[h] & M[k]
            if not (exact >> I & 1):
                continue
            pool = 3*e - pair[h] - pair[k] - pair[k-h] + (1 << I.bit_count())
            yield pool, h, k, I

def save(heap, item, limit):
    if len(heap) < limit:
        heappush(heap,item)
    elif item > heap[0]:
        heapreplace(heap,item)

stats = Counter()
top = []
samples = []
oversized_by_n = Counter()
binary_example = None
for n in range(lo, hi+1):
    local = Counter()
    best_cheap = None
    t = n-10
    for alt in (False, True):
        L = (3,2,3,2) if alt else (3,3,2,2)
        for a in range(1,t-2):
            for b in range(1,t-a-1):
                for c in range(1,t-a-b):
                    d = t-a-b-c
                    if alt and (a,b) > (c,d):
                        continue
                    p = n//2 if alt and (a,b) == (c,d) else n
                    gaps = (a,b,c,d)
                    starts = (0, L[0]+a, sum(L[:2])+a+b, sum(L[:3])+a+b+c)
                    D = tuple(x+i for x,l in zip(starts,L) for i in range(l))
                    local["targets"] += 1
                    local["periodic"] += int(p != n)
                    g = next((g for g,v in bases[n] if independent(D,v)), None)
                    if g is not None:
                        local["binary"] += 1
                        if binary_example is None:
                            binary_example = n,D,g
                        continue
                    M = overlaps(n,D,p)
                    el, ex = eligible(M)
                    E = el.bit_count()
                    if 3*E <= 1024:
                        local["three_times_E"] += 1
                        record = (E, D, p)
                        if best_cheap is None or record > best_cheap:
                            best_cheap = record
                        continue
                    local["targets_needing_triples"] += 1
                    overs = False
                    for sz,h,k,I in covers(M,el,ex):
                        local["large_target_triple_orbits"] += 1
                        anc = tuple(x for i,x in enumerate(D) if I >> i & 1)
                        save(top,(sz,n,D,(0,h,k),anc,E),12)
                        if sz > 1024:
                            local["oversized_triple_orbits"] += 1
                            oversized_by_n[n] += 1
                            overs = True
                    local["targets_with_oversized_triple"] += int(overs)
    if best_cheap is not None:
        E,D,p = best_cheap
        M = overlaps(n,D,p)
        el,ex = eligible(M)
        rec = max(covers(M,el,ex),default=None)
        if rec is not None:
            sz,h,k,I = rec
            anc = tuple(x for i,x in enumerate(D) if I >> i & 1)
            save(samples,(sz,n,D,(0,h,k),anc,E),6)
    assert local["targets"] == local["binary"]+local["three_times_E"]+local["targets_needing_triples"]
    stats.update(local)
    if n in (30,40,50,60):
        print("through n",n,dict(stats),"seconds",round(monotonic()-start,1),flush=True)

print("cyclic binary example (n,D,degree-10 polynomial bitmask)",binary_example)
print("oversized triple orbits by modulus",sorted(oversized_by_n.items()))
print("largest filtered pools on unscreened targets with 3E>1024; rows=(size,n,D,shifts,anchor,E)")
for row in sorted(top,reverse=True):
    print(row)
print("stress-test examples from targets already excluded by 3E, same row format")
for row in sorted(samples,reverse=True):
    print(row)
```
