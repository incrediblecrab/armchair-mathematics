```python
from collections import Counter
from itertools import combinations
from math import comb

# Audit the small-overlap reductions independently, one hole size at a time.
# hist[r] counts nonzero shifts of overlap r, including both orientations.
def profiles(remaining, r):
    if r == 1:
        yield (remaining,)
    else:
        for c in range(remaining // r + 1):
            for rest in profiles(remaining - r*c, r-1):
                yield rest + (c,)

def layer_bound(hist, k):
    # A pair of difference s has exactly r_s placements. Each eligible
    # unordered pair inside D contributes two ordered differences.
    pairs = sum(r*hist[r] for r in range(k, 10)) // 2
    if not pairs:
        return None
    local = 10 + pairs
    for j in range(3, 10):
        if sum(hist[j:]) < k-1:
            continue
        incidences = sum(hist[r]*comb(r,j) for r in range(j,10))
        local += min(comb(9,j), incidences//(k-1),
                     pairs*comb(7,j-2)//comb(j,2))
    # The k anchor blocks all count the anchor pair and its three
    # proper subsets. All four are eligible in each block.
    return k*local - 4*(k-1)

worst = {}
nprofiles = Counter()
for exceptional_pair in (0,1):
    for h in ((0,2,4) if exceptional_pair else (0,2,4,6)):
        for counts in profiles((72-h-12*exceptional_pair)//2, 5):
            p = 2*counts[-1]
            kind = ("isolated-six,p=12" if exceptional_pair and p==12
                    else "isolated-six,p<=10" if exceptional_pair
                    else "all ordinary overlaps <=5")
            hist = [0] + [2*c for c in counts] + [2*exceptional_pair,0,0,0]
            if h:
                hist[h] += 1
            assert sum(i*c for i,c in enumerate(hist)) == 72
            nprofiles[kind] += 1
            for k in range(2,7):
                ub = layer_bound(hist,k)
                if ub is not None:
                    worst[kind,k] = max(worst.get((kind,k),0),ub)
for kind in sorted(nprofiles):
    bounds = [worst.get((kind,k)) for k in range(2,7)]
    print(kind, "integer profiles:", nprofiles[kind], "upper bounds k=2..6:", bounds)
    if kind != "isolated-six,p=12":
        assert max(b for b in bounds if b is not None) <= 512

# In the remaining low-overlap involution case the two lifts of a
# quotient block have four double fibers and two alternatives for the
# last site. Count small lifts by their projected support, not hole size.
small_lifts = sum(
    2**int(4 in support)*3**sum(i != 4 for i in support)
    for j in range(3) for support in combinations(range(5),j))
print("overlap-eight involution: small lifts / private / nonprivate bounds:",
      small_lifts, 2**8 + 2*8*2**4,
      [k*(small_lifts + (6//(k-1))*27) - (k-1)*9 for k in (2,3)])
assert small_lifts == 93

# Directly audit the exceptional profile in Z/15 without using affine
# representatives, difference-incidence bounds, or a coloring search.
n = 15
full = (1<<n)-1
audit = Counter()
for D in combinations(range(n),9):
    mask = sum(1<<x for x in D)
    blocks = [((mask<<i)|(mask>>(n-i)))&full for i in range(n)]
    if sorted((mask&b).bit_count() for b in blocks[1:]) != [5]*12+[6]*2:
        continue
    P = [full]
    for x in D:
        M = sum(1<<i for i,b in enumerate(blocks) if (b>>x)&1)
        P += [v&M for v in P]
    E = [sum(v.bit_count()>=k for v in P) for k in range(n+1)]
    ub = max(k*E[k]-(k-1)*(1<<u.bit_count())
             for u,v in enumerate(P) if (k:=v.bit_count())>=2)
    audit[ub] += 1
print("p=12 labelled shapes by direct nonprivate upper bound:",sorted(audit.items()))
assert audit == {466:240}

# Independent certificate verification using all 512 subset colors rather
# than a rank test. Include every model with a surviving seven-edge core.
certs = [
    (10, tuple(range(9)), (1,2,4,8,16,32,64,128,256,511)),
    (11, tuple(range(9)), (1,2,4,8,16,32,64,128,256,501,347)),
    (15, (0,1,3,4,6,7,9,10,12),
     (1,2,408,4,8,173,16,32,234,64,128,423,256,430,242)),
    (20, (0,1,4,5,8,9,12,13,16),
     (1,2,60,63,4,8,420,427,16,32,95,223,64,128,386,30,256,238,109,205)),
]
verified = 0
for n,D,cols in certs:
    for s in range(n):
        colors = [0]
        for x in D:
            colors += [z^cols[(x+s)%n] for z in colors]
        assert len(colors)==512 and set(colors)==set(range(512))
        verified += 1
print("Four seven-edge XOR certificates: translates verified:",verified,
      "subset XORs checked:",512*verified)
```
