```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import shutil

work = Path("/home/runner/work/_temp/w/ap6-glue-_y_q8_r9")
assert (work / "catalog12.txt").is_file()
C12 = [int(s, 16) for s in (work / "catalog12.txt").read_text().split()]
def pairs(n):
    return list(combinations(range(n), 2))
def restrictions(masks, n):
    ix = {e:i for i,e in enumerate(pairs(n))}
    maps = [[ix[e] for e in combinations(q, 2)] for q in combinations(range(n), n-1)]
    return sorted({sum(((m >> i) & 1) << j for j,i in enumerate(mp))
                   for m in masks for mp in maps})

# These subcatalogues are only witness-search seeds, not exhaustive catalogues.
C11 = restrictions(C12, 12)
C10 = restrictions(C11, 11)
for n, cat in ((11,C11),(10,C10)):
    (work / f"seed{n}.txt").write_text("".join(f"{m:x}\n" for m in cat))
print("ordered deletion seeds", {12:len(C12), 11:len(C11), 10:len(C10)})
print("compiler", shutil.which("g++") or shutil.which("clang++"))

def roots(cat, n, c):
    ix = {e:i for i,e in enumerate(pairs(n))}
    for m in cat:
        adj = [0]*n
        for (i,j),k in ix.items():
            if (m >> k) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        for r,cm in enumerate(adj):
            if cm.bit_count() != c:
                continue
            common = [i for i in range(n) if (cm>>i)&1]
            private = [i for i in range(n) if i != r and not ((cm>>i)&1)]
            assert all(not ((adj[i] >> j)&1) for i,j in combinations(common,2))
            pe = [(i,j) for i,j in combinations(private,2) if (adj[i]>>j)&1]
            yield m,r,common,private,pe

# For p=0 there are just two disjoint private sets outside C and the
# anchors. Every still-possible red K4 must be a red edge of each private
# set with all four crossing edges red. All other K4s already have a
# blue edge by the two neighbourhood masks or by an anchor's blue star.
# Start with the compatible 12+11 pairs, c=5. Estimate the exact number
# of order leaves before AP pruning, without visiting those leaves.
from math import comb, prod
def gap_profile(common,n):
    a = [-1,*common,n]
    return tuple(v-u-1 for u,v in zip(a,a[1:]))

profiles = {}
for n,cat in ((12,C12),(11,C11),(10,C10)):
    for c in ({12:(4,5),11:(3,4,5),10:(3,4,5)}[n]):
        freq = Counter()
        red_private = Counter()
        for m,r,common,private,pe in roots(cat,n,c):
            freq[gap_profile(common,n)] += 1
            red_private[len(pe)] += 1
        profiles[n,c] = freq
        print("n,c",n,c,"rooted",sum(freq.values()),"gap profiles",len(freq),
              "private red-edge histogram",sorted(red_private.items()),flush=True)
for n1,n2,c in ((12,11,5),(12,10,4),(11,11,4),(11,10,3)):
    f,g = profiles[n1,c],profiles[n2,c]
    raw = sum(v*w*prod(comb(i+j,i) for i,j in zip(a,b))
              for a,v in f.items() for b,w in g.items())
    print("p=0 seed branch",n1,n2,c,"pairs",sum(f.values())*sum(g.values()),
          "order leaves",raw,flush=True)
```
