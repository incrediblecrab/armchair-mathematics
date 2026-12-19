```python
from itertools import product
from collections import defaultdict
from functools import lru_cache
import numpy as np

# First test the (a,b)=(0,0) profile. A core that passes this filter
# already has a witness, independently of both crossing terms.
T = 15
MASK = (1 << (T + 1)) - 1

@lru_cache(None)
def sumset(x, y):
    z = 0
    while x:
        b = x & -x
        z |= y << (b.bit_length() - 1)
        x -= b
    return z & MASK

def local(d):
    n = 3**d
    pts = list(product(range(3), repeat=d))
    ix = {v:i for i,v in enumerate(pts)}
    add = [[ix[tuple((x+y)%3 for x,y in zip(p,q))] for q in pts] for p in pts]
    neg = [ix[tuple(-x%3 for x in p)] for p in pts]
    sub = [[add[x][neg[g]] for x in range(n)] for g in range(n)]

    # All linear automorphisms, without translations: translations could
    # change the attainable sums for lengths not divisible by three.
    perms = []
    for basis in product(range(1,n), repeat=d):
        images = [0]
        for g in basis:
            if g in images:
                break
            images += [add[x][h] for h in (g,add[g][g]) for x in images]
        else:
            # images uses the first basis coefficient as the fastest digit.
            perms.append(images)
    bits = np.left_shift(np.uint32(1), np.array(perms, dtype=np.uint32))
    assert len(perms) == {1:2, 2:48, 3:11232}[d]
    def vertices(m):
        return [i for i in range(n) if m >> i & 1]
    def extend(dp,g):
        return tuple(v | ((dp[u]<<1) & MASK) for v,u in zip(dp,sub[g]))

    profiles = defaultdict(lambda: defaultdict(int))
    capstats = []
    max_no36 = 0
    reps = {0}
    while reps:
        nxt = set()
        support_count = 0
        for support in reps:
            vs = vertices(support)
            im = np.zeros(len(perms),dtype=np.uint32)
            forbidden = support
            dp = (1,) + (0,)*(n-1)
            for j,g in enumerate(vs):
                im |= bits[:,g]
                dp = extend(dp,g)
                for h in vs[:j]:
                    forbidden |= 1 << neg[add[g][h]]
            orbit = len(perms) // int(np.count_nonzero(im == support))
            support_count += orbit
            for g in range(n):
                if not (forbidden >> g & 1):
                    nxt.add(int(np.min(im | bits[:,g])))

            # Every triple-free multiset has cap support and multiplicities
            # 1 or 2. Enumerate all choices of doubled points on this support.
            def visit(j, length, tab):
                nonlocal max_no36
                if j == len(vs):
                    m = tab[0]
                    profiles[length][m] += orbit
                    if not (m & ((1<<3)|(1<<6))):
                        max_no36 = max(max_no36,length)
                    return
                visit(j+1,length,tab)
                visit(j+1,length+1,extend(tab,vs[j]))
            visit(0,len(vs),dp)
        capstats.append((len(reps),support_count))
        reps = nxt
    print("rank",d,"(GL orbits,labeled cap supports) by size:",capstats,
          "max length missing both 3 and 6:",max_no36,flush=True)
    return {l:dict(t) for l,t in profiles.items()},max_no36

tables = {}
limits = {}
for d in (1,2,3):
    tables[d],limits[d] = local(d)

for ranks in ((2,2,2,1),(3,2,2)):
    # If ANY 3-zero exists, removing it leaves at least 24 local terms.
    # By the enumerated local bounds this forces a disjoint 3- or 6-zero.
    # The two blocks then realize every multiple of 3 up to c*3 (c=2 or 3).
    # While c<5, >=17 terms remain; D(C3^8)=17 applied to (g,1)
    # supplies a block of length 3j, 1<=j<=5. If j>=5-c we finish;
    # otherwise j<=c+1 and the attainable interval extends to c+j.
    lim = sum(limits[d] for d in ranks)
    assert lim < 24
    print("split",ranks,"maximum remaining locals without 3 or 6:",lim)
    totals = [0,0,0,0]
    examples = []
    def join(i, length, m, weight, key):
        if i == len(ranks):
            assert length == 27
            totals[0] += 1
            totals[1] += weight
            if not (m >> T & 1):
                totals[2] += 1
                totals[3] += weight
                if len(examples)<12:
                    examples.append([(l,hex(a)) for l,a in key])
            return
        d = ranks[i]
        rem_max = sum(max(tables[e]) for e in ranks[i+1:])
        for l,rows in tables[d].items():
            if length+l > 27 or length+l+rem_max < 27:
                continue
            for a,w in rows.items():
                join(i+1,length+l,sumset(m,a),weight*w,key+[(l,a)])
    join(0,0,1,1,[])
    print("split",ranks,"(profile tuples, labeled local-multiset tuples,"
          " surviving profile tuples, surviving labeled tuples):",totals)
    print("examples surviving the no-crossing filter:",examples,flush=True)
```
