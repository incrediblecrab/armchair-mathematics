```python
from itertools import combinations
from collections import Counter, defaultdict
from math import factorial

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(it):
    return sum(1 << i for i in it)

def reach(rows, x, dead):
    seen = todo = 1 << x
    while todo:
        b = todo & -todo
        add = rows[b.bit_length()-1] & ~(dead | seen)
        seen |= add
        todo = (todo ^ b) | add
    return seen

def transpose(rows):
    rev = [0]*len(rows)
    for x, row in enumerate(rows):
        for y in bits(row):
            rev[y] |= 1 << x
    return rev

path = [140,352,25,529,98,70,42,14337,1539,5380,2572,12432,10384,1376]
mixed = [262,517,97,112,4192,8272,52,15,3586,3456,2944,12298,8344,5129]
for x,y,u,v in ((2,5,11,1),(3,6,13,0)):
    for i,old,new in ((x,y,v),(u,v,y)):
        assert mixed[i] & (1<<old) and not mixed[i] & (1<<new)
        mixed[i] ^= (1<<old) | (1<<new)

def profile(rows, r):
    n = len(rows)
    full = (1<<n)-1
    rev = transpose(rows)
    high = mask(i for i,row in enumerate(rev) if row.bit_count()>3)
    heavy = [(x,y) for x,row in enumerate(rows) if row.bit_count()>3
             for y in bits(row & high)]
    deletions = [(mask(t),s) for s in range(3) for t in combinations(range(n),s)]
    groups = defaultdict(list)
    for pt in combinations(range(n),r):
        p = mask(pt)
        subs = [0]
        for x in pt:
            subs += [m|(1<<x) for m in subs]
        # Five bits of indexing space per count axis, implemented in radix 5.
        shape = {m:(m & ~high).bit_count()+5*(m & high).bit_count() for m in subs}
        missbits = {m:sum(1<<(25*i) for i in {shape[t] for t in subs if not t & ~m})
                    for m in subs}
        fixed = [row & ~p for row in rows]
        back = transpose(fixed)
        def exits(reached):
            return mask(y for y in pt if rev[y] & reached)

        # A bad rectangle consists of entry ports and exit columns with no
        # internal transfer between the two sets after s opposite deletions.
        bad = [0]*3
        for d,s in deletions:
            outputs = {1<<x:(0 if d & (1<<x) else exits(reach(fixed,x,d)))
                       for x in pt}
            union = {0:0}
            z = missbits[p]
            for a in subs[1:]:
                union[a] = union[a & (a-1)] | outputs[a & -a]
                z |= missbits[p ^ union[a]] << shape[a]
            bad[s] |= z
        bad[1] |= bad[0]
        bad[2] |= bad[1]
        bad = sum(b << (625*s) for s,b in enumerate(bad))

        # In the home block, if a retained heavy arc has no internal bypass
        # after d, record the available exit and return sets. One excursion
        # suffices if the opposite block cannot miss that rectangle for ANY
        # allowed pair of bijections or choice of the remaining deletions.
        needs = []
        for x,y in heavy:
            if p & (1<<y):
                continue
            fixed[x] ^= 1<<y
            back[y] ^= 1<<x
            endbits = (1<<x)|(1<<y)
            req = 0
            for d,s in deletions:
                if d & endbits:
                    continue
                u = reach(fixed,x,d)
                if u & (1<<y):
                    continue
                e = exits(u)
                i = reach(back,y,d) & p
                req |= 1 << (625*(2-s) + shape[e] + 25*shape[i])
            needs.append(req)
            fixed[x] ^= 1<<y
            back[y] ^= 1<<x
        groups[(p & high).bit_count()].append((pt,bad,tuple(needs)))
    return groups

for r,expected,old_expected in ((3,261072,67904),(4,8844696,4629888)):
    A,B = (profile(rows,r) for rows in (path,mixed))
    hist = Counter()
    residual = Counter()
    old = 0
    worst = None
    samples = []
    for j,left in A.items():
        w = (factorial(j)*factorial(r-j))**2
        for p,a,aa in left:
            for q,b,bb in B[j]:
                n = sum((b & z)==0 for z in aa) + sum((a & z)==0 for z in bb)
                hist[n] += w
                if 0 not in aa and 0 not in bb:
                    old += w
                if n == 0:
                    residual[j] += 1
                if worst is None or n < worst:
                    worst = n
                    samples = []
                if n == worst and len(samples)<3:
                    samples.append((p,q))
    assert sum(hist.values()) == expected and old == old_expected
    print("r",r,"universal one-excursion forced-removable histogram",sorted(hist.items()),
          "unexcluded independent completions",hist[0],
          "unexcluded port-set pairs by number of high-indegree ports",sorted(residual.items()),
          "examples attaining lower bound",worst,samples,flush=True)
```
