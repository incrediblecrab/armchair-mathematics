```python
from collections import Counter
from itertools import combinations
from time import monotonic

examples = {
    "matched": ((14,6,8,13,0,7,11,10,9,3,2,1,5,12,15,4),
                (11,9,6,5,3,12,0,14,13,4,1,8,7,2,15,10)),
    "crossed": ((14,7,3,8,0,2,1,5,10,4,6,12,9,11,15,13),
                (5,11,9,12,3,13,10,14,0,8,4,7,2,6,15,1))}
u, v = 14, 15

def sh(i,t):
    return i if i >= 14 else 7*(i//7)+(i+t)%7

def orbit(f):
    ans = []
    for t in range(7):
        g = tuple(sh(f[sh(i,-t)],t) for i in range(16))
        ans.extend((g,tuple(g.index(i) for i in range(16))))
    return ans

def internal(r,h,i):
    d = (1,2,3,1,2,3,0,1,2,3,4,5,6)[r]
    a = 7*int(3 <= r < 6)+i
    b = 7*int(r >= 3)+(i+d)%7
    return (b,a) if h else (a,b)

def masks(m):
    while m:
        z = m & -m
        yield z
        m -= z

def enumerate_y(x):
    # Every directed internal orbit occurs exactly once across X,Y.
    # Therefore fixing the *permutation* X fixes all 13 directed slots of Y.
    # The sum of head-index minus tail-index in X and Y also fixes Y(v).
    occupied = {}
    slots = []
    for r in range(13):
        for h in range(2):
            for i in range(7):
                a,b = internal(r,h,i)
                if x[a] == b:
                    assert (r,h) not in occupied
                    occupied[r,h] = i
            if (r,h) not in occupied:
                slots.append((r,h))
    assert len(slots) == 13
    fixed = [(u,v),(7,u),(v,(7 if x[v]<7 else 0)+(-x[v])%7)]
    private = {r for r,h in slots if (r,1-h) not in occupied}
    assert len(private) == 3
    shared = set(range(13)) - private - {r for r in range(13)
                                         if (r,0) in occupied and (r,1) in occupied}
    assert len(shared) == 7

    # Exact-cover columns: 13 slots, 13 tails, 13 heads, 7 offsets.
    tails = [a for a in range(16) if a not in dict(fixed)]
    heads = [b for b in range(16) if b not in dict((b,a) for a,b in fixed)]
    cols = [0]*46
    records, covers = [], []
    for s,(r,h) in enumerate(slots):
        for i in range(7):
            a,b = internal(r,h,i)
            if a not in tails or b not in heads:
                continue
            c = (1<<s)|(1<<(13+tails.index(a)))|(1<<(26+heads.index(b)))
            if r in shared:
                c |= 1<<(39+(occupied[r,1-h]-i)%7)
            p = len(records)
            records.append((a,b,r,h,i))
            covers.append(c)
            for cb in masks(c):
                cols[cb.bit_length()-1] |= 1<<p
    ban = []
    for c in covers:
        d = 0
        for cb in masks(c):
            d |= cols[cb.bit_length()-1]
        ban.append(d)

    nodes = 0
    answers = []
    firstphase = {}
    def dfs(av,miss,sel,gaps):
        nonlocal nodes
        nodes += 1
        if not miss:
            assert gaps == 14
            f = dict(fixed)
            f.update(records[b.bit_length()-1][:2] for b in masks(sel))
            answers.append(tuple(f[i] for i in range(16)))
            return
        best,n = 0,1000
        for b in masks(miss):
            z = cols[b.bit_length()-1] & av
            size = z.bit_count()
            if size < n:
                best,n = z,size
                if size <= 1:
                    break
        for b in masks(best):
            p = b.bit_length()-1
            a,j,r,h,i = records[p]
            args = (av & ~ban[p], miss & ~covers[p], sel | b)
            if r not in private:
                dfs(*args,gaps)
            elif r not in firstphase:
                firstphase[r] = i
                dfs(*args,gaps)
                del firstphase[r]
            else:
                d = (firstphase[r]-i)%7
                d = min(d,7-d)
                if d and not gaps & (1<<d):
                    dfs(*args,gaps|(1<<d))
    dfs((1<<len(records))-1,(1<<46)-1,0,0)
    return answers,nodes

def verify_family(F):
    assert len(set(F)) == len(F)
    assert all(f[i]!=i and f[f[i]]!=i for f in F for i in range(16))
    for (i,f),(j,g) in combinations(enumerate(F),2):
        assert sum(a==b for a,b in zip(f,g)) == int((i^1)!=j)

for name,(x,known_y) in examples.items():
    t = monotonic()
    ys,nodes = enumerate_y(x)
    assert known_y in ys and len(ys) == len(set(ys))
    ox = orbit(x)
    # Check every Y by comparing each seed to all relevant translates and
    # inverses; simultaneous translation and inversion preserve agreement.
    verify_family(ox)
    cycles = Counter()
    for y in ys:
        oy = orbit(y)
        assert all(y[i]!=i and y[y[i]]!=i for i in range(16))
        assert all(sum(a==b for a,b in zip(y,g))==1 for g in ox+oy[2:])
        seen,lens = set(),[]
        for i in range(16):
            if i not in seen:
                j,n = i,0
                while j not in seen:
                    seen.add(j)
                    n += 1
                    j = y[j]
                lens.append(n)
        cycles[tuple(sorted(lens))] += 1
    print(name,"fixed X",x,"all normalized compatible Y:",len(ys),
          "search nodes:",nodes,"cycle types:",dict(sorted(cycles.items())),
          "seconds:",round(monotonic()-t,2),flush=True)
```
