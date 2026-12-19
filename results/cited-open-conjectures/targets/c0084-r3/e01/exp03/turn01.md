```python
from itertools import combinations, product
from collections import Counter

def search(n):
    k = 2*n + 1
    bar = lambda i: k-i
    mag = lambda i: min(i, k-i)
    signed = lambda v: tuple(i if i <= n else i-k for i in v)
    le = lambda v,w: all(i <= j for i,j in zip(v,w))
    magnitudes = range(1, n+1)
    bases = list(combinations(magnitudes, 4))
    sets = [tuple(sorted(i if not s else bar(i) for i,s in zip(b,sg)))
            for b in bases for sg in product(range(2), repeat=4)]
    index = {v:i for i,v in enumerate(sets)}
    bit = [1 << i for i in range(len(sets))]

    def lift(v):
        used = set(map(mag,v))
        return v[::-1] + tuple(bar(i) for i in magnitudes if i not in used)

    def length(x):
        return (sum(i > n for i in x)
                + sum((a > b) + (a > bar(b)) for a,b in combinations(x,2)))

    def images(x):
        # Right reflections enumerate the same literal images as left
        # reflections: x*r = (x*r*x^{-1})*x.
        for j in range(n):
            y = list(x)
            y[j] = bar(y[j])
            yield tuple(y)
        for i,j in combinations(range(n),2):
            for neg in (False,True):
                y = list(x)
                a,b = x[j],x[i]
                y[i],y[j] = (bar(a),bar(b)) if neg else (a,b)
                yield tuple(y)

    equal = [[0]*k for _ in range(4)]
    adj = []
    for z,v in enumerate(sets):
        for j,i in enumerate(v):
            equal[j][i] |= bit[z]
        used = set(map(mag,v))
        unused = [r for r in range(1,k) if mag(r) not in used]
        def vertex(seq):
            return bit[index[tuple(sorted(seq))]]
        edges = 0
        for j in range(4):
            rest = v[:j] + v[j+1:]
            for r in unused + [bar(v[j])]:
                edges |= vertex(rest+(r,))
        for i,j in combinations(range(4),2):
            edges |= vertex(bar(r) if t in (i,j) else r for t,r in enumerate(v))
        assert edges.bit_count() == 8*(n-4)+10
        adj.append(edges)
    lo = [r.copy() for r in equal]
    hi = [r.copy() for r in equal]
    for j in range(4):
        for r in range(1,k):
            lo[j][r] |= lo[j][r-1]
        for r in range(k-2,0,-1):
            hi[j][r] |= hi[j][r+1]
    def mask(table,v):
        return table[0][v[0]] & table[1][v[1]] & table[2][v[2]] & table[3][v[3]]

    rows = []
    for p,h,a,b in bases:
        A,C = (p,a,b,bar(h)), (p,b,bar(a),bar(h))
        x = lift(A)
        local = []
        for y in images(x):
            v = tuple(sorted(y[:4]))
            if v != A and le(A,v) and y == lift(v):
                local.append(index[v])
        assert len(set(local)) == len(local)
        assert length(lift(C))-length(x) == 2*(n-a)
        assert index[C] not in local
        rows.append((index[A],index[C],mask(hi,A),local))

    const = 6+(n-4)**2
    counts, hidden_hist = Counter(), Counter()
    best = None
    for u,U in enumerate(sets):
        below = mask(lo,U)
        D = (adj[u] & below).bit_count()
        assert D+const == length(lift(U))
        cache = {}
        def q(i):
            if i not in cache:
                cache[i] = (adj[i] & below).bit_count()-D
            return cache[i]

        for a,c,above,neighbors in rows:
            if not (bit[c] & below):
                continue
            counts["tops_with_bases"] += 1
            if q(a):
                continue
            counts["zero_at_A"] += 1
            qc = q(c)
            hidden_hist[qc] += 1
            local = [i for i in neighbors if bit[i] & below]
            pos = [(signed(sets[i]),q(i)) for i in local if q(i)>0]
            if qc>0 and (best is None or len(pos)<best[0]):
                best = (len(pos),signed(sets[a]),signed(sets[c]),signed(U),qc,pos)
            if pos:
                continue
            counts["all_literal_tests_zero"] += 1
            # Lemma 6.1: every point has the defect of its maximal lift.
            remaining = above & below
            witness = c if qc>0 else None
            while witness is None and remaining:
                b = remaining & -remaining
                remaining ^= b
                i = b.bit_length()-1
                if q(i)>0:
                    witness = i
            if witness is not None:
                def entry(i):
                    return (signed(lift(sets[i])), q(i)+D+const, q(i))
                print("COUNTEREXAMPLE n, A, C, U:", n, signed(sets[a]),
                      signed(sets[c]),signed(U))
                print("length(w), (window,d,q) for x,w,witness,all local:",
                      D+const, entry(a),entry(u),entry(witness),list(map(entry,local)))
                return True
    print("n",n,dict(counts),"q(C) given q(A)=0:",dict(sorted(hidden_hist.items())),
          "closest positive C (number of positive local neighbors,A,C,U,qC,positive local):",
          best,flush=True)
    return False

for n in range(4,12):
    if search(n):
        break
```
