```python
from itertools import combinations, permutations
from collections import Counter
from math import comb

E = list(combinations(range(4), 2))  # 01,02,03,12,13,23
stars = [[e for e, p in enumerate(E) if j in p] for j in range(4)]
perms = [[E.index(tuple(sorted((p[i], p[j])))) for i,j in E]
         for p in permutations(range(4))]
def canon(m):
    return min(tuple(m[e] for e in p) for p in perms)

def private_systems(q):
    full = (1 << q) - 1
    ms = range(1, full+1)
    def good(a,b,c):
        return bool(a & ~(b|c) and b & ~(a|c) and c & ~(a|b))
    thirds = {(a,b): [c for c in ms if good(a,b,c)] for a in ms for b in ms}
    for a in ms:
        for b in ms:
            for c in thirds[a,b]:
                for f in ms:
                    for g in thirds[a,f]:
                        for h in thirds[b,f]:
                            if good(c,g,h):
                                yield (a,b,c,f,g,h)

def cells(sets):
    return sorted(Counter(sum(((s >> x) & 1) << j for j,s in enumerate(sets))
                          for x in range(max(sets).bit_length())).items())

def find_path(n,d,m):
    sets = [sum(1<<j for j in s) for s in combinations(range(n),d)]
    V = [(i,a) for i in range(4) for a in sets]
    lookup = {p:m[e] for e,p in enumerate(E)}
    def edge(v,w):
        i,a = v
        j,b = w
        return i==j or bool(lookup[tuple(sorted((i,j)))] & (1<<(a&b).bit_count()))
    N = [sum(1<<j for j,w in enumerate(V) if edge(v,w)) for v in V]
    def dfs(seq,available):
        if len(seq)==6:
            return seq
        end = seq[-1]
        cand = available & N[end] & ~(1<<end)
        while cand:
            bit = cand & -cand
            cand ^= bit
            got = dfs(seq+[bit.bit_length()-1], available & ~N[end])
            if got:
                return got
    for i in range(4):
        got = dfs([i*len(sets)], (1<<len(V))-1)
        if got:
            P = [V[j] for j in got]
            assert len(set(P))==6 and all(edge(P[i],P[j])==(j==i+1)
                                          for i,j in combinations(range(6),2))
            return P

for q in range(1,5):
    full = (1<<q)-1
    histogram = Counter()
    types = Counter()
    for m in private_systems(q):
        if any(m[a]|m[b]|m[c] == full for a,b,c in stars):
            histogram['private but common-set triple dominates'] += 1
        else:
            histogram['still live'] += 1
            types[canon(m)] += 1
    print('q realizable overlap values:',q,
          'all supports K4:',full**6,'private-filter verdicts:',dict(histogram),
          'live clique-isomorphism classes:',len(types),flush=True)
    if q!=4:
        assert not types
        continue
    for index,(m,mult) in enumerate(sorted(types.items())):
        assert all(x.bit_count()==1 for x in m)
        # q=4 only for d=3 and n>=6. Try the smallest ground set:
        # induced witnesses on [6] persist on every larger ground set.
        P = find_path(6,3,m)
        print('overlaps',tuple(x.bit_length()-1 for x in m),'multiplicity',mult,
              'strict-fold core: entire graph (transitive within each clique; no full cross mask)',
              'P6 on [6]:',P if P else 'NONE',
              'nonzero-index Venn cells:',[(i,c) for i,c in cells([s for _,s in P]) if i] if P and index==0 else '-',flush=True)
```

