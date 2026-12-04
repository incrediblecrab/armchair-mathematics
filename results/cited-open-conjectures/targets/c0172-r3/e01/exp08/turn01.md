```python
from itertools import permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

# Ordered frontier (a,b,c): ab is marked and NOT counted; ac and bc are counted.
# I stacks x in abc and continues in abx. L stacks x, deletes ab, marks ax,
# and continues in axc; R is its mirror. l,r also put a degree-3 guard in
# the discarded face (discarded endpoint, c, x). Height h means I^(h-1)L,
# or the corresponding other turn. Only termination restores the marked edge.
K = range(4)
bit = (1, 2, 4, 8)
sat = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
pc = tuple(m.bit_count() for m in range(16))
maps = defaultdict(list)
for C in product(K, repeat=3):
    target = tuple(list(dict.fromkeys(C)).index(i) for i in C)
    for p in permutations(K):
        if tuple(p[i] for i in C) == target:
            maps[C].append((target, tuple(sum(bit[p[i]] for i in K if m & bit[i])
                                          for m in range(16))))

@lru_cache(None)
def state(C, D, M):
    M = tuple(sat[m] for m in M)
    return (maps[C][0][0], D,
            max(tuple(t[m] for m in M) for _, t in maps[C]))

def inc(d, k=1):
    return min(d+k, 3)

@lru_cache(None)
def moves(s, op):
    (a,b,c), (da,db,dc), (ma,mb,mc) = s
    ans = set()
    if op == 'I':
        for x in K:
            if pc[mc | bit[x]] >= inc(dc):
                ans.add(state((a,b,x), (inc(da),inc(db),3),
                              (ma|bit[x], mb|bit[x], bit[a]|bit[b]|bit[c])))
    else:
        right = op.upper() == 'R'
        if right:
            a,b,da,db,ma,mb = b,a,db,da,mb,ma
        guard = op.islower()
        for x in K:
            if guard and len({b,c,x}) != 3:
                continue
            for g in (bit if guard else (0,)):
                if pc[mb | bit[x] | g] < inc(db, 1+guard):
                    continue
                C = (a,x,c)
                D = (da,2+guard,inc(dc,1+guard))
                M = (ma,bit[b]|bit[c]|g,mc|bit[x]|g)
                if right:
                    C,D,M = ((t[1],t[0],t[2]) for t in (C,D,M))
                ans.add(state(C,D,M))
    return frozenset(ans)

def profile(states):
    # For equal colors and degrees, a superset of every mask can do
    # everything the smaller state can. This preserves the final existence bit.
    groups = defaultdict(set)
    for C,D,M in states:
        groups[C,D].add(M)
    out = []
    for (C,D), ms in groups.items():
        keep = []
        for m in sorted(ms, key=lambda m: -sum(pc[i] for i in m)):
            if not any(all((x|y)==y for x,y in zip(m,k)) for k in keep):
                keep.append(m)
        out.extend((C,D,k) for k in keep)
    return frozenset(out)

def step(P,op):
    return profile(t for s in P for t in moves(s,op))

@lru_cache(None)
def closes(s):
    (a,b,c),(da,db,dc),(ma,mb,mc) = s
    return pc[ma|bit[b]] >= inc(da) and pc[mb|bit[a]] >= inc(db) and pc[mc] >= dc

P0 = profile(state((a,b,c),(1,1,2),(bit[c],bit[c],bit[a]|bit[b]))
             for a,b,c in product(K,repeat=3))

# Independent graph builder, retaining actual marked edges until deletion.
def graph(word):
    A = [set() for _ in range(3)]
    def edge(i,j):
        A[i].add(j)
        A[j].add(i)
    def insert(i,j,k):
        x = len(A)
        A.append(set())
        for u in (i,j,k):
            edge(u,x)
        return x
    a,b,c = 0,1,2
    edge(a,b); edge(a,c); edge(b,c)
    for op in word:
        x = insert(a,b,c)
        if op == 'I':
            c = x
            continue
        left = op.upper() == 'L'
        if op.islower():
            insert(b if left else a,c,x)
        A[a].remove(b); A[b].remove(a)
        if left:
            b = x
        else:
            a = x
    return A

def brute(word):
    A = graph(word)
    valid = proper = 0
    witness = None
    # Fix the first color, multiply by four; impose no edge inequalities.
    for tail in product(K,repeat=len(A)-1):
        col = (0,)+tail
        if all(len({col[j] for j in ns}) >= min(3,len(ns)) for ns in A):
            valid += 4
            proper += 4*all(col[i] != col[j] for i,ns in enumerate(A) for j in ns)
            if witness is None:
                witness = ''.join(map(str,col))
    return valid,proper,witness

for w in ('L','IL','IIL','IIIL','l','ILr','lR','LlR','rIl'):
    P = P0
    for op in w:
        P = step(P,op)
    result = brute(w)
    assert bool(result[0]) == any(map(closes,P))
    print("word, vertices, labeled valid, proper-valid, first witness:",
          w,len(graph(w)),*result,flush=True)

# Exact deterministic reachability: a completed closure covers all heights,
# all turn/guard words, and all their powers without a repetition cutoff.
alphabet = 'ILRlr'
start = monotonic()
words = ['']
profiles = [P0]
ids = {P0:0}
i = edges = 0
bad = None
while i < len(profiles) and len(ids) < 12000 and monotonic()-start < 145:
    P,w = profiles[i],words[i]
    if not any(map(closes,P)):
        bad = w
        break
    for op in alphabet:
        Q = step(P,op)
        edges += 1
        if Q not in ids:
            ids[Q] = len(profiles)
            profiles.append(Q)
            words.append(w+op)
    i += 1

print("closed, processed, discovered, transitions, first zero:",
      i==len(profiles),i,len(profiles),edges,repr(bad))
print("profile counts by shortest word length:",sorted(Counter(map(len,words)).items()))
print("min/max profile sizes:",min(map(len,profiles)),max(map(len,profiles)))
if bad is not None:
    print("zero word adjacency:",[sorted(ns) for ns in graph(bad)])
```
