```python
from itertools import combinations, permutations
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

V = [p for p in combinations(range(6), 2) if p not in {(0,3),(1,4),(2,5)}]
K = [sum(1 << j for j,q in enumerate(V) if not set(p) & set(q)) for p in V]
U = (1 << 12) - 1

def extend(traces, edges=()):
    A = K[:] + [0] * (1 + len(traces))
    for j,t in enumerate(traces, 13):
        A[j] = t | (1 << 12)
        A[12] |= 1 << j
        for i in bits(t):
            A[i] |= 1 << j
    for i,j in edges:
        A[13+i] |= 1 << (13+j)
        A[13+j] |= 1 << (13+i)
    return A

def paths(A, length, starts=None):
    def rec(p, avail):
        if len(p) == length:
            yield p
        else:
            last = p[-1]
            for j in bits(A[last] & avail):
                yield from rec(p+(j,), avail & ~A[last] & ~(1 << j))
    for s in (range(len(A)) if starts is None else starts):
        yield from rec((s,), ((1 << len(A))-1) ^ (1 << s))

def pair_game(A, region):
    n = len(A)
    N = [a | (1 << i) for i,a in enumerate(A)]
    pairs = [(i,j) for i in range(n) for j in range(i,n)]
    idx = {p:h for h,p in enumerate(pairs)}
    moves = [set(idx[min(a,b),max(a,b)] for a in bits(N[i]) for b in bits(N[j]))
             for i,j in pairs]
    E = [region & ~(N[i] | N[j]) for i,j in pairs]
    history = [sum(m.bit_count() for m in E)]
    while True:
        reply = [sum(1 << r for r in bits(region) if N[r] & m) for m in E]
        F = []
        for m,ms in zip(E,moves):
            for q in ms:
                m &= reply[q]
                if not m:
                    break
            F.append(m)
        if F == E:
            return all(E), history, min(m.bit_count() for m in E)
        E = F
        history.append(sum(m.bit_count() for m in E))

# A rooted P_l is x followed by an oriented induced P_(l-1) in K,
# with precisely the first vertex of that path in the trace.
def conditions(length):
    return {(1 << p[0], sum(1 << i for i in p[1:])) for p in paths(K,length-1)}

def matches(t, cond):
    return any(t & first and not t & rest for first,rest in cond)

P4, P5 = conditions(4), conditions(5)
T = {t for t in range(1,U+1) if matches(t,P4) and not matches(t,P5)}
autos = []
for pi in permutations(range(6)):
    images = [tuple(sorted((pi[i],pi[j]))) for i,j in V]
    if all(p in V for p in images):
        autos.append(tuple(V.index(p) for p in images))
def orbit(t):
    return {sum(1 << g[i] for i in bits(t)) for g in autos}
print("K: unordered P5, P6 =",sum(1 for _ in paths(K,5))//2,
      sum(1 for _ in paths(K,6))//2)
print("rooted admissible by size:", sorted(Counter(t.bit_count() for t in T).items()),
      "total",len(T),"label automorphisms",len(autos))

todo = T.copy()
counts = Counter()
S = set()
while todo:
    t = min(todo)
    O = orbit(t)
    assert O <= T
    todo -= O
    counts["rooted orbits"] += 1
    A = extend([t])
    if next(paths(A,6), None) is not None:
        continue
    counts["P6-free orbits"] += 1
    counts["P6-free traces"] += len(O)
    win,h,minimum = pair_game(A,U)
    if win:
        S |= O
        print("evasive trace orbit:",[V[i] for i in bits(t)],"size",len(O),
              "two-cop safe-state counts",h,"min escaping starts",minimum)
print("one-bank totals",dict(counts),"surviving traces",len(S))

if len(S) <= 24:
    types = Counter()
    for a in sorted(S):
        for b in sorted(t for t in S if t >= a):
            choices = []
            for e in (0,1):
                A = extend([a,b],[(0,1)] if e else [])
                if next(paths(A,6),None) is None:
                    choices.append((e,pair_game(A,U)[0]))
            types[a==b,(a&b).bit_count(),tuple(choices)] += 1
    print("trace pair classes: (equal,intersection size,((edge bit,root evasion),...)): count")
    for key,count in sorted(types.items()):
        print(key,count)
```
