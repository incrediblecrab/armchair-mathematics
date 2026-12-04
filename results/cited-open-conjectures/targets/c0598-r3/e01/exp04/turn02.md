```python
from itertools import combinations, product
from collections import Counter

A = tuple(range(6))
D = tuple((a,b) for a,b in combinations(A,2) if b-a not in (1,5))
def images(S):
    return {tuple(sorted(tuple(sorted(((s*a+t)%6,(s*b+t)%6))) for a,b in S))
            for s in (1,-1) for t in A}

# Pair domains from run 1. Uniform 0/3 modes suffice at width 1.
def modes(d,e):
    ld,le = (d[1]-d[0]==3), (e[1]-e[0]==3)
    if ld and le:
        return (0,1,2,3)
    meet = bool(set(d) & set(e))
    if ld != le:
        return (0,3) if meet else (3,)
    opposite = tuple(sorted((x+3)%6 for x in d))==e
    return (0,) if meet or opposite else (3,)

def graph(S,pairs,code,w):
    # A fibre with only uniform cross-edges is a single true-twin class.
    split = {f for (i,j),m in zip(pairs,code) if m in (1,2) for f in (i,j)}
    fibres = []
    n = 6
    for i in range(len(S)):
        size = w if i in split else 1
        fibres.append(tuple(range(n,n+size)))
        n += size
    N = [0]*n
    def edge(u,v):
        N[u] |= 1<<v
        N[v] |= 1<<u
    for a in A:
        edge(a,(a+1)%6)
    for (a,b),F in zip(S,fibres):
        for v in F:
            edge(a,v); edge(b,v)
        for u,v in combinations(F,2):
            edge(u,v)
    for (i,j),m in zip(pairs,code):
        if m:
            for a,u in enumerate(fibres[i]):
                for b,v in enumerate(fibres[j]):
                    if m & (1 if a==b else 2):
                        edge(u,v)
    return N

def dom3(N):
    closed = [v | (1<<i) for i,v in enumerate(N)]
    full = (1<<len(N))-1
    for a,b,c in combinations(range(len(N)),3):
        if closed[a] | closed[b] | closed[c] == full:
            return (a,b,c)

def p6(N):
    def dfs(v,unused,depth):
        nxt = N[v] & unused
        if depth==5:
            return bool(nxt)
        left = unused & ~N[v]
        while nxt:
            b = nxt & -nxt
            nxt ^= b
            if dfs(b.bit_length()-1,left,depth+1):
                return True
        return False
    full = (1<<len(N))-1
    return any(dfs(v,full^(1<<v),1) for v in range(len(N)))

reps = sorted({min(images(S)) for m in range(10) for S in combinations(D,m)},
              key=lambda S:(len(S),S))
summary = {w:Counter() for w in range(1,7)}
hard = []
residual = Counter()
examples = {}
for S in reps:
    mult = len(images(S))
    pairs = tuple(combinations(range(len(S)),2))
    opts = tuple(modes(S[i],S[j]) for i,j in pairs)
    # This spanning subgraph uses only forced complete joins. Any dominating
    # triple lifts through the clique blow-up and survives every optional edge.
    low = tuple(3 if opt==(3,) else 0 for opt in opts)
    if dom3(graph(S,pairs,low,1)) is not None:
        for w in summary:
            count = 1
            for opt in opts:
                count *= len(opt) if w>1 else sum(m in (0,3) for m in opt)
            summary[w]['robust_dom'] += mult*count
        continue
    hard.append((S,mult))
    for code in product(*opts):
        mixed = any(m in (1,2) for m in code)
        for w in (range(2,7) if mixed else (1,)):
            N = graph(S,pairs,code,w)
            tag = 'P6' if p6(N) else ('P6free_dom' if dom3(N) is not None else 'needs_game')
            for W in ((w,) if mixed else range(1,7)):
                summary[W][tag] += mult
                if tag=='needs_game':
                    key = (W,S)
                    residual[key] += 1
                    examples.setdefault(key,(code,len(N)))
print("diagonal-subset orbits:",len(reps))
print("subset orbits lacking a robust dominating triple:",len(hard))
for S,mult in hard:
    print("hard",S,"labelled subsets",mult)
for w,c in summary.items():
    print("width",w,"pair-compatible labelled templates",sum(c.values()),dict(c))
print("Residual counts on subset representatives and first examples:")
for (w,S),n in residual.items():
    print("width",w,"S",S,"count",n,"first (lex-pair modes, folded order)",examples[w,S])
```
