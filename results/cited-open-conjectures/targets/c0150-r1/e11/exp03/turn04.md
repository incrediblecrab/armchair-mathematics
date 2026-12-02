```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations
from operator import mul
import networkx as nx
import numpy as np

P = 998244353

def evaluator(q):
    p = (0,) + tuple(pow(1-pow(q,j,P), -1, P) for j in range(1,41))
    @lru_cache(maxsize=60000)
    def forest(cs):
        if not cs:
            return (1,)
        a, b = forest(cs[:-1]), factor(cs[-1])
        out = [0]*(len(a)+len(b)-1)
        for i,v in enumerate(a):
            for j,w in enumerate(b):
                out[i+j] += v*w
        return tuple(v % P for v in out)
    @lru_cache(maxsize=30000)
    def factor(tree):
        f = forest(tree)
        return (sum(map(mul,f,p[1:])) % P,) + tuple((-v) % P for v in f)
    return p,forest

p,F = evaluator(3)
p2,F2 = evaluator(243)

def sites(H):
    @cache
    def rooted(v,par):
        return tuple(sorted(rooted(w,v) for w in H[v] if w!=par))
    reps = {rooted(v,-1):v for v in H}
    rooted.cache_clear()
    return reps

@lru_cache(maxsize=5000)
def freecode(tree):
    H = nx.Graph()
    def build(cs,par):
        v = len(H)
        H.add_node(v)
        if par is not None:
            H.add_edge(v,par)
        for child in cs:
            build(child,v)
    build(tree,None)
    return min(sites(H))

def center(x):
    return (x + P//2) % P - P//2

levels = [[()]]
for t in range(1,14):
    levels.append([(piece,)+tail for s in range(1,t+1)
                   for piece in levels[s-1] for tail in levels[t-s]
                   if not tail or piece <= tail[0]])
assert list(map(len,levels)) == [1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973]
assert 17*(P//2)**2 < 2**63
kernels = {}
for t in range(5,14):
    shifts = center(np.array([p[i+1:i+t+2] for i in range(17)],dtype=np.int64))
    weights = center(np.array([F(g) for g in levels[t]],dtype=np.int64).T)
    kernels[t] = np.ascontiguousarray(center(shifts @ weights))
    assert kernels[t].shape == (17,len(levels[t]))

def product(a):
    a = a.ravel()
    acc = 1
    while len(a)>1:
        if len(a)%2:
            acc = acc*int(a[-1]) % P
            a = a[:-1]
        a = (a[::2]*a[1::2]) % P
    return acc*int(a[0]) % P

def run(m,expected):
    ts = sorted(expected)
    batch = {t:[] for t in ts}
    pairs,checks,iso,second,ties = (Counter() for _ in range(5))
    prod3,prod243 = defaultdict(lambda:1),defaultdict(lambda:1)
    def flush(t):
        todo = batch[t]
        if not todo:
            return
        d = center(np.array([row[0] for row in todo],dtype=np.int64))
        vals = (d @ kernels[t][:m-t]) % P
        pairs[t] += len(todo)
        checks[t] += vals.size
        for i,j in zip(*np.nonzero(vals==0)):
            _,h,a,b = todo[i]
            graft = levels[t][j]
            left,right = tuple(sorted(a+graft)),tuple(sorted(b+graft))
            if freecode(left)==freecode(right):
                iso[t] += 1
            else:
                value = sum((x-y)*w for x,y,w in zip(F2(left),F2(right),p2[1:])) % P
                if value:
                    second[t] += 1
                    prod243[t] = prod243[t]*value % P
                else:
                    ties[t] += 1
                    print("NONISOMORPHIC DOUBLE TIE:",m,h,t,a,b,graft,flush=True)
            vals[i,j] = 1
        prod3[t] = prod3[t]*product(vals) % P
        todo.clear()
    for h,H in enumerate(nx.nonisomorphic_trees(m)):
        groups = defaultdict(list)
        for a in sites(H):
            coeff = F(a)
            groups[coeff[-ts[0]:]].append((a,coeff))
        for group in groups.values():
            for (a,A),(b,B) in combinations(group,2):
                diff = tuple(x-y for x,y in zip(A,B))
                for t in ts:
                    if t!=ts[0] and diff[-t]:
                        break
                    batch[t].append((diff[:m-t],h,a,b))
                    if len(batch[t]) >= min(2048,max(1,120000//len(levels[t]))):
                        flush(t)
        if (h+1)%12000==0:
            print("processed hosts:",m,h+1,flush=True)
    for t in ts:
        flush(t)
        assert pairs[t] >= expected[t]
        assert checks[t] == pairs[t]*len(levels[t])
    print("order",m,"hosts",h+1,
          "rows (t,site pairs,graft comparisons,isomorphic,243-only,double ties,Delta3,Delta243):",
          [(t,pairs[t],checks[t],iso[t],second[t],ties[t],
            prod3[t]**2%P,prod243[t]**2%P) for t in ts],flush=True)

run(16,{6:79732,7:36861,8:8626,9:350,10:150,11:61,12:10,13:2})
run(17,{5:448839,6:260875,7:136292,8:51479,9:405,10:45})
```
