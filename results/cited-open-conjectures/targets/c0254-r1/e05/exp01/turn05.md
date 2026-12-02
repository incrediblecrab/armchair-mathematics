```python
from collections import Counter
from itertools import product

# Audit the branch calculation from runs 31-32 by enumerating actual midpoint
# colors. Weights below include the core vertices, since each midpoint and its
# forced-opposite L cap together have weight zero.
E = [(u,v) for u in range(3) for v in range(3,6) if (u,v)!=(0,3)]
E += [(0,6),(3,6),(6,7)]  # external parent 7 is black

def edge_choices(u,v,sub):
    if not sub:
        yield (int(u==v),int(u==v))
    else:
        for mid in (-1,1):
            a,b = int(mid==u),int(mid==v)
            if a+b<=1:
                yield a,b

leaf = [[set(),set()] for _ in range(1<<len(E))]
for colors in product((-1,1), repeat=7):
    c = colors+(1,)
    weight = sum(colors)
    opts = []
    for i,(u,v) in enumerate(E):
        opts.append([(sub<<i,(a<<u)|(b<<v)) for sub in (0,1)
                     for a,b in edge_choices(c[u],c[v],sub)])
    def enumerate_midpoints(i,f,used):
        if i==len(E):
            leaf[f][1].add(weight)
            if not used&(1<<7):
                leaf[f][0].add(weight)
            return
        for bit,slots in opts[i]:
            if not used&slots:
                enumerate_midpoints(i+1,f|bit,used|slots)
    enumerate_midpoints(0,0,0)

def freeze(p):
    return tuple(map(frozenset,p))

# P[b] contains weights attainable with at most b slots used at a black parent.
ML = freeze(({-1},{-1}))
MR = freeze(({1},{-1,1}))
def contains(p,q):
    return all(x<=y for x,y in zip(q,p))
def types(p):
    return "".join(t for t,q in (("L",ML),("R",MR)) if contains(p,q))

leaf = list(map(freeze,leaf))
assert len(set(leaf))==23
hist = Counter(types(p) for p in leaf)
print("2048 leaf masks: exact minimal-type containment counts",sorted(hist.items()))
assert "" not in hist

def join(p,q,sub):
    out = [set(),set()]
    for root in (-1,1):
        for pa,ra in edge_choices(1,root,sub):
            for i,j in product((0,1),repeat=2):
                if i+j+ra<=1:
                    weights = {root*(1+x+y) for x in p[i] for y in q[j]}
                    for budget in range(pa,2):
                        out[budget].update(weights)
    return freeze(out)

def hub(p,q,r):
    return {1+x+y+z for i,j,k in product((0,1),repeat=3) if i+j+k<=1
            for x in p[i] for y in q[j] for z in r[k]}

for k in range(3):
    arms = [MR]*k+[ML]*(2-k)
    row = [types(join(*arms,sub)) for sub in (0,1)]
    assert all(row)
    print("binary join: R children",k,"parent stem [raw,capped subdivision]",row)
for k in range(4):
    arms = [MR]*k+[ML]*(3-k)
    target = sorted(hub(*arms)&{-2,0,2})
    assert target
    print("black final hub: R children",k,"certified target weights",target)

# Identify and reconstruct all zero-missing masks reported for the two hubs.
stem = 1<<10
print("22-core F empty: black-hub full support",sorted(hub(*[leaf[0]]*3)))
print("22-core F exactly its three hub edges: black-hub full support",
      sorted(hub(*[leaf[stem]]*3)),"mask",hex(stem|(stem<<11)|(stem<<22)))
bare_R = join(leaf[0],leaf[0],0)
print("46-core F empty: black-hub full support",sorted(hub(*[bare_R]*3)))
assert all(0 not in hub(*[p]*3) for p in (leaf[0],leaf[stem],bare_R))

rows = [(35,7,2262,0),(155,4,55409,0),(0,1,32767,0),
        (0,2,(1<<33)-2,0),(0,1,(1<<69)-1,0)]
totals = tuple(map(sum,zip(*rows)))
print("32 searches [only zero, only magnitude two, both, neither]",totals,
      "total edge-labeled decorations",sum(totals))
```
