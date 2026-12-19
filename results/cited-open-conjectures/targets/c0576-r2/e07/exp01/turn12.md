```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx

E=255
def sub(x,y): return x&y==x
def mask(s): return sum(1<<(i-1) for i in s)
def lab(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
lines={mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
def rk(x): return x.bit_count()+min(3,(E^x).bit_count())-int((E^x) in lines)-3
cl=[x|sum(1<<j for j in range(8) if not x>>j&1 and rk(x|1<<j)==rk(x)) for x in range(256)]
F=[x for x in range(256) if cl[x]==x]
R=[r for r in F if rk(r)==3]; H=[K for K in F if rk(K)==4]
star={r:frozenset(K for K in H if sub(r,K)) for r in R}
G=nx.Graph()
G.add_nodes_from(H)
G.add_edges_from((J,K) for J,K in combinations(H,2) if rk(J&K)==3)
cliques=list(map(frozenset,nx.find_cliques(G)))
group=[]
for u,v,w in permutations(range(1,8),3):
    if w==u^v: continue
    f=(0,u,v,u^v,w,u^w,v^w,u^v^w,8)
    group.append([mask(f[i+1] for i in range(8) if x>>i&1) for x in range(256)])
def reps(seq):
    todo=set(seq); out=[]
    while todo:
        s=min(todo);out.append(s)
        todo-={tuple(sorted((g[r],t) for r,t in s)) for g in group}
    return out

# At (a,h)=(7,4), the set S of four-height hyperplanes lies in one
# maximal clique. A heavy 3 contributes -3+|star(r) intersect S|;
# a heavy 4 contributes -8+(k_r-1), with its entire star in S.
# Light heights make no Euler contribution. The heavy stars are disjoint.
# Enumerate every subset, so no monotonicity of the objective is assumed.
seq=[()]+[((r,t),) for r in R for t in (3,4)]
seq += [((r,t),(s,u)) for r,s in combinations(R,2) if cl[r|s]==E
        for t,u in product((3,4),repeat=2) if t+u<=7]
stats={}; failures=Counter(); ex={}
subsets={frozenset(s) for K in cliques for n in range(1,len(K)+1) for s in combinations(K,n)}
for ss in reps(seq):
    key=tuple(sorted(t for r,t in ss))
    forced=frozenset().union(*(star[r] for r,t in ss if t==4))
    best=100
    for S in subsets:
        if not forced<=S: continue
        q=15-len(S)+sum(-3+len(star[r]&S) if t==3 else len(star[r])-9 for r,t in ss)
        if q<0:
            # Add the exact lower heights forced at meets, and reject on
            # disjoint demands above rank-two anchors. No upper rounding.
            z={J:max([4*int(J in S)]+[t for r,t in ss if sub(r,J)]) for J in H}
            c={r:dict(ss).get(r,0) for r in R}
            for J,K in combinations(H,2):
                if z[J]+z[K]>7:
                    m=J&K
                    assert rk(m)==3
                    c[m]=max(c[m],z[J]+z[K]-7)
            if any(sum(c[r] for r in R if sub(p,r) and sub(r,J))>4
                   for J in H for p in F if rk(p)==2 and sub(p,J)):
                failures[key]+=1;continue
            if any(sum(z[J] for J in star[r])>7+(len(star[r])-1)*dict(ss).get(r,2) for r in R):
                failures[key]+=1;continue
            ex.setdefault(key,(tuple((lab(r),t) for r,t in ss),list(map(lab,S)),q))
        best=min(best,q)
    stats.setdefault(key,[]).append(best)
print("a=7 h=4 clique subsets",len(subsets),"orbit minimum bounds",
      {s:dict(Counter(v)) for s,v in stats.items()},
      "cut rejections",dict(failures),"residual negatives",ex,flush=True)
assert not ex
```
