```python
from itertools import combinations
from collections import Counter
I = set(range(1,9))
A,B,C,D = (frozenset((i,i+1)) for i in (1,3,5,7))
forbidden = {A|B,A|C,A|D,B|C,B|D}
bases = {frozenset(s) for s in combinations(sorted(I),4)} - forbidden

# Gram constraints for every Rayleigh difference, using only unit norms,
# forced inner products of 1, and the remaining unit-vector Cauchy bounds.
for i,j in [(1,2),(1,3),(1,5),(5,6),(5,7)]:
    J = sorted(I-{i,j})
    block = lambda E: [s-E for s in bases if s & {i,j} == E]
    key = lambda s,t: tuple(int(k in s)+int(k in t) for k in J)
    delta = Counter(key(s,t) for s in block({i}) for t in block({j}))
    delta.subtract(key(s,t) for s in block(set()) for t in block({i,j}))
    T = [frozenset(t) for t in combinations(J,3)]
    assert all(delta[key(t,t)] in (0,1) for t in T)
    T = [t for t in T if delta[key(t,t)]]
    par = {t:t for t in T}
    def root(t):
        while par[t]!=t: t=par[t]
        return t
    pairs = {}
    for s in T:
        for t in T:
            pairs.setdefault(key(s,t),[]).append((s,t))
    while True:
        unions=0
        for k,terms in pairs.items():
            if delta[k]==len(terms):
                for s,t in terms:
                    if root(s)!=root(t):
                        par[root(s)]=root(t)
                        unions+=1
        if not unions: break
    bad=[]
    for k in sorted(delta.keys()|pairs.keys()):
        terms=pairs.get(k,[])
        fixed=sum(root(s)==root(t) for s,t in terms)
        if not 2*fixed-len(terms)<=delta[k]<=len(terms):
            bad.append((k,delta[k],fixed,len(terms)))
    print((i,j),"active",len(T),"classes",len({root(t) for t in T}),
          "inconsistent exponents",len(bad),"first",bad[:1])
```
