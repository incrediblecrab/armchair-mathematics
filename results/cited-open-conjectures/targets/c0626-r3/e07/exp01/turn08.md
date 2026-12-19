```python
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx

# Match the m odd C4 labels in arbitrary pairs, and take both or neither
# from each pair. The resulting m/2 pair labels and 24-m singleton labels
# have even C4 coordinate. Impose their nine binary sum checks and even
# singleton weight. Their kernel W has dimension >= 14-m/2, contains 1,
# and, on expanding the pairs, has no weight 4 mod 8.
#
# The degree-six symbol of (1+e2)e4 on W gives polar rank <=4, as in
# turn 7. A totally singular subspace of codimension <=3 can contain 1:
# 1 is in the polar radical and has weight 24. Thus W has a triply-even
# seed containing 1 of dimension >= 11-m/2. Classify these seeds up to
# coordinate permutation, retaining the forced number of repeated pairs.

def pairs(c):
    return sum(v//2 for v in c)

@lru_cache(None)
def bits(x):
    return tuple(i for i in range(x.bit_length()) if x>>i&1)

def extensions(c):
    d=len(c).bit_length()-1
    supp=[i for i,v in enumerate(c) if v]
    suffix=[0]*(len(supp)+1)
    for j in range(len(supp)-1,-1,-1):
        suffix[j]=suffix[j+1]+c[supp[j]]
    # Each new row can have weight 8 (complement by 1 if necessary).
    # All its translates by old words must have weight 0 mod 8, and it
    # must not already be in the old span.
    old=[]
    for a in range(1,len(c)):
        idx=[j for j,x in enumerate(supp) if (a&x).bit_count()%2]
        old.append((idx,sum(c[supp[j]] for j in idx)))
    v=[0]*len(supp)
    def rec(j,left):
        if j==len(supp):
            for idx,w in old:
                newwt=8+w-2*sum(v[t] for t in idx)
                if newwt not in (8,16): return
            child=list(c)+[0]*len(c)
            for x,t in zip(supp,v):
                child[x]-=t
                child[x+len(c)]=t
            yield tuple(child)
            return
        for t in range(max(0,left-suffix[j+1]),min(c[supp[j]],left)+1):
            v[j]=t
            yield from rec(j+1,left-t)
    yield from rec(0,8)

def incidence(c):
    # Positive column types are colored by multiplicity. Incidence with
    # ALL weight-eight words determines the code, since those words and
    # 1 span it. Isomorphism is used only after a cheap invariant agrees.
    p=[x for x,v in enumerate(c) if v]
    g=nx.Graph()
    for x in p: g.add_node(x,col=c[x])
    types=[]
    for a in range(1,len(c)):
        s=[x for x in p if (a&x).bit_count()%2]
        w=sum(c[x] for x in s)
        assert w in (8,16)
        if w==16: s=[x for x in p if x not in s]
        types.append(tuple(sorted(c[x] for x in s)))
        g.add_node(-a,col=0)
        g.add_edges_from((-a,x) for x in s)
    return (tuple(sorted(c)),tuple(sorted(types))),g

classes=[(24,)]
for k in range(2,8):
    buckets=defaultdict(list)
    checked=set()
    for c in classes:
        for t in extensions(c):
            # All cases of interest have >=4 equal-column pairs. This
            # quantity never increases on extending the code.
            if pairs(t)<4 or t in checked: continue
            checked.add(t)
            key,g=incidence(t)
            if not any(nx.is_isomorphic(g,h,node_match=lambda a,b:a["col"]==b["col"])
                       for _,h in buckets[key]):
                buckets[key].append((t,g))
    classes=[c for bucket in buckets.values() for c,_ in bucket]
    print("seed dimension",k,"classes by maximum number of disjoint equal-column pairs",
          dict(sorted(Counter(map(pairs,classes)).items())),flush=True)
    for m in (8,10,12):
        if k==11-m//2:
            reps=[c for c in classes if pairs(c)>=m//2]
            print("m",m,"necessary seed classes",len(reps),
                  "column multiplicities indexed by F2^(k-1):",reps,flush=True)
```
