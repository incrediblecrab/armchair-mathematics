```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache

paths = [(0,7,1,8,2), (9,3,10,4), (11,5,12), (6,13)]
H = sorted((max(a,b),min(a,b)) for p in paths for a,b in zip(p,p[1:]))
triples = list(combinations(range(7),3))
masks = [sum(1<<j for j in t) for t in triples]
full = 127

# Class-local test for the two-star sieve. Orient X forward and Y in
# reverse, so the three matching arcs are the only exits of this class.
# For either gauge color P, delete the starred tails in P, starred heads
# outside P, and the matching heads reached from P. If a vertex of P
# remains, base 3-connectivity forces the deletion cost to be >=3.
def local_catalogue(c):
    stats = Counter()
    for stars in [()]+[(i,) for i in range(14)]+list(combinations(range(14),2)):
        out = sum(1<<i for i in stars if i<7)
        inc = sum(1<<(i-7) for i in stars if i>=7)
        for P in range(1,64):  # vertex 6 fixes the color gauge
            Q = full^P
            possible = []
            for T in (P,Q):
                if T & ~out:
                    possible.append((T,3-(T&out).bit_count()-((full^T)&inc).bit_count()))
            # Every required interior predecessor must have an allowed arc.
            if any(not (inc>>v&1) and
                   (((P if P>>v&1 else Q)|out)&~(1<<v)).bit_count()<c[v]
                   for v in range(7)):
                continue
            n = sum(all((T&M).bit_count()>=k for T,k in possible) for M in masks)
            if n:
                small = min((P,Q),key=int.bit_count)
                assert small.bit_count()==1 and small==out==inc
                stats[(len(stars),small.bit_count())] += n
    return stats

for offset,edges in [(0,[(v,u) for u,v in H]),(7,H)]:
    degree = [sum(a==v for a,b in edges) for v in range(offset,offset+7)]
    print("class, internal predecessor margins, nonconstant local gauge counts:",
          offset,[4-d for d in degree],local_catalogue([4-d for d in degree]))

# A possible exception in a gauge thus uses both stars at one vertex;
# flipping that vertex changes no unstarred arcs. Only equal and opposite
# constant class gauges need testing. For opposite gauges the odd arcs
# are H minus the switched heavy arc, plus the unswitched matching arc.
def matching_number(edges):
    @lru_cache(None)
    def f(i,heads):
        if i==len(edges):
            return 0
        u,v = edges[i]
        j=i+1
        while j<len(edges) and edges[j][0]==u:
            j+=1
        return max(f(i+1,heads),1+f(j,heads|(1<<v)) if not (heads>>v&1) else 0)
    return f(0,0)
print("opposite-gauge minimum star covers, by switched heavy arc:",
      [(h,1+matching_number([e for e in H if e!=h])) for h in H])

# Independently enumerate which base-heavy orbits could be critical,
# across ALL three-matchings and completions, without assuming the
# reported prior exclusion. With three matching arcs any base witness
# must have a pure L in Y, or (after reversal) a pure L in X.
# The other class is left unconstrained, so this is a safe upper bound.
def interior(r,c,allowed):
    @lru_cache(None)
    def f(i,cols):
        if i==7:
            return () if not any(cols) else None
        opts = [j for j in range(7) if allowed[i]>>j&1 and cols[j]]
        for t in combinations(opts,r[i]):
            nc = tuple(a-(j in t) for j,a in enumerate(cols))
            if any(nc[j] > sum(allowed[b]>>j&1 for b in range(i+1,7)) for j in range(7)):
                continue
            p=f(i+1,nc)
            if p is not None:
                return (t,)+p
        return None
    return f(0,tuple(c))

support=defaultdict(set)
samples={}
for offset,edges in [(7,H),(0,sorted((v,u) for u,v in H))]:
    A=tuple(range(offset,offset+7))
    r=tuple(4-sum(a==u for a,b in edges) for u in A)
    for lbits in range(1,128):
        L={u for j,u in enumerate(A) if lbits>>j&1}
        for st in combinations(sorted(set(range(14))-L),2):
            S=set(st)
            ex=[e for e in edges if e[0] in L and e[1] not in S]
            if len(ex)!=1:
                continue
            e=ex[0] if offset==7 else ex[0][::-1]
            allowed=tuple(sum(1<<j for j,v in enumerate(A) if v!=u and
                              (u not in L or v in L or v in S)) for u in A)
            if any(m.bit_count()<d for m,d in zip(allowed,r)):
                continue
            for M in masks:
                c=[3-(M>>j&1) for j in range(7)]
                mat=interior(r,c,allowed)
                if mat is not None:
                    support[e].add((offset,lbits,st))
                    samples.setdefault(e,(offset,sorted(L),st,M,mat))
print("union of individually possible base-critical arcs and pure cut counts:",
      sorted((e,len(vals)) for e,vals in support.items()))
print("first local realizations (offset,L,S,matching endpoint bits,internal successor indices):",
      sorted(samples.items()))
print("unconditional upper bound on critical heavy orbits in any strong restricted lift:",
      min(10,len(support)+1), "of 10")
```
