```python
from itertools import product, combinations
from functools import lru_cache

@lru_cache(None)
def triang(lo,hi):
    if hi <= lo+1: return ((),)
    return tuple(l+r+((lo,j,hi),) for j in range(lo+1,hi)
                 for l in triang(lo,j) for r in triang(j,hi))
D=triang(0,5)
C=range(4)
S=[(u,q,b,p) for u in (1,2,3) for q in C if q!=u
   for b in C if b!=q for p in range(1,16) if not(p & (1|(1<<u)))]
idx={s:i for i,s in enumerate(S)}
assert len(S)==81
# Strong witnesses: proper on all six markable cap faces, dynamic
# without using any marks. In a sector B,Q,A are pairwise distinct.
# Set X=Q and S=the color outside {A,B,Q}. Then Q,B,A each see
# three colors; the degree-three X,S pass iff their triples do.
# Only M, the departing U, and ultimately H still need mask tests.
def tables(d):
    fs=((6,0,1),(6,1,2))+D[d]
    nb=[set() for _ in range(7)]
    for f in fs:
        for i,j in combinations(f,2):
            nb[i].add(j);nb[j].add(i)
    tab=[[0]*len(S) for _ in (0,1)]
    for rim in product(C,repeat=6):
        c=rim+(0,)
        if any(len({c[t] for t in f})!=3 for f in fs): continue
        if len({c[t] for t in nb[1]})<3: continue
        u,m,v,r,a,q=rim
        def mask(i): return sum(1<<z for z in {c[t] for t in nb[i]} if z)
        f,p=mask(0),mask(2)
        assert f and p
        for b,e in product(C,repeat=2):
            if b in (q,a) or e in (r,a,b): continue
            j=idx[v,r,e,p]
            for left in (1<<z for z in C if z not in (0,u)):
                if (f|left).bit_count()>=2:
                    i=idx[u,q,b,left]
                    tab[0][i]|=1<<j
                    if u!=v: tab[1][i]|=1<<j
            i=idx[u,q,b,14 ^ (1<<u)]
            tab[0][i]|=1<<j
            if u!=v: tab[1][i]|=1<<j
    return tab
T=[tables(d) for d in range(14)]
print("state count",len(S),"ordinary and hub-completing transitions",
      [tuple(sum(x.bit_count() for x in rows) for rows in t) for t in T], flush=True)

# Reachability separately on walks with/without a sector U!=V.
# Such a sector puts U,M,V of three different colors next to H.
@lru_cache(maxsize=131072)
def image(s,d,flag):
    ans=0;rows=T[d][flag]
    while s:
        b=s&-s;s^=b
        ans|=rows[b.bit_length()-1]
    return ans
def step(pair,d):
    a,g=pair
    return image(a,d,0),image(g,d,0)|image(a,d,1)
def minimal(items):
    result=[]
    for a,g in sorted(items,key=lambda p:p[0].bit_count()+p[1].bit_count()):
        if not any((a&b)==b and (g&h)==h for b,h in result):
            result.append((a,g))
    return frozenset(result)

# For each concrete starting port, adversary chooses the word. It's
# enough to keep inclusion-minimal reachable pairs: every continuation
# of a dominated pair has at least the same possible accepting endpoints.
for u,q,b,p in S:
    if u!=1 or p not in (4,12): continue
    start=idx[u,q,b,p]
    accept=sum(1<<j for j,(v,r,e,t) in enumerate(S)
               if (u,q,b)==(v,r,e) and p&t==p)
    F=frozenset({(1<<start,0)})
    seen={F:0}; series=[]
    for n in range(1,19):
        candidates={step(pair,d) for pair in F for d in range(14)}
        F=minimal(candidates)
        bad=sum(not(g&accept) for a,g in F)
        series.append((len(F),bad))
        if F in seen: 
            print("fixed cut",S[start],"(antichain size, rejecting minima)",series,
                  "repeat of layer",seen[F],flush=True)
            break
        seen[F]=n
        if len(F)>1200: break
    else:
        print("fixed cut",S[start],"through 18",series,flush=True)
    if len(F)>1200: print("fixed cut",S[start],"size cutoff",series,flush=True)
```
