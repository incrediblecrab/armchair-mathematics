```python
from itertools import combinations, product
from collections import Counter

# Independent CRT filter: after six disjoint 10-blocks the residual has
# 29 terms. Test when 11 intact pairs and one singleton quadruple already
# force a 10- or 20-block in C2^3 + C5^2. The quadruple needs 3 or 8 pairs.
p = 5
P = range(25)
A = [[5*((i//5+j//5)%5)+(i%5+j%5)%5 for j in P] for i in P]
N = [5*((-(i//5))%5)+(-(i%5))%5 for i in P]
def sm(xs):
    a=0
    for x in xs: a=A[a][x]
    return a
aff = [tuple(5*((a*(i//5)+b*(i%5)+u)%5)+(c*(i//5)+d*(i%5)+v)%5 for i in P)
       for a,b,c,d in product(range(5),repeat=4) if (a*d-b*c)%5
       for u,v in product(range(5),repeat=2)]
assert len(aff)==12000

# Generate support orbits by one-point extension. A support containing a
# squarefree 5-zero is hereditary failure and never needs extending.
supports=[()]
def profiles(k,total):
    if k==0:
        if total==0: yield ()
        return
    for x in range(max(1,total-4*(k-1)),min(4,total-k+1)+1):
        for suffix in profiles(k-1,total-x): yield (x,)+suffix
stats=Counter()
examples={}
for k in range(1,12):
    seen=set(); nxt=[]
    for base in supports:
        old=set(base)
        bad={N[sm(q)] for q in combinations(base,4)}
        for x in P:
            if x in old or x in bad: continue
            t=tuple(sorted(base+(x,)))
            mask=sum(1<<j for j in t)
            if mask in seen: continue
            orbit={sum(1<<g[j] for j in t) for g in aff}
            seen.update(orbit)
            nxt.append(t)
    supports=nxt
    if not supports: break
    row=Counter()
    for t in supports:
        if 4*k<11: continue
        perms={tuple(t.index(g[i]) for i in t) for g in aff if all(g[i] in t for i in t)}
        unseen=set(profiles(k,11))
        while unseen:
            r=unseen.pop()
            orb={tuple(r[i] for i in pi) for pi in perms}
            unseen.difference_update(orb)
            seq=[i for i,n in zip(t,r) for _ in range(n)]
            T=sm(seq)
            if T in t or any(sm(q)==0 for q in combinations(seq,5)): continue
            tr={sm(q) for q in combinations(seq,3)}
            H=tuple(i for i in P if N[i] not in tr and A[T][i] not in tr)
            row[len(H)]+=1
            stats[k,len(H)]+=1
            if H and (k,len(H)) not in examples:
                examples[k,len(H)]=(tuple(zip(t,r)),H)
    print("support size",k,"squarefree-five-free support orbits",len(supports),
          "11-pair avoiding profile orbits by hole count",sorted(row.items()),flush=True)
print("total affine profile orbits with no 5- or 10-pair zero:",sum(stats.values()))
print("exceptional examples (site=5*x+y, quadruple sum holes):")
for key,val in sorted(examples.items()): print(key,val)
```
