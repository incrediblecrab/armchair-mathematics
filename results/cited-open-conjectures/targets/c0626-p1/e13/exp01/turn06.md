```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import comb, prod

# If j_y of the p_y points in transverse cell y are selected, there are
# s_y=min(j_y,p_y-j_y) independently orientable within-cell pairs.
# Test EVERY transverse-balanced quota, not just the largest one.
Y = [(i % 3, i // 3) for i in range(9)]
def zero(h):
    return all(sum(n*y[k] for n,y in zip(h,Y)) % 3 == 0 for k in (0,1))
def hist(n,k):
    for a in combinations_with_replacement(range(k),n):
        h=[0]*k
        for i in a: h[i]+=1
        yield tuple(h)
halves = [j for j in hist(9,9) if zero(j)]
assert len(halves)==(comb(17,8)+8*comb(5,2))//9
aff = []
for a,b,c,d in product(range(3),repeat=4):
    if (a*d-b*c)%3:
        for u,w in Y:
            aff.append(tuple((a*x+b*y+u)%3+3*((c*x+d*y+w)%3) for x,y in Y))
assert len(aff)==432
profiles = {}
for i,j in enumerate(halves):
    for k in halves[i:]:
        p=tuple(a+b for a,b in zip(j,k))
        if p not in profiles: profiles[p]=None
visited=set()
reps=[]
for p in sorted(profiles):
    if p in visited: continue
    orbit={tuple(p[i] for i in g) for g in aff}
    visited.update(orbit)
    reps.append((p,len(orbit)))
# Include profiles admitting NO transverse-balanced quota, if any.
for a in combinations_with_replacement(range(9),18):
    h=[0]*9
    for i in a: h[i]+=1
    p=tuple(h)
    if p not in visited and zero(p):
        orbit={tuple(p[i] for i in g) for g in aff}
        visited.update(orbit)
        reps.append((p,len(orbit)))
assert len(reps)==613 and len(visited)==173611

@lru_cache(None)
def escape(cells,counts):
    # Guaranteed escape game using only proper edge-coloring of each
    # cap cell by projective difference. Colors are GLOBAL across cells.
    # An anchor among m unused points offers m-1 distinct colors.
    if sum(n>=2 for n in counts)>=2:
        return True  # complete two-flat, none disjoint from U
    t=sum(counts)+sum(s for m,s in cells)
    if t>=6 and len(counts)>=5:
        return True  # long avoiding cubes have at most four colors
    if not cells: return False
    for m,s in set(cells):
        nxt=list(cells); nxt.remove((m,s))
        if s>1: nxt.append((m-2,s-1))
        nxt=tuple(sorted(nxt))
        def inc(i):
            a=list(counts)
            if i==len(a): a.append(1)
            else: a[i]+=1
            return tuple(sorted(a,reverse=True))
        good_new=escape(nxt,inc(len(counts)))
        good_old=[escape(nxt,inc(i)) for i in range(len(counts))]
        if good_new and good_old.count(False)<m-1:
            return True
    return False

@lru_cache(None)
def collision_bound(cells):
    # If all choices of the slots avoid, a uniform random choice must
    # contain >=h=t-3 occurrences of one common direction. Upper-bound
    # the expected number of monochromatic h-subsets of pair slots.
    t=sum(s for m,s in cells)
    if t<6: return False
    h=t-3
    total=Fraction(0)
    for ks in product(*(range(min(h,s)+1) for m,s in cells)):
        if sum(ks)!=h: continue
        ways=prod(comb(s,k) for (m,s),k in zip(cells,ks))
        # Condition on the direction of ONE selected pair. In any
        # cell a given color is a matching of size at most floor(m/2).
        # After consuming a favorable edge this bound decreases by one.
        upper=[]
        for i,k in enumerate(ks):
            if not k: continue
            q=Fraction(1)
            for l,((m,s),n) in enumerate(zip(cells,ks)):
                for j in range(int(l==i),n):
                    q*=Fraction(m//2-j,comb(m-2*j,2))
            upper.append(q)
        total+=ways*min(upper)
    return total<1

table=Counter(); labels=Counter(); survivors=[]; templates=Counter()
for p,w in reps:
    opts=set()
    for j in halves:
        if all(a<=b for a,b in zip(j,p)):
            opts.add(tuple(sorted((m,min(a,m-a)) for a,m in zip(j,p) if 0<a<m)))
    label="open"
    best=max((sum(s for _,s in c) for c in opts),default=-1)
    ordered=sorted(opts,key=lambda c:(-sum(s for m,s in c),c))
    for c in ordered:
        if escape(c,()):
            label="proper-color game"; break
        if collision_bound(c):
            label="monochromatic expectation"; break
    labels[label]+=1
    table[best,label]+=1
    if label=="open":
        survivors.append((p,w))
        best_templates=tuple(c for c in ordered if sum(s for m,s in c)==best)
        templates[best,best_templates[0] if best_templates else ()]+=1
print("balanced 9-histograms:",len(halves),"profiles having balanced quota:",len(profiles))
print("profile orbits by maximum cube size and outcome:",sorted(table.items()))
print("outcomes:",labels,"open labeled profiles:",sum(w for p,w in survivors))
print("open profiles by largest layer:",sorted(Counter(max(p) for p,w in survivors).items()))
print("open templates (maximum slots; (cell size,slot count); number):",sorted(templates.items()))
print("first open profiles in base-3 transverse order:",survivors[:16])
```
