```python
from itertools import combinations, permutations, product
from collections import Counter

edges = list(combinations(range(4), 2))
at = [[i for i,l in enumerate(edges) if p in l] for p in range(4)]
op = [(i,j) for i,j in combinations(range(6),2) if not set(edges[i]) & set(edges[j])]
perms = [[edges.index(tuple(sorted((p[u],p[v])))) for u,v in edges]
         for p in permutations(range(4))]
def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6

# AG(3,2), all six lines of T allowed, no lines outside T.
# A noncentral plane meeting T in edge i has b=c_i+e, e>=0.
# The two excesses in a group sum to <=g by [edge,E]. The parallel
# plane has weight <=g by [empty,E]. Dropping excess 1 preserves Q
# and can only increase V. We test every reduced unordered pair.
#
# Additional exact necessary tests at p in T: put d=sum_{i through p} c_i.
# A [p,E] witness, after subtracting the individual c_{px} from its
# masses, has nonnegative masses of total R=a-d. For H through p set
# u_H=b_H-sum_{px in H}c_{px}. Then u_H>=0, and H must cover mass >=u_H.
# Through each line px, sum_{H containing px}u_H <= R by [px,E].
# Thus sum_H u_H^2 <= R^2 by multiplying the mass bounds by u_H
# and summing. Also u_H+u_J<=R since H,J through p share a line.
# This works for either orientation of every unordered excess pair.

stats = {g:Counter() for g in (2,3,4,5)}
examples = {g:[] for g in stats}
profiles = []
for c in product(range(5), repeat=6):
    if any(tuple(c[i] for i in perm)<c for perm in perms): continue
    d = tuple(sum(c[i] for i in ix) for ix in at)
    lo = max(*d, *(c[i]+c[j] for i,j in op))
    if lo<=12: profiles.append((c,d,lo))

for g,st in stats.items():
    es = [0]+list(range(2,g+1))
    pairs = [(x,y) for x in es for y in es if x>=y and x+y<=g]
    opts = {w:sorted([(w*(C2(x)+C2(y))+C3(x)+C3(y),
                       3*w*(x*x+y*y)+x**3+y**3, x*x+y*y, x,y)
                      for x,y in pairs],reverse=True) for w in range(5)}
    for c,d,lo in profiles:
        sq = sum(w*w for w in c)
        bc = sum(map(C2,c))
        order = sorted(range(6), key=lambda i:-c[i])
        for h in range(lo,13):
            a = h+g
            bq = C3(a-1)-C3(h)-(g-1)*bc
            bv = a**3-h**3-3*g*sq
            st['central_profiles'] += 1
            st['reduced_profiles'] += len(pairs)**6 * len(es)
            # If V>0 the total excess volume cost is at most bv-1.
            # For each excess its Q penalty satisfies 6g*penalty <= (g-1)*cost.
            if bv<=0 or 6*g*(bq+1)>(g-1)*(bv-1): continue
            R = [a-v for v in d]
            budget = [r*r-(h-v)**2 for r,v in zip(R,d)]
            mx = [0]*4
            chosen = [None]*6
            suffix = [0]*7
            suffix[6] = C3(g)
            for k in reversed(range(6)):
                suffix[k] = suffix[k+1]+opts[c[order[k]]][0][0]
            def search(k,q,v,top):
                if q>=suffix[k] or v<=0 or 6*g*(q+1)>(g-1)*(v-1): return
                if k==6:
                    for e in es:
                        if e+top>a: continue
                        Q,V = q-C3(e),v-e**3
                        if Q<0<V:
                            st['unexcluded'] += 1
                            if len(examples[g])<8:
                                examples[g].append((c,h,a,tuple(chosen),e,Q,V))
                    return
                i = order[k]
                u,w = edges[i]
                mu,mw = mx[u],mx[w]
                for pen,cost,s,x,y in opts[c[i]]:
                    if q-pen>=suffix[k+1]: break
                    if v<=cost or s>min(budget[u],budget[w]): continue
                    if x+mu>R[u] or x+mw>R[w] or c[i]+x+top>a: continue
                    budget[u]-=s; budget[w]-=s
                    mx[u]=max(mu,x); mx[w]=max(mw,x)
                    chosen[i]=(x,y)
                    search(k+1,q-pen,v-cost,max(top,c[i]+x))
                    budget[u]+=s; budget[w]+=s
                    mx[u]=mu; mx[w]=mw
            search(0,bq,bv,0)
    print("g",g,"central",st['central_profiles'],"reduced",st['reduced_profiles'],
          "unexcluded Q<0<V",st['unexcluded'],"examples",examples[g],flush=True)
```
