```python
from itertools import combinations, product
from collections import Counter

# C has a two-vertex cover {0,1} in J. For cover number two,
# an isolated column could never occur in a mask and would be universal.
# A,B,H count leaves adjacent only to 0, only to 1, or to both.
def profiles():
    for A,B,H,e in product(range(7),range(7),range(7),range(2)):
        if A<B or A+B+H+2<6:
            continue
        c=2+A+B+H
        E=([(0,1)] if e else [])+[(0,i) for i in range(2,2+A)]+[(1,i) for i in range(2+A,2+A+B)]
        E += [(j,i) for i in range(2+A+B,c) for j in (0,1)]
        if not E:
            continue
        N=[0]*c
        for u,v in E:
            N[u]|=1<<v
            N[v]|=1<<u
        R=N[0].bit_count()
        if R<2 or R>6 or max(v.bit_count() for v in N)!=R:
            continue
        if any(all(j in edge for edge in E) for j in range(c)):
            continue
        S=(1<<c)-1
        covers=[(1<<i)|(1<<j) for i,j in combinations(range(c),2)
                if all(u in (i,j) or v in (i,j) for u,v in E)]
        if R==2:
            assert len(covers)==1
        masks=sorted({0,*covers,*[1<<i for i in range(c) if any(w>>i&1 for w in covers)]})
        s=c-2
        budget=2*len(E)-4
        def alpha(z):
            sub=[(u,v) for u,v in E if z>>u&1 and z>>v&1]
            if not sub: return z.bit_count()
            return z.bit_count()-(1 if set(sub[0]).intersection(*map(set,sub[1:])) else 2)
        req=[]
        for u,v in E:
            r=s-alpha(S & ~(N[u]|N[v]|(1<<u)|(1<<v)))
            if r>1: # x can supply one vertex but cannot coexist with a Y vertex
                req.append(((1<<u)|(1<<v),r))
        needs=[[(i,max(0,s-alpha(S&~(M|N[i])))) for i in range(c) if M>>i&1] for M in masks]
        lo=[max([M.bit_count()]+[r for _,r in needs[j]]) for j,M in enumerate(masks)]
        cost=[l+2-2*M.bit_count() for M,l in zip(masks,lo)]
        # For R>=3 every full mask contains 0. Every row masked at 0
        # needs R-1 neighbors unmasked at 0. Those unmasked rows are
        # all small, and a J-edge at 0 also forces a clique of R-1
        # in them. Their degree sum alone is <= budget.
        # For R=2 the sole full mask has a crossing J-edge; every full
        # row needs a small neighbor and their degree sum is <= budget.
        cap=(budget//(R-1)-(R-2)) if R>=3 else budget
        if cap<0: continue
        small_or_Q=[i for i,M in enumerate(masks) if (not M&1 if R>=3 else M.bit_count()<2)]
        P=[i for i in range(len(masks)) if i not in small_or_Q]
        assert all(cost[i]>=1 for i in small_or_Q)
        def alloc(ids,cap0,b0):
            if not ids:
                yield ()
                return
            j,*rest=ids
            for z in range(min(cap0,b0//cost[j] if cost[j] else cap0)+1):
                for tail in alloc(rest,cap0-z,b0-z*cost[j]):
                    yield (z,)+tail
        for pv in alloc(P,cap,budget):
            rem=budget-sum(cost[i]*z for i,z in zip(P,pv))
            for qv in alloc(small_or_Q,rem,rem):
                counts=[0]*len(masks)
                for i,z in zip(P+small_or_Q,pv+qv): counts[i]=z
                y=sum(counts)
                if any(sum(z for M,z in zip(masks,counts) if not M>>j&1)<N[j].bit_count() for j in range(c)):
                    continue
                if any(z and (lo[j]>=y or any(sum(t for M,t in zip(masks,counts) if not M>>i&1)<r
                                      for i,r in needs[j])) for j,z in enumerate(counts)):
                    continue
                if any(sum(z for M,z in zip(masks,counts) if not M&uv)<r for uv,r in req):
                    continue
                # Charge the witness clique's internal degrees on top
                # of compulsory incidences from rows masked at vertex i.
                bad=False
                for i in range(c):
                    eligible=[j for j,M in enumerate(masks) if not M>>i&1 and counts[j]]
                    if any(masks[j].bit_count()==2 for j in eligible): continue
                    r=max([0]+[r for uv,r in req if uv>>i&1])
                    used=sum(z*dict(needs[j]).get(i,0) for j,z in enumerate(counts))
                    charge=(used+r*max(0,r-1)
                            +sum(counts[j]*(2-2*masks[j].bit_count()) for j in eligible)
                            +sum(counts[j]*cost[j] for j in range(len(masks)) if j not in eligible))
                    if charge>budget:
                        bad=True
                        break
                if not bad:
                    yield (A,B,H,e),tuple(zip(masks,counts)),y

hist=Counter()
orders=Counter()
for shape,rows,y in profiles():
    hist[shape]+=1
    orders[y]+=1
print("cover-number-two profiles passing necessary inequalities:",sum(hist.values()))
print("counts by (A,B,H,01-edge):",sorted(hist.items()))
print("counts by |Y|:",sorted(orders.items()))

# Cover number one: h>=2 is necessary. For R=h>=3 all full
# masks contain the hub, which needs R unmasked (hence small) rows.
# A hub-edge also forces an (R-1)-clique of small rows.
print("star R>=3 surviving bounds:",
      [R for R in range(3,7) if max(R,(R-1)*(R-2))<=2*R-4])
# When R=2 the budget is zero: every row is full of degree two.
# Distinct masks must have distance <=2, hence all rows form one
# cycle (one mask alone violates the degree bound at a cover vertex).
# For length >=7 the distance->2 pairs connect the cycle (step 3
# at length 7; steps 3 and 4 for length >=8). Thus |Y|<=6.
print("two-edge star: possible cycle lengths",list(range(3,7)))
```
