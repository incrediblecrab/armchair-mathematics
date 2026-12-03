```python
from itertools import combinations
from collections import Counter
from math import gcd
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def ball(n,h):
    idx, reps = {}, [0]
    full = (1 << n)-1
    for w in range(h+1):
        for a in combinations(range(n),w):
            x = sum(1 << i for i in a)
            if x in idx:
                continue
            j = len(reps)
            reps.append(x)
            y = x
            while y not in idx:
                idx[y] = j
                y = ((y << 1) & full) | (y >> (n-1))
    row = [[]] + [[idx[y] for i in range(n) if (y := x ^ (1 << i)) in idx]
                   for x in reps[1:]]
    return idx,reps,row

def test(k,u,v,level,idx,reps,row,budget):
    # level specifies the ENTIRE minimum true layer, not just one orbit.
    wt = [-1] + [x.bit_count() for x in reps[1:]]
    color = [-1]*len(reps)
    for i,x in enumerate(reps[1:],1):
        if wt[i]<=k:
            color[i] = int(wt[i]==k and i in level)
    while True:
        changed = False
        for i,ns in enumerate(row[1:],1):
            c = color[i]
            ones = sum(color[j]==1 for j in ns)
            zeros = sum(color[j]==0 for j in ns)
            if ones>u:
                if c==0 or zeros>v:
                    return 'prop'
                if c<0:
                    color[i]=c=1
                    changed=True
            if zeros>v:
                if c==1:
                    return 'prop'
                if c<0:
                    color[i]=c=0
                    changed=True
            if (c==1 and zeros==v) or (c==0 and ones==u):
                for j in ns:
                    if color[j]<0:
                        color[j]=c
                        changed=True
        if not changed:
            break
    top=len(reps)-1
    with Solver(name='cadical195') as sol:
        for i,ns in enumerate(row[1:],1):
            for one,cap in [(0,u),(1,v)]:
                if color[i]==1-one:
                    continue
                guard = [] if color[i]>=0 else ([-i] if one else [i])
                r=cap-sum(color[j]==1-one for j in ns)
                assert r>=0
                ls=[-j if one else j for j in ns if color[j]<0]
                if len(ls)<=r:
                    continue
                mult=Counter(ls)
                for j,m in mult.items():
                    if m>r:
                        sol.add_clause(guard+[-j])
                ls=[j for j in ls if mult[j]<=r]
                if len(ls)<=r:
                    continue
                if len(ls)<=r+2 or r==1 and len(ls)<=8:
                    for z in combinations(ls,r+1):
                        sol.add_clause(guard+[-j for j in z])
                else:
                    enc=CardEnc.atmost(ls,bound=r,top_id=top,encoding=EncType.seqcounter)
                    top=enc.nv
                    for a in enc.clauses:
                        sol.add_clause(guard+a)
        sol.conf_budget(budget)
        ans=sol.solve_limited()
        if ans is True:
            pos={j for j in sol.get_model() if j>0}
            cc=[(j in pos) if c<0 else bool(c) for j,c in enumerate(color)]
            assert all(sum(cc[j]!=cc[i] for j in ns)<=(v if cc[i] else u)
                       for i,ns in enumerate(row[1:],1))
        return {True:'local SAT',False:'UNSAT',None:'budget'}[ans]

def pair_profiles(n):
    # n odd: each true pair-distance contributes exactly two true neighbors
    # to every singleton. Thus for u=4 there are one or two such distances.
    ds=range(1,n//2+1)
    units=[a for a in range(1,n) if gcd(n,a)==1]
    def norm(a):
        return min(a%n,(-a)%n)
    return [p for size in (1,2) for p in combinations(ds,size)
            if p==min(tuple(sorted(norm(a*d) for d in p)) for a in units)]

end=monotonic()+210
for n in [30,33]:
    # Turn 14 ruled out every triple shape except the cosets of the unique
    # subgroup of size three, for the bounds tried below.
    cases=[(3,3,3,('subgroup',))]
    if n==33:
        cases += [(3,2,4,('subgroup',))]
        cases += [(2,4,4,p) for p in pair_profiles(n)]
    for h in [5,6,7]:
        if not cases or monotonic()>end or (h==7 and n==33):
            break
        idx,reps,row=ball(n,h)
        keep=[]
        for k,u,v,p in cases:
            if monotonic()>end:
                break
            if k==3:
                ids={idx[1+(1<<(n//3))+(1<<(2*n//3))]}
            else:
                ids={idx[1+(1<<d)] for d in p}
            a=test(k,u,v,ids,idx,reps,row,12000 if k==3 else 2200)
            print(n,h,k,u,v,p,a,flush=True)
            if a not in ('prop','UNSAT'):
                keep.append((k,u,v,p))
        cases=keep
        del idx,reps,row
```
