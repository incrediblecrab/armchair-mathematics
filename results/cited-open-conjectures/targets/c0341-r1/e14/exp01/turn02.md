```python
from itertools import combinations
from functools import lru_cache, reduce
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog

C = tuple(range(6))

def darts(f):
    return tuple(zip(f, f[1:] + f[:1]))

def edges(f):
    return frozenset(tuple(sorted(e)) for e in darts(f))

def ears(c, r, n, root=False):
    if r == 1:
        if len(c) == 9:
            yield (c,), n
        return
    pairs = ((0,j) for j in (1,2,3)) if root else combinations(range(len(c)),2)
    for i,j in pairs:
        a,b = c[i:j+1], c[j:] + c[:i+1]
        for s in range(1,r):
            t = r-s
            for p in range(1, min(7*s+3-len(a),7*t+3-len(b))+1):
                h,k = len(a)-1+p, len(b)-1+p
                if min(h,k)<3 or (h-s)%2 or (k-t)%2:
                    continue
                path = tuple(range(n,n+p-1))
                for x,n1 in ears(a+path,s,n+p-1):
                    for y,n2 in ears(b+path[::-1],t,n1):
                        yield x+y,n2

def canonical(fs):
    records = []
    for sign in (1,-1):
        faces = [f[::sign] for f in fs]
        where = {e:(k,i) for k,f in enumerate(faces) for i,e in enumerate(darts(f))}
        outer = C[::sign]
        for j in range(6):
            c = outer[j:]+outer[:j]
            ids,queue,seen,rec = dict(zip(c,range(6))),list(darts(c)),set(),[]
            for e in queue:
                if e not in where:
                    continue
                k,i = where[e]
                if k in seen:
                    continue
                seen.add(k)
                f = faces[k][i:]+faces[k][:i]
                for v in f:
                    if v not in ids:
                        ids[v]=len(ids)
                rec.append(tuple(ids[v] for v in f))
                queue.extend((v,u) for u,v in darts(f))
            assert len(ids)==18 and len(rec)==4
            records.append(tuple(rec))
    return min(records)

outer_edges = edges(C)
survivors = set()
for fs,n in ears(C,4,6,True):
    es = [edges(f) for f in fs]
    if len(outer_edges.union(*es))!=21 or any(15-2*len(outer_edges&e)<9 for e in es):
        continue
    if any(len(x^y)<=6 for x,y in combinations(es,2)):
        continue
    survivors.add(canonical(fs))
survivors = sorted(survivors)
assert len(survivors)==42

masks = tuple(m for m in range(64) if not m & ((m>>1)|((m&1)<<5)))
cols = [(1,)+tuple(m>>i&1 for i in C) for m in masks]+[(7,3,3,3,3,3,3)]
@lru_cache(None)
def det(J):
    if not J:
        return 1
    r = len(J)-1
    return sum((-1 if (r+i)%2 else 1)*cols[j][r]*det(J[:i]+J[i+1:])
               for i,j in enumerate(J) if cols[j][r])

states = set()
for J in combinations(range(18),7):
    d = det(J)
    if not d:
        continue
    z = [0]*18
    for i,j in enumerate(J):
        v = (-1 if i%2 else 1)*det(J[:i]+J[i+1:]+(18,))
        z[j] = v if d>0 else -v
    if min(z)>=0:
        g = reduce(gcd,z,abs(d))
        states.add((abs(d)//g,tuple(a//g for a in z)))
states = sorted(states)
assert len(states)==33

# For each boundary mask enumerate maximal compatible interior independent
# sets. This is lossless for lower-bound marginals: excess occurrences at
# an interior vertex can be deleted without changing any boundary mask.
def families(fs):
    E = set().union(*(edges(f) for f in fs))
    assert {e for e in E if e[1]<6}==outer_edges
    N = [0]*12
    B = [0]*6
    for u,v in E:
        if u>=6:
            N[u-6] |= 1<<(v-6)
            N[v-6] |= 1<<(u-6)
        elif v>=6:
            B[u] |= 1<<(v-6)
    independent = []
    for q in range(4096):
        nb = 0
        for i in range(12):
            if q>>i&1:
                nb |= N[i]
        if not q&nb:
            independent.append((q,q|nb))
    fam = []
    for m in masks:
        free = 4095
        for i in C:
            if m>>i&1:
                free &= ~B[i]
        fam.append(tuple(q for q,dom in independent if not q&~free and not free&~dom))
    return fam

def reconstruct(x):
    fr = [Fraction(float(t)).limit_denominator(10**6) for t in x]
    h = lcm(*(f.denominator for f in fr))
    nums = [f.numerator*(h//f.denominator) for f in fr]
    assert min(nums)>=0
    return nums,h

def solve(fam,d,z):
    support = [j for j in range(18) if z[j]]
    groups = [fam[j] for j in support]
    qlist = tuple(q for group in groups for q in group)
    s = len(qlist)
    eq = np.zeros((len(support),s+1))
    start = 0
    for i,group in enumerate(groups):
        eq[i,start:start+len(group)] = 1
        start += len(group)
    ub = np.ones((12,s+1))
    qa = np.array(qlist,dtype=np.int32)
    for i in range(12):
        ub[i,:s] = -((qa>>i)&1)
    cost = np.zeros(s+1)
    cost[-1] = -1
    sol = linprog(cost,A_ub=ub,b_ub=np.zeros(12),A_eq=eq,
                  b_eq=[z[j] for j in support],method="highs-ds")
    assert sol.success, sol.message

    # Certify BOTH sides of the max-min optimum with integer arithmetic.
    nums,h = reconstruct(sol.x[:s])
    w,_ = reconstruct(-sol.ineqlin.marginals)
    g = reduce(gcd,w)
    assert g>0
    w = tuple(v//g for v in w)
    weight = {q:sum(v for i,v in enumerate(w) if q>>i&1) for q in set(qlist)}
    start = cap = 0
    marg = [0]*12
    for j,group in zip(support,groups):
        xx = nums[start:start+len(group)]
        start += len(group)
        assert sum(xx)==z[j]*h
        cap += z[j]*max(weight[q] for q in group)
        for q,a in zip(group,xx):
            if a:
                for i in range(12):
                    if q>>i&1:
                        marg[i] += a
    assert min(marg)*sum(w)==cap*h
    assert sum(z)==7*d and all(sum(a for a,m in zip(z,masks) if m>>i&1)==3*d for i in C)
    return Fraction(cap,d*sum(w)),d*h,w,cap

totals,scales,worst_by_disk,failed_states = Counter(),Counter(),Counter(),Counter()
failures = []
for k,fs in enumerate(survivors):
    fam = families(fs)
    worst = None
    for j,(d,z) in enumerate(states):
        opt,scale,w,cap = solve(fam,d,z)
        outcome = "fail" if opt<3 else "tight" if opt==3 else "slack"
        totals[d,outcome] += 1
        worst = opt if worst is None else min(worst,opt)
        if opt>=3:
            scales[scale] += 1
        else:
            assert cap<3*d*sum(w)
            failed_states[j] += 1
            failures.append((k,j,opt,w,cap))
    worst_by_disk[worst] += 1

print("42 disks x 33 vertices; exact max-min results by boundary denominator:",sorted(totals.items()))
print("Worst attainable interior marginal on each disk, histogram:",
      [(str(x),n) for x,n in sorted(worst_by_disk.items())])
print("Verified primal lift scales (not necessarily least):",sorted(scales.items()))
print("Failed disk-state pairs:",len(failures),"; affected disks:",len({f[0] for f in failures}))
if failures:
    print("Failure counts by sorted boundary-state index:",sorted(failed_states.items()))
    print("All failure locations as (disk index, state-index bitmask):",
          [(k,sum(1<<j for i,j,*_ in failures if i==k)) for k in sorted({f[0] for f in failures})])
    k,j,opt,w,cap = min(failures,key=lambda f:f[2])
    d,z = states[j]
    print("Worst obstruction: nonagon face cycles",survivors[k],"exterior",C)
    print("Boundary masses (mask,numerator), denominator",d,":",[(m,a) for m,a in zip(masks,z) if a])
    print("Weights on interior vertices 6..17:",w,"weighted capacity numerator",cap,
          "< required",3*d*sum(w),"; best normalized marginal",str(opt))
```
