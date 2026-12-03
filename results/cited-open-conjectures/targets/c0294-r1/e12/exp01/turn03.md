```python
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from math import comb

# How strong a cycle-factor ordering certificate is actually needed?
# If U is a union of factor cycles, twice sum_U(d-8) equals the
# number of forward cut arcs minus the number of backward cut arcs.
W=(0,0,3,6,14,22,30,38,75)
def equal(n,s):
    if not n:
        return 0 if s==0 else 10**8
    q,r=divmod(abs(s),n)
    if q>8 or (q==8 and r): return 10**8
    return (n-r)*W[q]+(r*W[q+1] if r else 0)

def maxcheap(n):
    return max(s for s in range(8*min(n,20-n)+1)
               if equal(n,s)+equal(20-n,s)<75)
@lru_cache(None)
def parts(n,k=3):
    return ((n,),) if n<2*k else ((n,),)+tuple(
        (i,)+p for i in range(k,n//2+1) for p in parts(n-i,i))
@lru_cache(None)
def colors(t):
    return tuple(a for a in product(range(5),repeat=5)
                 if sum(a)==t and 2*max(a)<=t)
def cross(a):
    t=sum(a)
    return t*(20-t)-sum(v*(4-v) for v in a)
def need(a):
    return max(0,(cross(a)-2*maxcheap(sum(a))+1)//2)
print("Hall charge W/75; for an end of size t, maximum affordable |sum x|,",
      "minimum backward arcs needed at cost <1")
for t in range(3,18):
    print(t,maxcheap(t),min(need(a) for a in colors(t)))

# Conditional relaxation: if the backwards arcs between two ordered cycles
# must go from predecessors of one color to successors of that same color,
# their count is <=max_j a_j*b_j. Do NOT assume such an ordering theorem:
# test what it would suffice to prove, including whether the 4-arc coarse
# bound per pair alone would suffice.
@lru_cache(None)
def vectors(t,rem):
    return tuple(a for a in colors(t) if all(u<=v for u,v in zip(a,rem)))
def allocations(lens):
    def rec(i,rem,pref):
        if i==len(lens)-1:
            if rem in colors(lens[i]): yield pref+(rem,)
            return
        for a in vectors(lens[i],rem):
            if i==0 and a!=tuple(sorted(a)): continue
            # Canonicalize colors with identical histories.
            if i and any(a[j]>a[j+1] and all(x[j]==x[j+1] for x in pref)
                         for j in range(4)): continue
            yield from rec(i+1,tuple(v-u for u,v in zip(a,rem)),pref+(a,))
    yield from rec(0,(4,)*5,())

# For a first and last cycle impose the two score-sum constraints together.
@lru_cache(None)
def endcost(t,u,lo,hi):
    return min(equal(t,s)+equal(u,v)+equal(20-t-u,-s-v)
               for s in range(max(-8*t,lo),8*t+1)
               for v in range(-8*u,min(8*u,hi)+1))
def ceilhalf(v): return (v+1)//2

# First check the coarse bound with no color allocations.
def mincross(t):
    return min(cross(a) for a in colors(t))
def orderedparts(n):
    if not n: yield ()
    for v in range(3,n+1):
        for p in orderedparts(n-v): yield (v,)+p
coarse=[]; bylen=Counter()
for lens in orderedparts(20):
    k=len(lens)
    if k==1: continue
    t,u=lens[0],lens[-1]
    d=endcost(t,u,ceilhalf(mincross(t))-4*(k-1),
                  -ceilhalf(mincross(u))+4*(k-1))
    bylen[k]+=1
    if d<75: coarse.append(lens)
print("ordered length types",sorted(bylen.items()),
      "surviving coarse two-end bound",sorted(Counter(map(len,coarse)).items()),flush=True)

# For each end, sharpen max_j a_j*b_j summed over all opposite cycles.
# For fixed first-end colors a, maximize that sum by distributing the
# remaining colors into the specified cycle sizes. This DP is much smaller
# than enumerating all simultaneous color allocations.
@lru_cache(None)
def cap(a,lens,rem):
    if not lens: return 0 if not any(rem) else -10000
    best=-10000
    for b in vectors(lens[0],rem):
        z=tuple(v-u for u,v in zip(b,rem))
        best=max(best,max(u*v for u,v in zip(a,b))+cap(a,lens[1:],z))
    return best
@lru_cache(None)
def endlo(t,others):
    ans=10000
    for a in colors(t):
        if a!=tuple(sorted(a)): continue
        b=cap(a,others,tuple(4-i for i in a))
        ans=min(ans,ceilhalf(cross(a))-b)
    return ans
surv=[]; best=10000
for lens in coarse:
    t,u=lens[0],lens[-1]
    d=endcost(t,u,endlo(t,tuple(sorted(lens[1:]))),
                    -endlo(u,tuple(sorted(lens[:-1]))))
    best=min(best,d)
    if d<75: surv.append(lens)
print("pair-color capacity DP, minimum on coarse survivors",best,"/75;",
      "still uncovered",len(surv),surv[:35],flush=True)

# Independent experiment: on SMALL pairs, test whether the requisite
# ordering follows just by choosing a lexicographically extremal factor.
# Forbid *every* improvement: a Hamilton cycle on the union, or a two-cycle
# cover with a smaller shorter cycle. No theorem about ordered factors is
# used. A SAT witness disproves this particular route to the bound, NOT
# the charge hypothesis. We encode existence of an unfavorable pair:
# at least five arcs each way (one color can supply at most four).
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from time import monotonic
def pairtest(a,b,seconds=12):
    n=a+b
    pool=IDPool()
    V=range(n)
    e={(u,v):pool.id(('e',u,v)) for u in V for v in V if u!=v}
    c={(u,j):pool.id(('c',u,j)) for u in V for j in range(5)}
    cnf=[]
    for u in V:
        cnf.append([c[u,j] for j in range(5)])
        for i,j in combinations(range(5),2): cnf.append([-c[u,i],-c[u,j]])
        for j in range(1,5):
            cnf.append([-c[u,j]]+[c[v,j-1] for v in range(u)])
    for j in range(5):
        cnf+=CardEnc.atmost([c[u,j] for u in V],4,vpool=pool,encoding=EncType.seqcounter).clauses
    for u,v in combinations(V,2):
        f,g=e[u,v],e[v,u]
        cnf.append([-f,-g])
        for i in range(5):
            cnf.extend([[-c[u,i],-c[v,i],-f],[-c[u,i],-c[v,i],-g],
                        [-c[u,i],c[v,i],f,g]])
    succ=tuple(list(range(1,a))+[0]+list(range(a+1,n))+[a])
    base={e[u,succ[u]] for u in V}
    cnf += [[f] for f in base]
    for u in range(a):
        for v in range(a,n):
            cnf.append([-e[u,succ[v]],-e[v,succ[u]]])
    for flip in (False,True):
        lits=[e[v,u] if flip else e[u,v] for u in range(a) for v in range(a,n)]
        if len(lits)<5: return "trivial"
        cnf+=CardEnc.atleast(lits,5,vpool=pool,encoding=EncType.seqcounter).clauses
    def cycle(S,out):
        if len(S)<3: return None
        root=min(S)
        def dfs(path,rem):
            if not rem:
                if root in out[path[-1]]: return path
                return None
            for v in sorted(out[path[-1]]&rem):
                ans=dfs(path+[v],rem-{v})
                if ans: return ans
        return dfs([root],set(S)-{root})
    start=monotonic(); added=0
    with Solver(name='g4',bootstrap_with=cnf) as sl:
        while monotonic()-start<seconds:
            sl.conf_budget(30000)
            sat=sl.solve_limited()
            if sat is None: continue
            if not sat: return ("UNSAT",added)
            model=set(x for x in sl.get_model() if x>0)
            out=[{v for v in V if u!=v and e[u,v] in model} for u in V]
            hc=cycle(V,out)
            cycles=[hc] if hc else []
            if not cycles:
                for s in range(3,a):
                    for S in combinations(V,s):
                        p=cycle(S,out)
                        if not p: continue
                        q=cycle(set(V)-set(S),out)
                        if q:
                            cycles=[p,q]; break
                    if cycles: break
            if not cycles:
                return ("SAT extremal pair",added,
                        tuple(next(j for j in range(5) if c[u,j] in model) for u in V),
                        tuple(sum(1<<v for v in o) for o in out))
            used={e[u,v] for path in cycles for u,v in zip(path,path[1:]+path[:1])}
            sl.add_clause([-x for x in sorted(used-base)]); added+=1
    return ("inconclusive",added)
for a,b in [(3,3),(3,4),(3,5),(4,4),(3,6),(4,5),(3,7),(5,5),(4,6),(3,8)]:
    print("extremal pair",a,b,pairtest(a,b),flush=True)
```
