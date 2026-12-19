```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Cadical195

# Test the whole |S|=11 stratum, without fixing coordinates. Blue i is
# forced onto the ith red secant. Dualize, with p's dual as line at infinity.
# Any real completion gives a wiring sweep: a triple's three events coincide,
# or the crossing of its two outer starting wires is the MIDDLE event.
# This is only a necessary test; SAT is not a real realization certificate.
def bits(m):
    while m:
        b=m&-m;m-=b
        yield b.bit_length()-1
@lru_cache(None)
def lines(n,T):
    P={1<<i|1<<j for i in range(n) for j in range(i)}
    for m in T:
        for i,j in combinations(bits(m),2):P.remove(1<<i|1<<j)
    return tuple(sorted(P.union(T)))
def packs(L,k=0,used=0):
    yield ()
    for i in range(k,len(L)):
        if not L[i]&used:
            for t in packs(L,i+1,used|L[i]):yield (L[i],)+t
@lru_cache(None)
def table(sizes):
    n=sum(sizes);off=0;groups=[]
    for s in sizes:
        groups.append(tuple(permutations(range(off,off+s))));off+=s
    a=np.asarray([sum(p,()) for p in product(*groups)],dtype=np.uint16)
    z=np.zeros((len(a),1<<n),dtype=np.uint8)
    for i in range(n):z[:,1<<i:2<<i]=z[:,:1<<i]|((1<<a[:,i:i+1]).astype(np.uint8))
    return z
def maps(n,T):
    c=(0,)*n
    while True:
        sig=[(c[i],tuple(sorted(tuple(sorted(c[j] for j in bits(m))) for m in T if m>>i&1))) for i in range(n)]
        ids={v:j for j,v in enumerate(sorted(set(sig)))}
        d=tuple(ids[v] for v in sig)
        if c==d:break
        c=d
    order=sorted(range(n),key=lambda j:c[j]);p=[order.index(i) for i in range(n)]
    def f(m):return sum(1<<p[i] for i in bits(m))
    def inv(m):return sum(1<<order[i] for i in bits(m))
    return f,inv,table(tuple(Counter(c)[i] for i in range(max(c)+1)))
def canon(n,T):
    if not T:return ()
    f,inv,z=maps(n,T);a=np.sort(z[:,[f(m) for m in T]],axis=1)
    for i in range(len(T)):
        if len(a)==1:break
        a=a[a[:,i]==a[:,i].min()]
    return tuple(map(int,a[0]))
def orbitpacks(n,T):
    f,inv,z=maps(n,T);target=sorted(f(m) for m in T)
    if T:z=z[np.all(np.sort(z[:,target],axis=1)==target,axis=1)]
    seen=set()
    for H in packs(lines(n,T)):
        if H in seen:continue
        if H and len(z)>1:
            val=np.unique(np.sort(z[:,[f(m) for m in H]],axis=1),axis=0)
            seen.update(tuple(sorted(inv(int(m)) for m in row)) for row in val)
        yield H
def marked():
    ts={()}
    for n in range(2,8):
        ts={canon(n+1,tuple(m for m in T if m not in H)+tuple(m|1<<n for m in H))
            for T in ts for H in orbitpacks(n,T)}
    for T in sorted(ts):
        for H in sorted(orbitpacks(8,T)):
            S=tuple(m for m in lines(8,T) if m not in H)
            if len(S)==11:yield T,H,S

def solve(T,H,S,budget):
    ids={}; clauses=[]
    def var(*key):
        if key not in ids:ids[key]=len(ids)+2
        return ids[key]
    def add(*c):
        if 1 in c:return
        clauses.append([v for v in c if v!=-1])
    def atmostone(xs):
        for a,b in combinations(xs,2):add(-a,-b)
    R=range(8);B=range(8,19);W=range(19)
    def owner(i,j,r):
        i,j=sorted((i,j))
        if r<8 and (S[i-8]|S[j-8])>>r&1:return -1
        return var("owner",i,j,r)
    for i,j in combinations(B,2):
        vs=[owner(i,j,r) for r in range(9)]
        add(*vs);atmostone([v for v in vs if v!=-1])
    for r in R:add(*(owner(i,j,r) for i,j in combinations(B,2)))
    def par(i,j):
        if i>=8 and j>=8:return owner(i,j,8)
        if i>=8 or j>=8:return -1
        return 1 if any(m>>i&m>>j&1 for m in H) else -1
    def before(i,j):
        return var("order",i,j) if i<j else -var("order",j,i)
    def concur(i,j,k):
        a,b,c=sorted((i,j,k))
        if c<8:return 1 if any(m>>a&m>>b&m>>c&1 for m in T) else -1
        if b<8:return 1 if S[c-8]>>a&S[c-8]>>b&1 else -1
        if a<8:return owner(b,c,a)
        return var("BBB",a,b,c)
    # Choose the cut of the direction circle just before the parallel
    # class of red 0. No ordering within that class is imposed.
    g0=next((m for m in H if m&1),1)
    for i in bits(g0):
        for j in W:
            if not (g0>>j)&1:add(before(i,j))
    # Local order: directed strict comparison of the two event times in
    # the sweep along wire i. Both directions false means coincidence.
    def lt(i,j,k):return var("lt",i,j,k)
    for i,j,k in combinations(W,3):
        add(-before(i,j),-before(j,k),before(i,k))
        add(before(i,j),before(j,k),-before(i,k))
        eq=concur(i,j,k)
        if i>=8:
            for cen in range(9):
                a,b,c=owner(i,j,cen),owner(i,k,cen),owner(j,k,cen)
                for x,y,z in [(a,b,c),(b,c,a),(c,a,b)]:
                    add(-x,-y,z);add(-x,-y,eq);add(-eq,-x,y)
        for a,b,c in ((i,j,k),(j,i,k),(k,i,j)):
            l,h=lt(a,b,c),lt(a,c,b)
            add(-eq,-l);add(-eq,-h);add(eq,l,h);add(-l,-h)
            # A parallel pair's event is at +infinity, later than
            # every finite event. Parallel classes are contiguous initially.
            ab,ac=par(a,b),par(a,c)
            add(-ab,ac,h)
            add(-ac,ab,l)
            add(-ab,ac,-before(a,c),before(b,c))
            add(-ab,ac,before(a,c),-before(b,c))
        # If a,b,c start in this order, nonconcurrence means either
        # ab < ac < bc, or bc < ac < ab. Thus the comparisons along
        # a, b and c below are all equal (also all false on a tie).
        for a,b,c in permutations((i,j,k)):
            g=(-before(a,b),-before(b,c))
            x,y,z=lt(a,b,c),lt(b,a,c),lt(c,a,b)
            add(*g,-x,y);add(*g,-y,z);add(*g,-z,x)
    for pivot in W:
        others=[j for j in W if j!=pivot]
        for a,b,c in permutations(others,3):
            # Transitivity of <= gives a total preorder, including ties.
            add(lt(pivot,b,a),lt(pivot,c,b),-lt(pivot,c,a))
    with Cadical195(bootstrap_with=clauses) as sat:
        sat.conf_budget(budget)
        res=sat.solve_limited()
        if res is True:
            model=set(sat.get_model())
            out=[(i-8,j-8,next(r for r in range(9) if owner(i,j,r) in model))
                 for i,j in combinations(B,2)]
        else:out=None
        return res,sat.accum_stats()["conflicts"],out
start=monotonic();cases=list(marked())
print("abstract marked free-anchor types",len(cases),flush=True)
cases.sort(key=lambda t:(-max(m.bit_count() for m in t[2]),t[0],t[1]))
cnt=Counter();done=[];firstsat=None
for ix,(T,H,S) in enumerate(cases):
    res,n,out=solve(T,H,S,2400)
    cnt[str(res)]+=1
    if res is False:done.append(ix)
    if res and firstsat is None:
        firstsat=(ix,T,H,S,out)
        print("first combinatorial model (NOT real certificate)",firstsat,flush=True)
    if ix<6 or ix%8==0:print(ix,"T,H",T,H,"result",res,"conflicts",n,"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>242:break
print("census",dict(cnt),"UNSAT indices",done,"elapsed",round(monotonic()-start,1))
```
