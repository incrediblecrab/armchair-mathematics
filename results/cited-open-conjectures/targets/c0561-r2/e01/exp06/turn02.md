```python
from itertools import product, combinations_with_replacement
from math import comb, prod
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

# Sharpen the few-block search by decomposing each orbit weight into
# positive weights of centered boxes. In a box j <= f <= m-j the
# translated antichain f-j has residual capacities h=m-2j and VC <=
# q=d-sum(j): to lift a shattered probe, reserve j extra probe points
# and j extra padding points per block, always taking j of those 2j.
@lru_cache(None)
def rank(h,q):
    if q < 0:
        return 0
    if not h:
        return int(q == 0)
    return sum(rank(h[:-1],q-x) for x in range(min(q,h[-1])+1))

def centered_boxes(m,d):
    for j in product(*(range(a//2+1) for a in m)):
        q = d-sum(j)
        if q < 0:
            continue
        h = tuple(sorted(a-2*x for a,x in zip(m,j) if a>2*x))
        mult = prod(comb(a,x)-(comb(a,x-1) if x else 0) for a,x in zip(m,j))
        yield h,q,mult

# For an unweighted count-vector antichain, deleting any one coordinate
# is injective. Its projection still has VC <= q. Compress each coordinate
# fiber with L levels to {0,...,L-1}. This never adds a shattered probe:
# realizing the full trace in that coordinate needs L>=s_i+1, and then
# the original fiber hits every window [t_i,t_i+h_i-s_i], since only s_i
# levels are outside it. Thus the compressed downset lies in ranks <=q.
# If the deleted capacity is >=q, the number of such projected vectors
# is exactly rank(h,q). This shortcut includes all two-marker/two-block
# cases with n>=2d+2, even after passing to centered boxes.
def elementary(h,q):
    return not h or max(h)>=q or rank(h,q)==rank(h,sum(h)//2)

def run_local(h,q,budget):
    deadline = monotonic()+budget
    goal = rank(h,q)
    V = [v for v in product(*(range(a+1) for a in h))
         if sum(min(x,a-x) for x,a in zip(v,h))<=q]
    N = len(V)
    allbits = (1<<N)-1
    v = np.array(V,dtype=np.int16)
    less = (v[:,None,:]<=v[None,:,:]).all(axis=2)
    np.fill_diagonal(less,False)
    bits = [1<<i for i in range(N)]
    def tomask(x):
        return sum(bits[i] for i in np.flatnonzero(x))
    def indices(x):
        while x:
            t = x & -x
            yield t.bit_length()-1
            x -= t
    one = {}
    for i,a in enumerate(h):
        for lo in range(a+1):
            for hi in range(lo,a+1):
                one[i,lo,hi]=tomask((v[:,i]>=lo)&(v[:,i]<=hi))
    def window(s,t):
        b=allbits
        for i,a in enumerate(h):
            b &= one[i,t[i],t[i]+a-s[i]]
        return b
    def minimal(bs):
        out=[]
        for b in sorted(set(bs),key=lambda b:(b.bit_count(),b)):
            if not any((a&b)==a for a in out):
                out.append(b)
        return out
    probes=[]
    for s in product(*(range(a+1) for a in h)):
        if sum(s)!=q+1:
            continue
        bs = {window(s,t) for t in product(*(range(x+1) for x in s))}
        if 0 not in bs:
            probes.append((s,minimal(bs)))
    probes.sort(key=lambda z:len(z[1]))
    memo=set()
    nodes=0
    def visit(P):
        nonlocal nodes
        if monotonic()>deadline:
            raise TimeoutError
        if P in memo or P.bit_count()<=goal:
            return None
        nodes+=1
        ids=np.fromiter(indices(P),dtype=int)
        adj=less[np.ix_(ids,ids)]
        mt=maximum_bipartite_matching(csr_matrix(adj),perm_type="column")
        front=mt<0
        width=int(front.sum())
        if width>goal:
            back=np.full(len(ids),-1,dtype=int)
            back[mt[~front]]=np.flatnonzero(~front)
            L=front.copy()
            R=np.zeros(len(ids),dtype=bool)
            while front.any():
                newR=adj[front].any(axis=0)&~R
                R |= newR
                a=back[newR]
                assert np.all(a>=0)
                front=np.zeros(len(ids),dtype=bool)
                front[a]=True
                front &= ~L
                L |= front
            I=ids[L&~R]
            assert len(I)==width and not less[np.ix_(I,I)].any()
            A=sum(bits[i] for i in I)
            split=None
            for s,bs in probes:
                if all(A&b for b in bs):
                    ds=minimal(P&b for b in bs)
                    key=(len(ds),-min((b&A).bit_count() for b in ds))
                    if split is None or key<split[0]:
                        split=(key,ds)
            if split is None:
                return [V[i] for i in I]
            for b in split[1]:
                got=visit(P&~b)
                if got is not None:
                    return got
        memo.add(P)
        return None
    try:
        witness=visit(allbits)
        return ("verified" if witness is None else "local obstruction"),nodes,witness
    except TimeoutError:
        return "unfinished",nodes,None

start=monotonic()
skip={(6,6,6),(2,8,8)}
jobs=[]
for n in range(10,25):
    for k in (2,3,4):
        for m in combinations_with_replacement(range(1,n),k):
            if sum(m)!=n or m in skip:
                continue
            if n>18 and k==4 and not (m[0]==1 or m[-1]-m[0]<=2):
                continue
            for d in range(4,(n-2)//2+1):
                jobs.append((m,d))

required={}
keys=set()
for m,d in jobs:
    terms=list(centered_boxes(m,d))
    assert sum(c*rank(h,q) for h,q,c in terms)==comb(sum(m),d)
    need=frozenset((h,q) for h,q,c in terms if not elementary(h,q))
    required[m,d]=need
    keys.update(need)

result={}
stat=Counter()
wits=[]
firstactual=None
for h,q in sorted(keys,key=lambda z:(len(z[0]),sum(z[0]),z[1],z[0])):
    if monotonic()-start>242:
        break
    outcome,nodes,F=run_local(h,q,1.0 if len(h)<=3 else .55)
    result[h,q]=outcome
    stat[len(h),outcome]+=1
    stat["nodes"]+=nodes
    if F is not None:
        size=sum(prod(comb(a,x) for a,x in zip(h,f)) for f in F)
        if len(wits)<4:
            wits.append((h,q,len(F),rank(h,q),size,comb(sum(h),q),F))
        if size>comb(sum(h),q):
            cert=[]
            for s in product(*(range(a+1) for a in h)):
                if sum(s)==q+1:
                    t=next(t for t in product(*(range(x+1) for x in s))
                           if not any(all(y<=x<=y+a-z for x,y,a,z in zip(f,t,h,s))
                                      for f in F))
                    cert.append((s,t))
            firstactual=(h,q,size,comb(sum(h),q),F,cert)
            break

summary=Counter()
unresolved=[]
for (m,d),need in required.items():
    states={result.get(z,"unvisited") for z in need}
    status=("projection alone" if not need else "certified by window search"
            if states=={"verified"} else "upper bound unresolved")
    summary[sum(m),status]+=1
    if status=="upper bound unresolved":
        unresolved.append((m,d))
print("parameter jobs",len(jobs),"distinct nontrivial residual problems",len(keys),
      "attempted",len(result),"local search stats",dict(stat))
for n in range(10,25):
    print(n,*(summary[n,s] for s in ("projection alone","certified by window search",
                                      "upper bound unresolved")))
print("columns: n, exact extremum by projection/width, additional exact extrema by windows, unresolved")
print("first unresolved original parameters:",unresolved[:15])
print("first failures, if any, of the STRONGER UNWEIGHTED local bound:",wits)
print("actual conjecture counterexample:",firstactual)
```
