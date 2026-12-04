```python
from math import comb
from time import monotonic
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

start = monotonic()
pc = int.bit_count

def kat(m,t):
    d = m - (m-t)%2
    return (1 << (m-d))*sum(comb(d,j) for j in range((d-t)//2+1))

P = max(kat(m,2)*kat(36-m,6) for m in range(2,31))
def bench(x):
    a,z,b = x
    return a <= pc(z & 7) and b <= 11-pc(z & 24)
def wt(x):
    return comb(5,x[0])*comb(26,x[2])

ideals = [[y for y in range(32) if pc(y)==pc(z) and all(
    pc(y & ((1<<h)-1)) >= pc(z & ((1<<h)-1)) for h in range(1,6))]
    for z in range(32)]
di = np.array([[min(pc(x&y) for x in s for y in t) for t in ideals]
               for s in ideals],dtype=np.int16)
du = np.array([[min(5-pc(x|y) for x in s for y in t) for t in ideals]
               for s in ideals],dtype=np.int16)
allcells = [(a,z,b) for a in range(6) for z in range(32) for b in range(27)]
C = [(a,z,b) for a,z,b in allcells
     if max(0,5-2*a)+int(di[z,z])+max(0,2*b-26)>=2
     and max(0,2*a-5)+int(du[z,z])+max(0,26-2*b)>=6]
a,z,b = np.array(C,dtype=np.int16).T
aa,bb = a[:,None]+a,b[:,None]+b
bad = ((np.maximum(0,5-aa)+di[z[:,None],z]+np.maximum(0,bb-26)<2) |
       (np.maximum(0,aa-5)+du[z[:,None],z]+np.maximum(0,26-bb)<6))
groups = {}
for k,row in enumerate(np.packbits(bad,axis=1,bitorder="little")):
    x = C[k]
    groups.setdefault((bench(x),x[0]>pc(x[1]&7),row.tobytes()),[]).append(k)
G = list(groups.values())
rep = [s[0] for s in G]
bad = bad[np.ix_(rep,rep)]
assert not bad.diagonal().any() and np.array_equal(bad,bad.T)
N = [int.from_bytes(r.tobytes(),"little") for r in np.packbits(bad,axis=1,bitorder="little")]
W = np.array([sum(wt(C[k]) for k in s) for s in G],dtype=np.int64)
A = np.array([bench(C[k]) for k in rep])
pin = [j for j,k in enumerate(rep) if C[k][0]>pc(C[k][1]&7)]
assert int(W[A].sum())==P==4305482709
mins = []
for i in sorted(pin,key=lambda v:(N[v].bit_count(),v)):
    if not any((N[j] & ~N[i])==0 for j in mins):
        mins.append(i)
# In a globally maximal solution, absence of i implies absence of every
# vertex in sup[i]. This remains valid after partitioning into pin branches.
sup = np.array([[(n & ~m)==0 for m in N] for n in N],dtype=bool)
mins.sort(key=lambda i:-int(W[sup[i] & ~A].sum()))

def cut(v):
    ins = np.flatnonzero(v & ~A)
    old = np.flatnonzero(v & A)
    x,y = np.nonzero(bad[np.ix_(ins,old)])
    l,r = len(ins),len(old)
    s,t = l+r,l+r+1
    caps = np.r_[W[ins],W[old],np.minimum(W[ins[x]],W[old[y]])+1]
    assert int(caps.max(initial=0)) < 2**31
    cap = csr_matrix((caps.astype(np.int32),
                     (np.r_[np.full(l,s),l+np.arange(r),x],
                      np.r_[np.arange(l),np.full(r,t),l+y])),shape=(t+1,t+1))
    flow = maximum_flow(cap,s,t)
    residual = cap-flow.flow
    residual.eliminate_zeros()
    assert residual.data.min(initial=0)>=0
    reach = np.zeros(t+1,dtype=bool)
    reach[breadth_first_order(residual,s,directed=True,return_predecessors=False)] = True
    assert not reach[t]
    chosen = np.r_[ins[reach[:l]],old[~reach[l:l+r]]]
    upper = int(W[chosen].sum())
    assert upper == int(W[v].sum())-int(flow.flow_value)
    assert not bad[np.ix_(ins[reach[:l]],old[~reach[l:l+r]])].any()
    return upper,chosen

def certificate(chosen):
    T = [C[k] for i in chosen if not A[i] for k in G[i]]
    # Independently use ranks and maximum possible union to recover the
    # minimum intersection; compute the minimum common omission separately.
    def raw(x,y):
        a,z,b = x
        c,t,d = y
        ranks = (5-a+pc(z)+b)+(5-c+pc(t)+d)
        maxunion = min(5,10-a-c)+pc(z|t)+min(26,b+d)
        maxunion_complements = min(5,a+c)+(5-pc(z&t))+min(26,52-b-d)
        return 36-maxunion_complements,36-maxunion
    keep = [x for x in allcells if bench(x) and all(
        (lambda m:m[0]>=2 and m[1]>=6)(raw(x,y)) for y in T)]
    F = T+keep
    mi,mu = 36,36
    for j,x in enumerate(F):
        for k in range(j+1):
            h,u = raw(x,F[k])
            mi,mu = min(mi,h),min(mu,u)
    size = sum(map(wt,F))
    assert mi>=2 and mu>=6 and size>P
    def encode(S):
        d = {}
        for a,z,b in S:
            d[a,z] = d.get((a,z),0) | (1<<b)
        return [(a,z,hex(v)) for (a,z),v in sorted(d.items())]
    print("WITNESS size, benchmark, gain, both minima",size,P,size-P,mi,mu)
    print("T (a,z,b-mask)",encode(T))
    print("A minus actual neighborhood (a,z,b-mask)",encode(keep),flush=True)

avail = np.ones(len(G),dtype=bool)
roots = []
first_closed = []
for j,i in enumerate(mins):
    v = avail & ~bad[i]
    upper,chosen = cut(v)
    if upper>P:
        roots.append((j,v,upper,chosen))
    else:
        first_closed.append(upper)
    avail &= ~sup[i]
no_pin, _ = cut(avail)
assert no_pin==P and [r[0] for r in roots]==[0,4]
print("P, no-pin upper, initially closed pin count and largest upper:",
      P,no_pin,len(first_closed),max(first_closed),flush=True)

def search(j,v,upper,chosen):
    stack = [(v,upper,chosen,0)]
    ct = Counter()
    leafmax = -1
    deepest = 0
    while stack:
        if monotonic()-start > 265:
            print("UNFINISHED root",j,"stats",dict(ct),"queued",len(stack),
                  "largest queued upper",max(s[1] for s in stack),flush=True)
            return "unfinished"
        v,upper,chosen,depth = stack.pop()
        ct["nodes"] += 1
        deepest = max(deepest,depth)
        if upper<=P:
            ct["cut_leaves"] += 1
            leafmax = max(leafmax,upper)
            continue
        ins = chosen[~A[chosen]]
        edges = bad[np.ix_(ins,ins)]
        active = edges.any(axis=1)
        if not active.any():
            certificate(chosen)
            return "witness"
        # Pick an endpoint of a conflict in the current optimizer. In its
        # inclusion child the other endpoint (and all its conflicts with
        # the chosen endpoint) are excluded. The two children are disjoint.
        opts = ins[active]
        inloss = edges[active] @ W[ins]
        outloss = sup[np.ix_(opts,chosen)] @ W[chosen]
        scores = np.lexsort((opts, np.maximum(inloss,outloss),
                             np.minimum(inloss,outloss)))
        # Strong branching: score a few alternatives by their actual cuts.
        best = None
        for k in scores[-4:][::-1]:
            i = int(opts[k])
            children = []
            for v2 in (v & ~sup[i],v & ~bad[i]):
                u2,c2 = cut(v2)
                ct["trial_cuts"] += 1
                assert u2<=upper
                children.append((v2,u2,c2,depth+1))
            us = [s[1] for s in children]
            score = (sum(u>P for u in us),max(us),min(us))
            if best is None or score<best[0]:
                best = (score,children)
            if score[0]==0:
                break
        stack.extend(sorted(best[1],key=lambda s:-s[1]))
    print("CLOSED root",j,"nodes",ct["nodes"],"cut leaves",ct["cut_leaves"],
          "trial cuts",ct["trial_cuts"],"max depth",deepest,
          "largest leaf upper",leafmax,flush=True)
    return "closed"

for root in reversed(roots):
    result = search(*root)
    if result!="closed":
        break
else:
    print("EXHAUSTED: exact full-cell optimum",P,"maximum gain",0,flush=True)
print("seconds",round(monotonic()-start,2),flush=True)
```
