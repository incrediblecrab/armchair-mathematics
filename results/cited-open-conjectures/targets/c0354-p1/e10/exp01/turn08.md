```python
from math import comb
from functools import cache
from collections import Counter
import time
import numpy as np

start = time.monotonic()
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
def L(n,r):
    return sum(C(n,i) for i in range(r+1))

# Partition the middle cube into affine cosets. This retains cross-trace
# conflicts instead of optimizing every fixed trace independently.
# In particular, if both S and its complement are occupied, both can
# carry only (a,b)=(0,0): their common prefix excess is exactly zero.
d=13
allbits=(1<<d)-1
pr=np.array([[(s&((1<<j)-1)).bit_count() for j in range(14)]
             for s in range(8192)],dtype=np.int16)
J=np.arange(14,dtype=np.int16)
ks=pr[:,-1]; peak=(2*pr-J).max(axis=1)
layers=[(a,b) for a in range(6) for b in range(6-a)]
H=np.array([8192,3172,1588,598,158,26,3172,968,370,112,22,
            1588,370,98,18,598,112,18,158,22,26],dtype=np.int64)
A0,D0=np.array(layers,dtype=np.int16).T
valid=peak[:,None]>=np.maximum(2*A0,2*ks[:,None]+2*D0-13)
assert int(valid.sum())==28382

def anchor(key):
    U,V,j,l=key
    A=A0[None,:]; D=D0[None,:]; K=ks[:,None]
    return (valid&(A<=U)&(D<=V)&(K>=A+U)&(K<=13-D-V)
            &((A<U)|(K>=j))&((D<V)|(K<=l))
            &(pr[:,j,None]>=A+U)&(13-j-K+pr[:,j,None]>=D)
            &(pr[:,l,None]>=A)&(13-l-K+pr[:,l,None]>=D+V))

# An exact local weighted-clique DP on traces. At any one occupied trace
# s take the maxima a,b (not necessarily from the same vertex). All
# future traces t must have a'<=D(s,t)-a and
# b'<=13-|s|-|t|+D(s,t)-b. These two inequalities are necessary AND
# sufficient, because their left sides separate. Take every remaining
# allowable vertex in the rectangle: this cannot hurt any continuation.
# No larger, fictitious (a,b) vertex is used. This also handles a+b<=5.
def solve_group(traces, allow, W, deadline, stats):
    taken=[s for s in traces if allow[s].any()]
    if not taken: return 0
    P=pr[taken]
    M=np.max(P[:,None,:]+P[None,:,:]-J,axis=2)
    Q=M+13-ks[taken,None]-ks[taken][None,:]
    opts=[]
    for s in taken:
        ls=np.flatnonzero(allow[s])
        row=[]
        for a in np.unique(A0[ls]):
            for b in np.unique(D0[ls]):
                sel=ls[(A0[ls]<=a)&(D0[ls]<=b)]
                if len(sel) and A0[sel].max()==a and D0[sel].max()==b:
                    row.append((int(a),int(b),int(W[sel].sum())))
        opts.append(row)
    # Ordering matters only for speed. With 4 or 8 traces a state is
    # a short tuple of small integers, one residual capacity per trace.
    order=sorted(range(len(taken)),key=lambda i:(-len(opts[i]),taken[i]))
    opts=[opts[i] for i in order]
    M=M[order][:,order].tolist(); Q=Q[order][:,order].tolist()
    n=len(opts)
    cap=[(max(a for a,b,w in row),max(b for a,b,w in row)) for row in opts]
    @cache
    def dp(i,state):
        stats[0]+=1
        if not stats[0]%8192 and time.monotonic()>deadline:
            raise TimeoutError
        if i==n: return 0
        # Code 0 = unavailable; 1+6*a+b = allowed coordinate maxima.
        c=state[0]; tail=state[1:]
        val=dp(i+1,tail)
        if not c: return val
        ca,cb=divmod(c-1,6)
        for a,b,w in opts[i]:
            if a>ca or b>cb: continue
            nxt=[]
            for j,old in enumerate(tail,i+1):
                if not old:
                    nxt.append(0); continue
                x,y=divmod(old-1,6)
                x=min(x,M[i][j]-a); y=min(y,Q[i][j]-b)
                nxt.append(1+6*x+y if min(x,y)>=0 else 0)
            val=max(val,w+dp(i+1,tuple(nxt)))
        return val
    val=dp(0,tuple(1+6*a+b for a,b in cap))
    dp.cache_clear()
    return val

# Independent pairwise graph verifier for a few local certificates.
def brute(traces,allow,W):
    vs=[(s,int(i)) for s in traces for i in np.flatnonzero(allow[s])]
    n=len(vs); adj=[0]*n
    for v,(s,i) in enumerate(vs):
        a,b=layers[i]
        for u,(t,j) in enumerate(vs[:v+1]):
            e,f=layers[j]
            ok=int(np.max(pr[s]+pr[t]-J))>=max(a+e,int(ks[s]+ks[t])+b+f-13)
            if u==v: assert ok
            elif ok: adj[u]|=1<<v; adj[v]|=1<<u
    @cache
    def rec(m):
        if not m: return 0
        bit=m&-m; i=bit.bit_length()-1
        return max(rec(m^bit),int(W[vs[i][1]])+rec((m^bit)&adj[i]))
    return rec((1<<n)-1)

def interval(lo,hi):
    return (1<<hi)-(1<<lo)
# All partitions include the complement involution. Contiguous chunks
# straddle the two strongest product splits; interlaced chunks give
# additional partitions on the same vertex set.
def spans(groups):
    v=[0]
    for g in groups: v += [x^g for x in v]
    assert len(set(v))==len(v) and allbits in v
    return tuple(sorted(v))
def cosets(span):
    used=bytearray(8192)
    for s in range(8192):
        if used[s]: continue
        g=tuple(sorted(s^x for x in span))
        for t in g: used[t]=1
        yield g

cases=[
    (3,7,(2,4,7,3)),(6,8,(3,3,8,6)),(2,2,(2,2,7,6)),
    (3,4,(3,3,9,4)),(2,4,(2,3,7,4)),(4,5,(3,3,8,5)),
    (9,12,(3,3,7,6)),(12,16,(3,3,7,6))
]
# First pass: verify and score 4-trace partitions for every test.
# Second pass: use the best 4-trace split and refine its subspace
# to 8 or 16 traces. Larger cosets couple the former optima; their
# certified sum can only decrease. Never count an incomplete partition.
todo=[]
for p,q,key in cases:
    W=np.array([C(p,a)*C(q,b) for a,b in layers],dtype=np.int64)
    allow=anchor(key)&(W[None,:]>0)
    scores=[2*L(p+2*r,r)*L(q+12-2*r,6-r) for r in range(7)]
    r=max(range(7),key=scores.__getitem__); B=scores[r]
    # Only the 2, 4 and 8 most informative XOR directions are used;
    # every bound is for the full anchor, not a random sample.
    j=max(1,min(12,2*r))
    masks=[interval(0,j),interval(0,max(1,min(12,j+1))),
           interval(0,max(1,min(12,(key[2]+key[3])//2)))]
    masks=list(dict.fromkeys(masks))
    todo.append((p,q,key,W,allow,B,masks,[]))

# Precompute per-trace feasible rectangle values once per case.
# The vectorized tables below implement exactly the same recurrence
# as solve_group but avoid constructing options for each of 8192 traces.
def tables(allow,W):
    opt=[]; cap=[]
    for row in allow:
        mask=sum(1<<int(i) for i in np.flatnonzero(row))
        opt.append(mask)
    @cache
    def options(mask):
        ls=[i for i in range(21) if mask>>i&1]
        ans=[]
        for a in sorted({layers[i][0] for i in ls}):
            for b in sorted({layers[i][1] for i in ls}):
                sel=[i for i in ls if layers[i][0]<=a and layers[i][1]<=b]
                if sel and max(layers[i][0] for i in sel)==a and max(layers[i][1] for i in sel)==b:
                    ans.append((a,b,sum(int(W[i]) for i in sel)))
        return tuple(sorted(ans,key=lambda x:-x[2]))
    rows=[options(m) for m in opt]
    return rows

@cache
def paircaps(s,t):
    v=max(int(x)+int(y)-j for j,(x,y) in enumerate(zip(pr[s],pr[t])))
    return v,13-int(ks[s])-int(ks[t])+v

def local(group,rows,stats,deadline):
    v=sorted((s for s in group if rows[s]),key=lambda s:(-len(rows[s]),s))
    n=len(v)
    # Each domain is the entire set of feasible rectangles, plus empty.
    # Precompute how each choice restricts the future domains; merge
    # branches that induce the same future domain, keeping larger gain.
    domains=tuple((1<<len(rows[s]))-1 for s in v)
    trans=[]
    for i,s in enumerate(v):
        entry=[]
        for a,b,w in rows[s]:
            masks=[]
            for t in v[i+1:]:
                A,B=paircaps(min(s,t),max(s,t))
                masks.append(sum(1<<k for k,(x,y,_) in enumerate(rows[t]) if a+x<=A and b+y<=B))
            entry.append((w,tuple(masks)))
        trans.append(entry)
    @cache
    def go(i,dom):
        stats[0]+=1
        if stats[0]%8192==0 and time.monotonic()>deadline: raise TimeoutError
        if not dom: return 0
        mask=dom[0]; tail=dom[1:]
        if not mask: return go(i+1,tail)
        # rows are in nonincreasing weight order.
        if len(dom)==1: return trans[i][(mask&-mask).bit_length()-1][0]
        children={tail:0}
        while mask:
            z=mask&-mask; mask^=z
            w,restrict=trans[i][z.bit_length()-1]
            new=tuple(x&y for x,y in zip(tail,restrict))
            if w>children.get(new,-1): children[new]=w
        ans=0
        for child,w in children.items():
            ub=w+sum(trans[j][(x&-x).bit_length()-1][0] for j,x in enumerate(child,i+1) if x)
            if ub>ans: ans=max(ans,w+go(i+1,child))
        return ans
    ans=go(0,domains)
    go.cache_clear()
    return ans

jobs=[]
for p,q,key,W,allow,B,masks,result in todo:
    rows=tables(allow,W)
    jobs.append((p,q,key,W,allow,B,masks,result,rows))
print("built case tables",len(jobs),flush=True)
def run(span,case,per_test):
    p,q,key,W,allow,B,_,_,rows=case
    deadline=min(start+260,time.monotonic()+per_test)
    total=0; stats=[0]; groups=0
    try:
        for group in cosets(span):
            if time.monotonic()>deadline: raise TimeoutError
            val=local(group,rows,stats,deadline)
            if groups in (0,79) and len(group)<=8:
                assert val==solve_group(group,allow,W,deadline,[0])
                if sum(int(allow[s].sum()) for s in group)<=27:
                    assert val==brute(group,allow,W)
            total+=val; groups+=1
    except TimeoutError:
        print("incomplete",p,q,len(span),groups,"of",8192//len(span),flush=True)
        return None
    return total,stats[0]

for mode in (2,3,4):
    for case in jobs:
        if time.monotonic()-start>252: break
        p,q,key,W,allow,B,masks,result,rows=case
        if mode==2:
            trials=[spans((allbits,m)) for m in masks]
        else:
            prev=[(u,sp) for u,sp in result if len(sp)==1<<(mode-1)]
            if not prev or min(result)[0]<=B: continue
            old=min(prev)[1]
            extra=[interval(0,j) for j in (3,9,2,10,5,7) if interval(0,j) not in old]
            extra+=[0b1010101010101]
            trials=[tuple(sorted(set(old)|{x^m for x in old})) for m in extra[:2]]
        for sp in trials:
            if time.monotonic()-start>252: break
            out=run(sp,case,14 if mode<=3 else 22)
            if out is None: continue
            upper,visits=out
            for u,old in result:
                if set(old)<=set(sp): assert upper<=u
            result.append((upper,sp))
            print("p,q,key,coset size,upper,B,DP states:",
                  p,q,key,len(sp),upper,B,visits,flush=True)
            if upper<=B: break
for p,q,key,W,allow,B,masks,result,rows in jobs:
    if result:
        up,span=min(result)
        print("replay certificate (p,q,anchor,XOR span,upper,B):",p,q,key,span,up,B)
```
