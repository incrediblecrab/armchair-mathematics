```python
from pathlib import Path
from collections import Counter
from functools import lru_cache
import hashlib, json, math, time

start = time.monotonic()
root = Path("/tmp/seven-walsh-chambers-zzcv0m9v")
src = root / "chambers.jsonl"
if src.exists():
    rows = [(int(k,16),tuple(ms)) for k,_,_,ms,_ in map(json.loads,src.open())]
else:
    import numpy as np
    from scipy.optimize import linprog, OptimizeWarning
    import warnings
    warnings.filterwarnings("ignore",category=OptimizeWarning)
    root.mkdir(exist_ok=True)
    tails = np.array([[(s>>i).bit_count() for i in range(7)] for s in range(128)])
    down = [sum(1<<t for t in range(128) if np.all(tails[t]<=tails[s])) for s in range(128)]
    up = [sum(1<<t for t in range(128) if down[t]>>s&1) for s in range(128)]
    def walk(pool,K=0,ms=()):
        yield K,ms
        while pool:
            bit=pool&-pool; s=bit.bit_length()-1; pool^=bit
            yield from walk(pool&~up[s],K|down[s],ms+(s,))
    rows=[]
    for k,ms in walk(2**128-1):
        if not k: continue
        mi=[s for s in range(128) if not k>>s&1 and not (down[s]^(1<<s))&~k]
        if mi:
            H=(tails[mi,None,:]-tails[np.array(ms)[None,:],:]).reshape(-1,7)
            lp=linprog(np.ones(7),A_ub=-H,b_ub=-np.ones(len(H)),method="highs-ds",options={"threads":1})
            if not lp.success: continue
        rows.append((k,ms))
assert hashlib.sha256(b"".join(k.to_bytes(16,"little") for k,_ in rows)).hexdigest()=="cec9f60d8a13e649e1b03eb7e472f352e2df461fa4360dea06918c7af4421f1f"
(root/"keys.json").write_text(json.dumps([(hex(k),ms) for k,ms in rows]))

# For a effective inputs, the unconstrained box oracle max_{|f|<=1} L_r(f)
# is attained by a homogeneous threshold. Its positive masks form a catalog
# ideal containing exactly one member of each complementary pair. Conversely
# every such ideal is homogeneous: its realizing costs separate complements.
W = {}
for a in range(1,8):
    N=1<<a; full=(1<<N)-1
    cuts=sorted({k&full for k,_ in rows if (k&full).bit_count()==N//2})
    W[a]=sorted({tuple(sum(1-2*((s>>i)&1) for s in range(N) if k>>s&1) for i in range(a))
                 for k in cuts if all(((k>>s)^(k>>(N-1-s)))&1 for s in range(N//2))})
    assert all(list(w)==sorted(w) and min(w)>=0 for w in W[a])
print("sorted homogeneous threshold vectors by arity:",[len(W[a]) for a in range(1,8)])

# For a mixture of cost masks, Q_i/den is its inclusion marginal.
# Move numerator weight across zero-Q gaps to the right, then pool adjacent
# blocks whose ratios w/Q decrease. Both operations upper bound w dot r for
# nondecreasing r. On the final blocks Cauchy gives den * sum(B^2/Q).
# Every comparison below is integral, including the final energy check.
@lru_cache(None)
def coverage(a,Q,den):
    L=math.lcm(*range(1,1+sum(Q))) if sum(Q) else 1
    pay=[0]+[L//v for v in range(1,sum(Q)+1)]
    cap=(1<<(2*a-2))*L
    ans=0
    for j,w in enumerate(W[a]):
        stack=[]; b=0
        for wi,v in zip(w,Q):
            b+=wi
            if not v: continue
            while stack and stack[-1][0]*v>b*stack[-1][1]:
                h,u=stack.pop(); b+=h; v+=u
            stack.append((b,v)); b=0
        if b==0 and den*sum(h*h*pay[u] for h,u in stack)<=cap:
            ans|=1<<j
    return ans

@lru_cache(None)
def one(a,s):
    return coverage(a,tuple((s>>i)&1 for i in range(a)),1)

@lru_cache(None)
def two(a,s,t):
    m=0
    for l,h in [(1,1),(1,3),(3,1),(1,2),(2,1)]:
        Q=tuple(l*((s>>i)&1)+h*((t>>i)&1) for i in range(a))
        m |= coverage(a,Q,l+h)
    return m

counts=Counter(); group=Counter(); oddgroups=Counter()
records=[]
for K,ms in rows:
    a=sum((K>>(1<<i))&1 for i in range(7))
    if not a:
        counts["trivial"]+=1
        continue
    allw=(1<<len(W[a]))-1
    got=0
    for s in ms: got|=one(a,s)
    if got==allw:
        counts["single mask"]+=1
        continue
    for j,s in enumerate(ms):
        for t in ms[j+1:]:
            got|=two(a,s,t)
            if got==allw: break
        if got==allw: break
    if got==allw:
        counts["two-mask mixtures"]+=1
        continue
    counts["remaining"]+=1
    d=max(s.bit_count() for s in ms)
    group[a,d]+=1
    odd=K&sum(1<<s for s in range(1<<a) if s.bit_count()%2)
    oddgroups[a,odd]+=1
    records.append((hex(K),a,hex(allw^got)))
(root/"unconditional-residual.json").write_text(json.dumps(records))
(root/"threshold-numerators.json").write_text(json.dumps(W))
print("exact chamber counts:",dict(counts))
print("remaining counts by (effective arity,degree):",sorted(group.items()))
print("distinct remaining odd ideals by arity:",dict(Counter(a for a,k in oddgroups)))
print("time:",round(time.monotonic()-start,1))
```
