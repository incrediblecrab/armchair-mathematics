```python
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, isqrt, prod
from time import monotonic
import numpy as np

end = monotonic() + 263
sizes = (25775, 25777, 28275, 31445)
L = max(sizes)
isp = bytearray(b"\1")*(L+1)
isp[:2] = b"\0\0"
for p in range(2,isqrt(L)+1):
    if isp[p]:
        isp[p*p::p] = bytes((L-p*p)//p+1)
P = [p for p in range(2,L+1) if isp[p]]
RAD = 192
OFF = RAD+1

class Limit(Exception):
    pass

def stages(n):
    s = n//2
    stages = []
    # The low mask is the flip from sigma_k=(-1)^k. Index OFF+d is
    # the flip at k=s-d. For the primes used here these regions are disjoint.
    for j in (1,2):
        seq = []
        for p in reversed(P[bisect_right(P,(n-RAD-1)//j):bisect_right(P,n//j)]):
            r = n-j*p
            a = [((-1)**k*comb(r,k))%p for k in range(r+1)]
            b = [v*(r-2*k)**2%p for k,v in enumerate(a)]
            D = {k:(a[k],b[k]) for k in range(r+1)}
            if j==2:
                for k in range(r//2+1):
                    D[OFF+r//2-k] = (-2*a[k]%p,-2*b[k]%p)
            target = tuple(sum(v[i] for v in D.values())*((p+1)//2)%p for i in (0,1))
            D.pop(0)
            seq.append((j,p,r,D,target))
        stages.append(seq)
    return stages

def prepare(stage,known,N):
    j,p,r,D,(x,y) = stage
    groups = defaultdict(list)
    for k,(a,b) in D.items():
        if k in known:
            continue
        if ((-a)%p,(-b)%p)<(a,b):
            x -= a
            y -= b
            a,b = -a%p,-b%p
            groups[a,b].append(-k)
        else:
            groups[a,b].append(k)
    items = sorted(((tuple(g),a,b) for (a,b),g in groups.items()),
                   key=lambda z:(-len(z[0]),z))
    A,B = [],[]
    l=h=1
    for z in items:
        d = len(z[0])+1
        if l <= N*h and l*d<=2800000:
            A.append(z)
            l *= d
        else:
            B.append(z)
            h *= d
    return (l+N*h,l,h),A,B,(x%p,y%p)

def residues(items,p):
    x = np.zeros(1,dtype=np.int64)
    y = np.zeros_like(x)
    for g,a,b in items:
        i = np.arange(len(g)+1,dtype=np.int64)[:,None]
        x = ((x+i*a)%p).ravel()
        y = ((y+i*b)%p).ravel()
    return x,y

def targets(states,known,D,p,xy):
    touched = sorted(known.intersection(D))
    if not touched:
        return np.full(len(states),xy[0]*p+xy[1],dtype=np.int64)
    nb = touched[-1]//8+1
    # There may also be higher bits not relevant to this stage.
    full = max(nb,(max(states).bit_length()+7)//8)
    data = np.frombuffer(b''.join(m.to_bytes(full,'little') for m in states),
                         dtype=np.uint8).reshape(len(states),full)
    x = np.full(len(states),xy[0],dtype=np.int64)
    y = np.full(len(states),xy[1],dtype=np.int64)
    for block in sorted({k//8 for k in touched}):
        f = np.zeros(256,dtype=np.int64)
        h = np.zeros_like(f)
        for i in range(8):
            k = 8*block+i
            if k not in known or k not in D:
                continue
            a,b = D[k]
            bit = ((np.arange(256)>>i)&1)
            f += a*bit
            h += b*bit
        x -= f[data[:,block]]
        y -= h[data[:,block]]
    return (x%p)*p+y%p

def decoder(items):
    radix = []
    for group,_,_ in items:
        negative = sum(1<<abs(k) for k in group if k<0)
        cols = []
        for j in range(len(group)+1):
            cols.append(tuple(negative ^ sum(1<<abs(k) for k in v)
                              for v in combinations(group,j)))
        radix.append(cols)
    @lru_cache(12000)
    def decode(i):
        choices = []
        for col in radix:
            i,j = divmod(i,len(col))
            choices.append(col[j])
        number = prod(map(len,choices))
        if number>650000:
            raise Limit(("orbit",number))
        out = [0]
        for opts in choices:
            out = [a|b for a in out for b in opts]
        return out
    return decode

def extend(states,known,stage,local):
    j,p,r,D,xy = stage
    target = targets(states,known,D,p,xy)
    if set(D)<=known:
        return [states[i] for i in np.flatnonzero(target==0).tolist()]
    uq,inv,counts = np.unique(target,return_inverse=True,return_counts=True)
    order_targets = np.argsort(inv)
    starts = np.cumsum(counts)-counts
    cost,A,B,adjust = prepare(stage,known,len(uq))
    if max(cost[1:])>2800000 or cost[0]>42000000:
        raise Limit(("join cost",cost))
    shiftx,shifty = adjust[0]-xy[0],adjust[1]-xy[1]
    x,y = residues(A,p)
    keys = x*p+y
    order = np.argsort(keys)
    keys = keys[order]
    x,y = residues(B,p)
    left,right = decoder(A),decoder(B)
    out = []
    batch = max(1,100000//len(x))
    for pos in range(0,len(uq),batch):
        if monotonic()>local:
            raise Limit("time")
        part = uq[pos:pos+batch]
        want = (((part[:,None]//p+shiftx-x)%p)*p+
                 (part[:,None]%p+shifty-y)%p).ravel()
        idx = np.searchsorted(keys,want)
        hit = np.flatnonzero(keys[np.minimum(idx,len(keys)-1)]==want)
        hi = np.searchsorted(keys,want[hit],side='right')
        for z,lo,bound in zip(hit.tolist(),idx[hit].tolist(),hi.tolist()):
            par,codeB = divmod(z,len(x))
            par += pos
            rs = right(codeB)
            for codeA in order[lo:bound].tolist():
                ls = left(codeA)
                count = len(ls)*len(rs)*int(counts[par])
                if len(out)+count>650000:
                    raise Limit(("expanded prefix count",len(out)+count))
                additions = [a|b for a in ls for b in rs]
                for h in order_targets[starts[par]:starts[par]+counts[par]].tolist():
                    m = states[h]
                    out.extend(m|v for v in additions)
    return out

def run(n,local):
    seq = stages(n)
    print("n",n,"first upper primes (Q,r)",[(s[1],s[2]) for s in seq[0][:7]],
          "first center primes (p,r)",[(s[1],s[2]) for s in seq[1][:5]],flush=True)
    known = {0}
    states = [0]
    trace = []
    while monotonic()<local:
        choices = []
        for side in range(2):
            if seq[side]:
                s = seq[side][0]
                cost,_,_,_ = prepare(s,known,len(states))
                choices.append((cost[0],side,s))
        if not choices:
            break
        reasons = []
        for _,side,stage in sorted(choices):
            try:
                new = extend(states,known,stage,local)
            except Limit as e:
                reasons.append((stage[:3],e.args[0]))
                continue
            states = new
            seq[side].pop(0)
            known.update(stage[3])
            trace.append((*stage[:3],len(known),len(states)))
            break
        else:
            return False,trace,reasons
        if not states:
            return True,trace,[]
    return False,trace,["time or radius"]

# Check complete orbit expansions (including opposite residue columns)
# against direct assignment enumeration, not just against a solution count.
from random import Random
rng = Random(82913)
for _ in range(30):
    g = 10
    p = rng.choice((3,7,17,31))
    D = {k:(rng.randrange(p),rng.randrange(p)) for k in range(1,g+1)}
    xy = (rng.randrange(p),rng.randrange(p))
    known = {0,1,3,5}
    states = [sum(1<<k for j,k in enumerate((1,3,5)) if (z>>j)&1)
              for z in range(8)]
    got = extend(states,known,(1,p,g,D,xy),end)
    assert sorted(got)==[m for m in range(0,1<<(g+1),2)
                         if all(sum(v[i] for k,v in D.items() if (m>>k)&1)%p==xy[i]
                                for i in (0,1))]

for i,n in enumerate(sizes):
    if monotonic()>=end:
        break
    ok,trace,limits = run(n,min(end,monotonic()+(end-monotonic())/(len(sizes)-i)))
    print("EXCLUDED" if ok else "unfinished",n,
          "(block multiplier,prime,r,exposed bits,all surviving masks):",trace,
          "limits:",limits,flush=True)
```
