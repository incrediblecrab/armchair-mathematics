```python
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from math import comb
import numpy as np

def blocks(m):
    q = [0] + [i for i in range(1,8) if m >> (i-1) & 1] + [8]
    return tuple(y-x for x,y in zip(q,q[1:]))

def dual(p):
    return tuple(sorted(b[::-1] for b in p))

def z(p):
    return sum(b[-1] for b in p)

def comp(p, r):
    # Positive block multiplicities reverse; the zero block changes by r-8.
    assert all(b[-1]+r-8 > 0 for b in p)
    return tuple(sorted(b[:-1][::-1] + (b[-1]+r-8,) for b in p))

parts = sorted(blocks(i) for i in range(128))
cost = {b:sum(comb(k,2) for k in b) for b in parts}
drops, neutral, manifest = [], Counter(), []
for p in combinations_with_replacement(parts,3):
    g = sum(map(len,p))-3
    if g not in (12,13) or sum(cost[b] for b in p)!=12 or p>dual(p):
        continue
    for op,q in [("C",p)] + ([("DC",dual(p))] if dual(p)!=p else []):
        assert z(q)+z(dual(q)) <= 27-g
        if z(q)==8:
            h = comp(q,8)
            assert z(h)==8 and z(dual(h))<8 and comp(h,8)==q
            neutral[g,"self" if h==q else "paired"] += 1
        if z(q)>8:
            r=16-z(q)
            drops.append((g,op,q,r))
            manifest.append(f"{g}:"+";".join("".join(map(str,b)) for b in p)+f":{op}:{r}\n")

print("Canonical certificates (g,move,rank):", sorted(Counter((g,o,r) for g,o,q,r in drops).items()))
print("Neutral-start counts:",sorted(neutral.items()))
print("SHA256, sorted ASCII certificate lines:",sha256("".join(sorted(manifest)).encode()).hexdigest())

@cache
def lr(a,b,c):
    k=len(c)
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return 0
    @cache
    def rows(i,used,prev):
        if i==k:
            return int(used==b)
        d=c[i]-a[i]
        cap=[min(b[j]-used[j],used[j-1]-used[j] if j else d) for j in range(k)]
        upper=[d]*k
        if i:
            u=a[i-1]-a[i]
            for j in range(k):
                upper[j]=u
                u+=prev[j]
        def fill(j,left,row):
            if j==k:
                return 0 if left else rows(i+1,tuple(x+y for x,y in zip(used,row)),row)
            return sum(fill(j+1,left-v,row+(v,))
                       for v in range(max(0,left-sum(cap[j+1:])),
                                      min(left,cap[j],upper[j]-d+left)+1))
        return fill(0,d,())
    ans=rows(0,(0,)*k,(0,)*k)
    rows.cache_clear()
    return ans

def horns(n):
    rows=[]
    for r in range(1,n):
        S=list(combinations(range(n),r))
        sh={s:tuple(x-j for j,x in reversed(list(enumerate(s)))) for s in S}
        buckets={}
        for K in S:
            buckets.setdefault(sum(sh[K]),[]).append(K)
        for I,J in combinations_with_replacement(S,2):
            for K in buckets.get(sum(sh[I])+sum(sh[J]),()):
                if lr(sh[I],sh[J],sh[K])!=1:
                    continue
                W=tuple(n-1-k for k in K)
                for U,V in [(I,J)] + ([(J,I)] if I!=J else []):
                    rows.append([int(i in side) for side in (U,V,W) for i in range(n)]+[-r])
    return np.array(rows,dtype=np.int64)

H={n:horns(n) for n in (7,8)}
assert [len(H[n]) for n in (7,8)]==[2042,8499]

def witness(b):
    # Each nonzero gap is the sum of its adjacent block multiplicities.
    s=0
    v=[]
    for j in reversed(range(len(b))):
        v=[s]*b[j]+v
        if j: s+=b[j]+b[j-1]
    return tuple(v)

def vector(p):
    n=len(p[0])
    t,rem=divmod(sum(map(sum,p)),n)
    assert rem==0
    return np.array(sum(p,())+(t,),dtype=np.int64)

stats=Counter()
controls={}
for g,op,q,r in drops:
    p=tuple(map(witness,q))
    v=vector(p)
    t=int(v[-1])
    out=tuple(tuple(t-x for x in reversed(a) if x)+(0,)*(r-sum(x>0 for x in a)) for a in p)
    assert tuple(sorted(out))==tuple(sorted(map(witness,comp(q,r))))
    origmin=int((H[8]@v).min())
    newmin=int((H[r]@vector(out)).min())
    tails=tuple(sorted(b[-1] for b in q))
    stats[g,tails,origmin,newmin]+=1
    controls.setdefault((g,tails),(q,p,out,t))
print("Uniform exact witness: (g, tails, minimum source and target Horn slacks): counts")
for k,v in sorted(stats.items()): print(k,v)
print("One 2,3,4-tail control (blocks,source and target rectangle factors,t):",controls[13,(2,3,4)])
```
