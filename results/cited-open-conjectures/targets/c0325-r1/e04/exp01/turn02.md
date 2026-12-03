```python
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
import numpy as np

work = Path("nice17_exact")

def skeletons(n, other):
    out = []
    for idx, row in enumerate((work/f"skeleton{n}.txt").read_text().splitlines()):
        _, *rich = map(int, row.split())
        p = 1 << n
        lines = list(rich)
        for i,j in combinations(range(n+1), 2):
            q = (1 << i) | (1 << j)
            if not any((e & q) == q for e in rich):
                lines.append(q)
        sec = [e for e in lines if not e & p]
        d = tuple(sum((e >> i) & 1 for e in sec) for i in range(n))
        if len(sec) < other or max(d) > other-2:
            continue
        fibers = tuple(sorted(e.bit_count()-1 for e in lines if e & p))
        lengths = tuple(sorted((e.bit_count() for e in sec), reverse=True))
        out.append((idx, fibers, lengths, tuple(sorted(d)), sec))
    return out

@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def averaged_melchior(a,b,A,B,ok):
    # For every restriction with x reds, y blues and h copies of p,
    # add its Melchior surplus. A collinear restriction of m points
    # has surplus 3-m instead of >=3: correct by m exactly in that case.
    def W(r,s,g):
        ans = 0
        for i in range(min(r,x)+1):
            for j in range(min(s,y)+1):
                for v in range(min(g,h)+1):
                    k = i+j+v
                    if k < 2: continue
                    ways = (C(r,i)*C(a-r,x-i)*C(s,j)*C(b-s,y-j)
                            *C(g,v)*C(1-g,h-v))
                    ans += (3-k + (m if k==m else 0))*ways
        return ans
    FA, FB = [], []
    for skel,flip,arr in ((A,False,FA),(B,True,FB)):
        for idx,f,l,d,_ in skel:
            types = Counter()
            for k in f: types[(0,k,1) if flip else (k,0,1)] += 1
            for k in l: types[(1,k,0) if flip else (k,1,0)] += 1
            types[(1,1,0)] -= sum(d)
            arr.append(types)
    def matrix(F,types):
        return np.array([[f[k] for k in types] for f in F],dtype=np.int64)
    types = sorted(set.union(*(set(f) for f in FA+FB)))
    MA,MB = matrix(FA,types),matrix(FB,types)
    cases = sorted(((x,y,h) for x in range(a+1) for y in range(b+1)
                    for h in (0,1) if x+y+h>=3),
                   key=lambda z:-sum(z))
    count_full=0
    for x,y,h in cases:
        m=x+y+h
        v=np.array([W(*k) for k in types],dtype=np.int64)
        rhs=3*C(a,x)*C(b,y)-a*b*W(1,1,0)
        ok &= ((MA@v)[:,None]+(MB@v)[None,:]>=rhs)
        if m==a+b+1: count_full=int(ok.sum())
    return count_full

@lru_cache(None)
def fit(lengths,caps):
    # Exact bin packing ignoring line intersections; every bin must be nonempty.
    if len(lengths)<len(caps) or sum(lengths)>sum(caps): return False
    @lru_cache(None)
    def rec(i,state):
        if i==len(lengths): return all(used for _,used in state)
        k=lengths[i]
        if sum(not used for _,used in state)>len(lengths)-i: return False
        for j,(c,used) in enumerate(state):
            if c<k or (j and state[j-1]==state[j]): continue
            z=list(state); z[j]=(c-k,True)
            if rec(i+1,tuple(sorted(z))): return True
        return False
    ans=rec(0,tuple(sorted((c,False) for c in caps)))
    rec.cache_clear()
    return ans

for a,b in [(7,9),(8,8)]:
    A,B = skeletons(a,b),skeletons(b,a)
    da=np.array([sum(s[3]) for s in A]); db=np.array([sum(s[3]) for s in B])
    ok=(da[:,None]+db[None,:]<=a*b)
    if a==b: ok=np.triu(ok)
    raw=int(ok.sum())
    full=averaged_melchior(a,b,A,B,ok)
    avg=int(ok.sum())
    pairs=[]
    for i,j in zip(*ok.nonzero()):
        u,v=A[i],B[j]
        if (fit(u[2],tuple(a-d for d in v[3])) and
            fit(v[2],tuple(b-d for d in u[3]))):
            pairs.append((u[0],v[0]))
    (work/f"pairs{a}{b}.txt").write_text("".join(f"{i} {j}\n" for i,j in pairs))
    print((a,b),"mixed budget / full Melchior / all color-averaged restrictions / bin packing:",
          raw,full,avg,len(pairs),"distinct skeletons on each side:",
          len({i for i,j in pairs}),len({j for i,j in pairs}),flush=True)
```
