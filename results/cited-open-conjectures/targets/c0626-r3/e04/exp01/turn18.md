```python
from itertools import product, permutations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import comb, factorial, prod
import time
import numpy as np

# The log does not give the cell vectors. Test a specified compatibility
# relation, not an inferred one: rows (+e1,-e1,+e2,-e2), columns
# (+e3,-e3,+e4,-e4,+e5,-e5), cell = row + column in C9^5.
# A hit also works for ANY additive labels with these antipodal pairs.
# A miss is checked against the actual independent basis labels below.
start = time.monotonic()
rp = [p for p in permutations(range(4)) if p[0]//2 == p[1]//2 and p[2]//2 == p[3]//2]
maps = [[sum(1<<p[i] for i in range(4) if m>>i&1) for m in range(16)] for p in rp]
types = list(combinations_with_replacement(range(16),2))
weight = [a.bit_count()+b.bit_count() for a,b in types]
images = [[tuple(sorted((f[a],f[b]))) for a,b in types] for f in maps]
orbits = Counter()
for ix in combinations_with_replacement(range(len(types)),3):
    if sum(weight[k] for k in ix)!=10: continue
    key = min(tuple(sorted(f[k] for k in ix)) for f in images)
    mult = 6//prod(factorial(n) for n in Counter(ix).values())
    orbits[key] += mult*prod(1+(types[k][0]!=types[k][1]) for k in ix)
assert sum(orbits.values()) == comb(24,10)

def margins(pairs):
    opts = [(a,b) for a in range(46) for b in range(a%9,46-a,9)]
    @lru_cache(None)
    def rec(k,l):
        if not k: return [()] if l==0 else []
        return [(a,b)+w for a,b in opts if a+b<=l for w in rec(k-1,l-a-b)]
    return np.array(sorted(rec(pairs,45),key=lambda p:sum(v*v for v in p)),dtype=np.int16)

R,C = margins(2), margins(3)
def masks(n):
    return np.array([[(m>>i)&1 for i in range(n)] for m in range(1,1<<n)],dtype=np.int16)
I,J=masks(4),masks(6)
RR,CC=R@I.T,C@J.T
assert np.all((R[:,::2]-R[:,1::2])%9==0) and np.all((C[:,::2]-C[:,1::2])%9==0)

extra=np.zeros((comb(18,5),14),dtype=np.int8)
for k,s in enumerate(combinations_with_replacement(range(14),5)):
    for j in s: extra[k,j]+=1
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
ALL=(1<<len(extra))-1
sizes=[pack(np.count_nonzero(extra,axis=1)==k) for k in range(1,6)]
unit=[[ALL]+[pack(extra[:,j]>=h) for h in range(1,6)] for j in range(14)]
@lru_cache(None)
def ge(m,h):
    if h<=0: return ALL
    if h>5 or not m: return 0
    if m.bit_count()>7: return ALL^ge(16383^m,6-h)
    v=m&-m; k=v.bit_length()-1
    if m==v: return unit[k][h]
    z=ge(m^v,h)|unit[k][h]
    for a in range(1,h): z|=unit[k][a]&ge(m^v,h-a)
    return z

def witness(x,ri,ci):
    ri=ri[(R[ri]<=x.sum(1)).all(1)]
    ci=ci[(C[ci]<=x.sum(0)).all(1)]
    cap=I@x
    for j in ci:
        yes=np.flatnonzero((RR[ri]<=np.minimum(cap,C[j]).sum(1)).all(1))
        if len(yes): return ri[yes[0]],j
    return None

def exact_indexed(x):
    labels=[(2*(i//2==0)-0 if False else 0) for i in ()]  # no implicit label convention
    # Compute in two coprime rings; their product exceeds binom(85,45).
    P=(1<<31)-1
    assert (1<<64)*P > comb(85,45)
    residues=[]
    for typ,mod in ((np.uint64,None),(np.uint32,P)):
        f=np.zeros((46,9,9,9,9,9),dtype=typ)
        f[(0,)*6]=1
        used=0
        for i,j in product(range(4),range(6)):
            for _ in range(int(x[i,j])):
                top=min(45,used+1)
                f[1:top+1] += np.roll(f[:top],(1-2*(i%2),1-2*(j%2)),axis=(1+i//2,3+j//2))
                if mod: f[1:top+1]%=mod
                used+=1
        residues.append(int(f[(45,0,0,0,0,0)]))
    a,b=residues
    return a+(1<<64)*(((b-a)*pow(1<<64,-1,P))%P)

stats=Counter(); covered=[0]*5; candidate=None; done=0
for key,mult in sorted(orbits.items(),key=lambda z:-z[1]):
    if time.monotonic()-start>244: break
    cols=sum(key,())
    x=8*np.array([[(m>>i)&1 for m in cols] for i in range(4)],dtype=np.int16)
    ri=np.flatnonzero(np.maximum(0,R-x.sum(1)).sum(1)<=5)
    ci=np.flatnonzero(np.maximum(0,C-x.sum(0)).sum(1)<=5)
    if witness(x,ri,ci) is not None:
        stats["80-term core suffices"]+=mult
        for i,v in enumerate(sizes): covered[i]+=mult*v.bit_count()
        done+=1
        continue
    free=np.where(x==0)
    pos=np.zeros((4,6),dtype=int); pos[free]=1<<np.arange(14)
    rect=I@pos@J.T; base=I@x@J.T
    left=ALL
    while left and time.monotonic()-start<246:
        k=(left&-left).bit_length()-1
        y=x.copy(); y[free]+=extra[k]
        w=witness(y,ri,ci)
        if w is None:
            v=exact_indexed(y)
            assert v==0 and y.sum()==85
            candidate=y.tolist()
            print("COUNTEREXAMPLE for explicit antipodal basis labels:",candidate,"exact indexed N45",v,flush=True)
            break
        a,b=w
        need=RR[a,:,None]+CC[b]-45-base
        act=need>0
        accept=left
        for m,h in zip(rect[act],need[act]): accept &= ge(int(m),int(h))
        assert (accept>>k)&1
        left^=accept
        stats["margin pairs learned on completions"]+=1
    for i,v in enumerate(sizes): covered[i]+=mult*(v & (ALL^left)).bit_count()
    if candidate is not None: break
    if left: break
    done+=1
    stats["all completions suffice, not core"]+=mult

print("antipodal core orbits fully processed",done,"of",len(orbits),"statistics",dict(stats))
for h,n in enumerate(covered,1):
    total=comb(24,10)*sizes[h-1].bit_count()
    print("support",10+h,"certified labelled tables",n,"of",total)
print("certified total",sum(covered),"candidate",candidate)
```
