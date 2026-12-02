```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="g44_flags_"))
print("WORK", work, flush=True)
src = r'''
from collections import Counter
from functools import lru_cache
from itertools import product, permutations
from pathlib import Path
from time import monotonic
import json
import numpy as np

P = 65537
ROOT = Path(__file__).parent
res = (0,1,2,3)

def comps(s,n):
    if n == 1:
        yield (s,)
    else:
        for i in range(s+1):
            for tail in comps(s-i,n-1):
                yield (i,)+tail

def shapes(t):
    return [a for a in comps(6+4*t,4) if a[0]>=a[1]>=a[2]>=a[3]]

@lru_cache(None)
def parents(a,s):
    return tuple(u for u in product(*(range(v,w+1) for v,w in zip(a[1:]+(0,),a)))
                 if sum(u)==sum(a)-s)

@lru_cache(None)
def tabs(a,b):
    if not b:
        return ((),) if not any(a) else ()
    if len(b)<4 and any(a[len(b):]):
        return ()
    out = []
    bit = 1 << (len(b)-1)
    for u in parents(a,b[-1]):
        added = tuple(j for i in range(4) for j in range(u[i],a[i]))
        for prev in tabs(u,b[:-1]):
            col = list(prev)+(a[0]-u[0])*[0]
            for j in added:
                col[j] |= bit
            out.append(tuple(col))
    return tuple(out)

labels = {c:tuple(j for j in range(4) if c>>j&1) for c in range(1,16)}
order = {c:(-len(v),v) for c,v in labels.items()}
def compatible(c,d):
    return all(i<=j for i,j in zip(labels[c],labels[d]))

def eps(a):
    return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])

# Two-bit exponents suffice for a product of TWO flag minors.
def digit(i,j):
    return 1 << (2*(15-4*i-j))
det = {c:{sum(digit(i,j) for i,j in enumerate(a)):eps(a)
          for a in permutations(v)} for c,v in labels.items()}
@lru_cache(None)
def pairpoly(c,d):
    z = Counter()
    for x,s in det[c].items():
        for y,t in det[d].items():
            z[x+y] += s*t
    return {k:v for k,v in z.items() if v}

def pairrule(c,d):
    rem = pairpoly(c,d).copy()
    out = []
    while rem:
        lead = max(rem)
        coef = rem[lead]
        col = [0,0]
        for i in range(4):
            row = [j for j in range(4) for _ in range((lead//digit(i,j))%4)]
            for h,j in enumerate(row):
                col[h] |= 1<<j
        a,b = col
        assert (len(labels[a]),len(labels[b])) == (len(labels[c]),len(labels[d]))
        assert compatible(a,b) and max(pairpoly(a,b))==lead and pairpoly(a,b)[lead]==1
        out.append((a,b,coef))
        for x,s in pairpoly(a,b).items():
            rem[x] = rem.get(x,0)-coef*s
            if rem[x]==0:
                del rem[x]
    return tuple(out)

rules = {(c,d):pairrule(c,d) for c in labels for d in labels
         if order[c]<=order[d] and not compatible(c,d)}

@lru_cache(None)
def straighten(T):
    for i,cd in enumerate(zip(T,T[1:])):
        if cd in rules:
            out = Counter()
            rest = T[:i]+T[i+2:]
            for a,b,n in rules[cd]:
                U = tuple(sorted(rest+(a,b),key=order.__getitem__))
                for V,m in straighten(U):
                    out[V] += n*m
            return tuple((V,m) for V,m in out.items() if m)
    return ((T,1),)

subs = {}
for j in range(4):
    for c in range(1,32):
        if not c&16:
            subs[j,c] = c,1
        elif c&(1<<j):
            subs[j,c] = 0,0
        else:
            d = c^16
            subs[j,c] = d|(1<<j), (-1)**(d>>(j+1)).bit_count()

def contents(t):
    return [tuple(x+4*y for x,y in zip(res,v)) for v in comps(t,4)]

def matrices(t,a):
    rows = [T for b in contents(t) for T in tabs(a,b)]
    idx = {T:i for i,T in enumerate(rows)}
    assert len(rows)==len(idx)
    blocks = [(b,tabs(a,b+(4*k,))) for k in range(1,t+1) for b in contents(t-k)]
    nc = sum(len(S) for b,S in blocks)
    C = np.zeros((len(rows),nc),np.int64)
    L = np.zeros_like(C)
    h = 0
    for b,S in blocks:
        for T in S:
            for j in range(4):
                U,s = [],1
                for c in T:
                    d,v = subs[j,c]
                    if not v: break
                    U.append(d)
                    s *= v
                else:
                    for V,n in straighten(tuple(sorted(U,key=order.__getitem__))):
                        i = idx[V]
                        C[i,h] += s*n
                        L[i,h] += b[j]*s*n
            h += 1
    return C,L

def rankmod(A):
    A = np.ascontiguousarray(A%P)
    nr,nc = A.shape
    r = 0
    for c in range(nc):
        if r==nr: break
        nz = np.flatnonzero(A[r:,c])
        if not len(nz): continue
        i = r+int(nz[0])
        if r!=i:
            A[[r,i],c:] = A[[i,r],c:]
        ix = np.flatnonzero(A[r+1:,c])+r+1
        if len(ix):
            v = A[ix,c]*pow(int(A[r,c]),-1,P)%P
            A[ix,c:] = (A[ix,c:]-v[:,None]*A[r,c:])%P
        r += 1
    return r

def run(limit=185):
    log = ROOT/"results.jsonl"
    old = [json.loads(z) for z in log.read_text().splitlines()] if log.exists() else []
    done = {(z[0],tuple(z[1])) for z in old}
    todo = sorted(((t,a) for t in (2,3,4) for a in shapes(t) if (t,a) not in done),
                  key=lambda z:(z[1][2]<2,z[0],z[1]))
    start = monotonic()
    for t,a in todo:
        C,L = matrices(t,a)
        ranks = [rankmod(C+q*L) for q in (0,1,2)]
        z = [t,a,*C.shape,*ranks]
        with log.open("a") as f: f.write(json.dumps(z)+"\n")
        old.append(z)
        tabs.cache_clear()
        straighten.cache_clear()
        if max(ranks)>ranks[0]:
            print("CANDIDATE",z,flush=True)
            break
        if monotonic()-start>limit: break
    for t in (2,3,4):
        zs = [z for z in old if z[0]==t]
        print("t,done,total,priority_done,targetsum,ranksums:",
              t,len(zs),len(shapes(t)),sum(z[1][2]>=2 for z in zs),
              sum(z[2] for z in zs),[sum(z[i] for z in zs) for i in (4,5,6)])
    print("seconds",round(monotonic()-start,2),flush=True)

if __name__=="__main__":
    run()
'''
script = work / "flags.py"
script.write_text(src)
exec(compile(src,str(script),"exec"),{"__file__":str(script),"__name__":"__main__"})
```
