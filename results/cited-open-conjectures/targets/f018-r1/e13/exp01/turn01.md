```python
from pathlib import Path
from tempfile import mkdtemp
import shutil

work = Path(mkdtemp(prefix="k5_24_"))
src = r'''
from itertools import product
from collections import defaultdict, Counter
from functools import lru_cache
from math import comb

K = 5
def bn(t, a):
    return comb(t, a) if 0 <= a <= t else 0

def contexts():
    # d=0 means an arbitrary nonnegative pool, not a pool of size zero.
    for ds in product(range(4), repeat=3):
        d3,d4,d5 = ds
        if not any(ds): continue
        fixed = [None]
        if d3 and d5:
            total = K-d3-d5
            fixed = [(m,n,B,total-m-n-B)
                     for m in range(total+1) for n in range(total-m+1)
                     if m+n >= 2 for B in range(total-m-n+1)]
        slots = [([None] if d==0 else
                  range(1-K,-d) if j<2 else range(1,K-d))
                 for j,d in enumerate(ds)]
        for fixed4 in fixed:
            for qs in product(*slots):
                if fixed4:
                    m,n,B,C = fixed4
                    gamma = m+n+d3
                    if not 1 <= qs[0]+gamma <= m+n-1: continue
                yield ds,qs,fixed4

@lru_cache(None)
def terms():
    out = []
    for h in range(K+1):
        for j in range(K-h+1):
            for k in range(K-h-j+1):
                l = K-h-j-k
                for z in range(j+k+1):
                    for p in range(l+1):
                        for r in range(h+k+1):
                            wt = comb(j+k,z)*comb(l,p)*comb(h+k,r)
                            # coordinate binomial is binom(T+top,b+bot).
                            top=(0,0,z+p,r,l-p)
                            bot=(-h-z-p,h+k-r,h+z+p,h+k,0)
                            out.append(((h,j,k,l),top,bot,wt))
    return out

@lru_cache(None)
def expand(t,a):
    # Vandermonde, leaving a free top T and a lower shift a-j.
    return tuple((a-j,comb(t,j)) for j in range(t+1))

@lru_cache(None)
def atoms(ds,qs,fixed4,step):
    out=defaultdict(Counter)
    depths=(0,0)+ds
    centers=(None,None)+qs
    for marks,top,bot,wt in terms():
        h,j,k,l=marks
        if fixed4 is not None:
            m,n,B,C=fixed4
            wt *= bn(m,h)*bn(B,j)*bn(C,k)*bn(n,m+n+ds[0]+bot[0])
            marks=(0,0,0,l)
        if not wt: continue
        options=[]
        for t in range(5):
            if t==0 and fixed4 is not None: continue
            if depths[t]:
                wt *= bn(top[t]-depths[t],centers[t]+step+bot[t])
                if not wt: break
            else:
                options.append(expand(top[t],bot[t]+(step if t>=2 else 0)))
        if not wt: continue
        row=out[marks]
        for choice in product(*options):
            shift=tuple(x for x,_ in choice)
            v=wt
            for _,c in choice: v*=c
            row[shift]+=v
    return dict(out)
'''
(work/"k5.py").write_text(src)
exec(compile(src,"k5.py","exec"))
summary=defaultdict(lambda:[0,0,0,0])
profiles=Counter()
largest=(0,None)
for ds,qs,fixed in contexts():
    key=tuple(i+3 for i,d in enumerate(ds) if d)
    s=summary[key]
    s[0]+=1
    L,M,R=(atoms(ds,qs,fixed,t) for t in (-1,0,1))
    if L and R:
        s[1]+=1
        profiles[ds]+=1
        a,b,c=(sum(map(len,d.values())) for d in (L,M,R))
        s[2]+=a*c+b*b
        s[3]=max(s[3],a*c+b*b)
        if a*c+b*b>largest[0]: largest=(a*c+b*b,(ds,qs,fixed,(a,b,c)))
    atoms.cache_clear()
print("work",work,"c++",shutil.which("c++"))
print("negative coordinate indices: slots after simultaneous bound, with two endpoints before free loads, ordered atom pairs total, max")
for k,v in sorted(summary.items()): print(k,*v)
print("survivors by deficit:", sorted(profiles.items()))
print("largest",largest)
```
