```python
from functools import cache
from itertools import product, accumulate
from collections import Counter
import time, shutil, tempfile, subprocess

@cache
def parts(n,r,h):
    if not n: return ((),)
    if not r: return ()
    return tuple((i,)+p for i in range((n+r-1)//r,min(h,n)+1) for p in parts(n-i,r-1,i))
@cache
def pref(a): return tuple(accumulate(a))
def dom(a,m): return len(a)<=len(m) and all(x>=y for x,y in zip(pref(a),pref(m)))
@cache
def cols(a): return tuple(sum(i>j for i in a) for j in range(max(a,default=0)))
@cache
def ops(a,m):
    b,s=m[:-1],m[-1]
    ps=[]
    for p in product(*(range(max(lo,hi-s),hi+1) for hi,lo in zip(a,a[1:]+(0,)))):
        if sum(a)-sum(p)==s:
            p=tuple(filter(None,p))
            if dom(p,b): ps.append(p)
    vs=[]
    for ds in product(*(range(min(s,hi-lo)+1) for hi,lo in zip(b,b[1:]+(0,)))):
        f=s-sum(ds)
        if f>=0:
            v=tuple(filter(None,(x+y for x,y in zip(b+(0,),(f,)+ds))))
            if v!=m and dom(a,v): vs.append(v)
    return ps,vs
@cache
def hook(a,k):
    return Counter(k*(x-j-1)+cols(a)[j]-i for i,x in enumerate(a) for j in range(x))
@cache
def w(a,b,k):
    e=hook(a,k).copy()
    e.subtract(hook(b,k)); e[1]-=sum(a)-sum(b)
    for i,bi in enumerate(b):
        if a[i]==bi: continue
        for j in range(bi):
            if cols(a)[j]!=cols(b)[j]: continue
            l=cols(b)[j]-i-1; x=bi-j-1; y=a[i]-j-1
            e[k*x+l+1]+=1; e[k*(y+1)+l]+=1
            e[k*(x+1)+l]-=1; e[k*y+l+1]-=1
    return tuple((i,j) for i,j in e.items() if j)
def degree(a,m,k): return k*sum(x*(x-1)//2 for x in a)+sum(i*x for i,x in enumerate(m))
def plan(n,k):
    seen=set(); terms=[0,0]; work=[0,0]; denmax=0; raw=0; bylen=Counter(); maxrow=0
    def visit(a,m):
        nonlocal raw,denmax
        if (a,m) in seen: return
        seen.add((a,m)); bylen[len(m)]+=1
        D=degree(a,m,k)+1; raw+=D
        if a==m: return
        ps,vs=ops(a,m); b=m[:-1]
        terms[0]+=len(ps);terms[1]+=len(vs)
        den=Counter()
        for p in ps:
            visit(p,b)
            e=w(a,p,k)
            for i,c in e:
                if c<0: den[i]=max(den[i],-c)
            work[0]+=D*sum(abs(c) for _,c in e)
        denmax=max(denmax,sum(den.values()))
        for v in vs:
            visit(a,v)
            work[1]+=D*(1+sum(v.count(i)<b.count(i) for i in set(b)))
    ss=[a for a in parts(n,4,n) if len(a)==4]
    ms=[m for m in parts(n,5,n) if len(m)==5]
    for a in ss:
        before=len(seen)
        for m in ms:
            if dom(a,m): visit(a,m)
        maxrow=max(maxrow,len(seen)-before)
    print(n,k,"nodes",sorted(bylen.items()),"coefficient slots",raw,
          "terms",terms,"binomial sweeps x coefficients",work,"max denominator factors",denmax,
          "max new nodes/source",maxrow,flush=True)
start=time.monotonic()
for n,k in [(16,3),(24,5),(27,9)]:
    plan(n,k)
print("GMP build:",subprocess.run(["c++","-x","c++","-fsyntax-only","-"],
      input=b"#include <gmpxx.h>\nint main(){mpz_class z;}",capture_output=True).returncode,
      "time",round(time.monotonic()-start,1))
```
