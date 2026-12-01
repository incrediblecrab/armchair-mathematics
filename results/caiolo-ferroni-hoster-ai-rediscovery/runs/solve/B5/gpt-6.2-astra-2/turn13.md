```python
# Exact small-ground-set certificate without enumerating matroids:
# average the flag-h descent formula over all label orders. A maximal
# chain in a simple matroid has successive block sizes b=(1,b2,...,br).
# Its polynomial contribution depends ONLY on these sizes. Test all
# compositions, a larger class than the chains of actual matroids.
import itertools, math, time
from functools import lru_cache
from fractions import Fraction
import numpy as np
start=time.monotonic()
C=math.comb

@lru_cache(None)
def run(b):
    # Number of words on block names with multiplicities b for which
    # the first occurrences appear from rightmost name to leftmost.
    k=0;z=1
    for v in b:
        k+=v;z*=C(k-1,v-1)
    return k,z

@lru_cache(None)
def masks(r):
    M=[s for s in range(1<<(r-2)) if not (s&(s<<1))]
    out=[]
    for s in M:
        cuts=[0]+[j+1 for j in range(r-2) if s>>j&1]+[r]
        sub=[];t=s
        while t:
            t=(t-1)&s;sub.append(t)
        out.append((s,s.bit_count(),list(zip(cuts,cuts[1:])),sub))
    return out

def gamma(b):
    r=len(b);g=[0]*((r-1)//2+1);exact={}
    for s,k,blocks,subs in masks(r):
        old=0;v=1
        for i,j in blocks:
            h,u=run(b[i:j]);v*=C(old+h,h)*u;old+=h
        v-=sum(exact[t] for t in subs)
        assert v>=0
        exact[s]=v;g[k]+=v
    return tuple(g)

def comps(n,r):
    for cuts in itertools.combinations(range(1,n),r-1):
        a=(0,)+cuts+(n,)
        yield tuple(v-u for u,v in zip(a,a[1:]))

def witnesses(G):
    ar=np.array(list(G),float);d=ar.shape[1]-1
    if d<2:return []
    lo=np.zeros(d-1);hi=np.full(d-1,np.inf)
    for row in ar:
        roots=np.roots(row[::-1])
        if max(abs(roots.imag))>1e-6:return None
        u=np.sort(-roots.real);lo=np.maximum(lo,u[:-1]);hi=np.minimum(hi,u[1:])
        if np.any(lo>=hi):return None
    W=[]
    for j,(l,h) in enumerate(zip(lo,hi),1):
        # Approximation merely proposes the witness; signs tested as integers.
        for den in itertools.chain(range(1,151),[1000,10000,10000000]):
            num=math.floor(l*den)+1
            if num<h*den:break
        else:return None
        t=Fraction(num,den);p,q=t.numerator,t.denominator
        if not all((-1)**j*sum(c*(-p)**i*q**(d-i) for i,c in enumerate(g))>0 for g in G):
            return None
        W.append(str(t))
    return W

allg={};best=4;cert={};last={};ok=True
for n in range(5,18):
    per={};fail=[]
    for r in range(5,n+1):
        if time.monotonic()-start>190:break
        G={gamma((1,)+b) for b in comps(n-1,r-1)}
        allg.setdefault(r,set()).update(G)
        w=witnesses(allg[r])
        if w is None:fail.append(r)
        else:per[r]=w
    else:
        if not fail and ok:
            best=n;cert=per
        else:ok=False
        last=per
        print("through n =",n,"ranks lacking a common certificate:",fail,flush=True)
        continue
    break
print("ALL matroids through size",best,"certified. Absolute negative arguments per rank:",cert,flush=True)
# Push rank 5 alone. In this case g0,g1,g2 require cuts empty,
# 1,2,3,13 only. Search the maximum size for ONE universal rational
# separator and record exactly the worst sign there.
G=allg[5]
fixed=17 if ok and best==17 else max(5,max(len_ for len_ in [n-1,5]))
# Rebuild rank 5 independently to avoid assumptions at time cutoff.
G=set();best5=None
for m in range(5,65):
    if time.monotonic()-start>259:break
    G.update(gamma((1,)+b) for b in comps(m-1,4))
    # avoid repeated floating root solves for this quadratic
    lower=0.;upper=float('inf')
    for a,b,c in G:
        discr=b*b-4*a*c
        if discr<=0:upper=0.;break
        z=b+math.sqrt(discr);lower=max(lower,2*a/z);upper=min(upper,z/(2*c))
    if lower>=upper:break
    w=next((Fraction(math.floor(lower*q)+1,q) for q in range(1,10001)
            if math.floor(lower*q)+1<upper*q),None)
    if w is None:break
    p,q=w.numerator,w.denominator
    worst=max(q*q*a-p*q*b+p*p*c for a,b,c in G)
    if worst>=0:break
    best5=(m,str(w),worst,len(G))
print("Rank 5: (certified through size, separator magnitude, max scaled value, distinct contributions)",best5)
```
