```python
from bisect import bisect_left
from functools import lru_cache
from time import monotonic
from sympy import primerange

cases = [(8226,3238),(8227,3241),(8228,3239),(8194,3226),(8229,3242),
         (8196,3227),(8206,3231),(8207,3233),(8246,3246)]
deadline = monotonic()+272

def ranges(xs):
    groups=[]
    for v in xs:
        if groups and groups[-1][1]+1==v: groups[-1][1]=v
        else: groups.append([v,v])
    return groups

def finish(n,first,stop):
    # Turn 11: D(k)=0 for k>=3299 on the independent half, and D on
    # 0..H is one of the certified templates, up to overall sign.
    H,C=n-6521,3299
    j=1-n%2
    P=[0]; Q=[0]; w=[]; v=[]; xx=[]; b=1
    for k in range(C):
        x=n-2*k
        a=b*x**j
        xx.append(x*x); w.append(a); v.append(a*x*x)
        P.append(P[-1]+a); Q.append(Q[-1]+a*x*x)
        b=b*(n-k)//(k+1)
    # A,B are the two signed totals that remain to be supplied by 0..k.
    # This is the exact upper envelope after relaxing each remaining sign
    # to [-1,1]: in decreasing x_i^2 order fill the earliest weights first.
    def upper(k,A):
        s=A+P[k+1]
        if s==0: return -Q[k+1]
        i=bisect_left(P,(s+1)//2,1,k+2)-1
        return 2*Q[i]+(s-2*P[i])*xx[i]-Q[k+1]
    prime_stages={}
    for p in map(int,primerange(3200,C)):
        h=n-2*p
        extra=max(0,h-H)
        if extra>10: continue
        for g in sorted({0, max(0,6-extra), 10-extra}):
            k=p+g-1
            if k<C:
                prime_stages.setdefault(k,[]).append((p,h,g))
    @lru_cache(None)
    def residues(p,h,g):
        he=min(h,H)
        fixed={(0,0)}
        if n not in (8194,8246):
            a=sum((-1)**i*(w[i]%p) for i in range(he+1))%p
            b=sum((-1)**i*(v[i]%p) for i in range(he+1))%p
            fixed.update(((a,b),(-a%p,-b%p)))
        if not n%2:
            a=P[he+1]%p;b=Q[he+1]%p
            fixed.update(((a,b),(-a%p,-b%p)))
        inds=list(range(H+1,h+1))+list(range(p,p+g))
        out={a*p+b for a,b in fixed}
        for i in inds:
            a,b=w[i]%p,v[i]%p
            nxt=set(out)
            for key in out:
                x,y=divmod(key,p)
                nxt.add(((x+a)%p)*p+(y+b)%p)
                nxt.add(((x-a)%p)*p+(y-b)%p)
            out=nxt
        assert 0 in out
        return out

    excluded=[]; unresolved=[]; work=modcuts=maxdepth=0
    for t in range(first,C):
        nodes=0
        # The leading sign (-1)^t D(t) can be fixed to +1 by negation.
        stack=[(t-1,-w[t],-v[t])]
        while stack:
            if nodes>=180000 or monotonic()>stop: break
            k,A,B=stack.pop()
            nodes+=1
            if abs(A)>P[k+1] or B>upper(k,A) or -B>upper(k,-A): continue
            if any((A%p)*p+B%p not in residues(p,h,g)
                   for p,h,g in prime_stages.get(k,())):
                modcuts+=1
                continue
            maxdepth=max(maxdepth,t-k)
            if t-k>=72:
                stack.append((k,A,B))
                break
            a,b=w[k],v[k]
            stack.extend(((k-1,A-a,B-b),(k-1,A,B),(k-1,A+a,B+b)))
        work+=nodes
        if not stack: excluded.append(t)
        else: unresolved.append(t)
        if monotonic()>stop:
            unresolved.extend(range(t+1,C))
            break
    print(n,"tested possible largest nonzero D indices",first,"..",C-1,
          "exactly excluded",ranges(excluded),"still unresolved",ranges(unresolved),
          "search nodes",work,"modular cuts",modcuts,"max relaxed surviving depth",maxdepth,
          "all D!=0 exhausted",not unresolved,flush=True)

for n,t in cases:
    if monotonic()>deadline: break
    finish(n,t,min(deadline,monotonic()+29))
```
