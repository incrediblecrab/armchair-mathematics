```python
# Identify which positive-defect buckets need exact radius refinement before
# reporting a least ratio. A coarse interval overlap does not imply delta<U.
from functools import lru_cache as cache
from math import isqrt
from collections import defaultdict

B,Q,P,A = 2**104,2**16,2**60,2**384
W=Q*Q
us=(4393828086499,1464609362168,488203120724,162734373576,54244791193,18071626959)

@cache(90000)
def path(s,d):
    a,b=0,1
    for _ in range(d):
        a,b=b,s*b-W*a
    return a,b

@cache(None)
def broom(k,d):
    if 2*(d+2)>=k*(d+1): return 2*Q,2*Q
    lo,hi=2*Q,9*Q
    while hi-lo>1:
        s=(lo+hi)//2
        a,b=path(s,d)
        v=(s*s-k*W)*b-s*W*a
        if not v: return s,s
        if v>0: hi=s
        else: lo=s
    return lo,hi

def ok(s,a,b,j):
    p,q=path(s,j)
    f=(s*s-a*W)*q-s*W*p
    g=s*s-b*W
    return min(f,g)>0 and f*g>=W*s*s*q

@cache(None)
def classes(k,d):
    hi=broom(k,d)[1]
    out=[]
    for t in range(k+int(d>0)-2):
        v=k-t
        hi=min(hi,(v+int(d>0))*Q)
        if t:
            def test(s):
                return ok(s,v-1,t,d) and (not d or ok(s,t,v,d-1))
            if test(hi):
                if test(2*Q):
                    hi=2*Q
                else:
                    l=2*Q
                    while hi-l>1:
                        s=(hi+l)//2
                        if test(s): hi=s
                        else: l=s
        l=max(2*Q+Q//162,broom(v,d)[0])
        if l<=hi: out.append((t,l,hi))
    return out

@cache(None)
def transfer(d,s):
    return (A << (32*d))//path(s,d)[1]**2

@cache(300000)
def mass(k,d,t,l,h):
    j=k+d+1
    m=max(P//j,P*l*(l-Q)//(2*Q*((j-1)*Q-l)),
          2*P*(l-2*Q)//(k*Q) if l<=4*Q else P*l*l//(4*k*W))
    M=t*W if d<=1 else min((d-1+t)*W,2*W+isqrt((t*t+4)*W*W-1)+1)
    diff=l*l-M
    if diff>0:
        m=max(m,P*diff**2//(2*(diff**2+(t+int(d>=2))*W*W)))
    return m*transfer(d,h)//P

for n,u in zip(range(61,67),us):
    den=(A*u)**2
    best={}
    near=defaultdict(list)
    for h in range(5,n//2+1):
        j=n-h
        for k in range(3,h):
            d=h-k-1
            r=broom(k,d)[1]
            if r<=2*Q: continue
            for v in range(k if h==j else 3,j):
                e=j-v-1
                s=broom(v,e)[1]
                if s<=2*Q: continue
                coarse=(transfer(d,min(r,s+1))//h)*(transfer(e,min(s,r+1))//j)
                if coarse*B**2>64*den: continue
                for t,l,a in classes(k,d):
                    for f,b,c in classes(v,e):
                        if (k,d)==(v,e) and t>f or max(l,b)>min(a,c): continue
                        if d and e and not(t or f): continue
                        prod=mass(k,d,t,max(l,b-1),min(a,c+1))*mass(v,e,f,max(b,l-1),min(c,a+1))
                        key=(k,d,t,v,e,f)
                        cat="single" if t+f==1 and d and e else "other"
                        if cat not in best or (prod,key)<best[cat]:
                            best[cat]=(prod,key)
                        if cat=="single" and prod*B**2<=5*den:
                            clean,defect,clean_d=(k,v,d) if f else (v,k,e)
                            near[(clean,defect)].append(clean_d)
    print(n, "minima floor(1e6*ratio), attaining buckets:",
          {cat:(p*B**2*10**6//den,key) for cat,(p,key) in best.items()})
    print("all single-defect coarse ratios <=5: (clean K,defect K): clean d range",
          {key:(min(ds),max(ds),len(set(ds))) for key,ds in sorted(near.items())},
          flush=True)
```
