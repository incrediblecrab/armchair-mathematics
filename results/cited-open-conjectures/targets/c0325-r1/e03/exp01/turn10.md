```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
import numpy as np

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def parts(n,h):
    if n==0:
        yield ()
    for i in range(min(n,h),0,-1):
        for t in parts(n-i,i):
            yield (i,)+t

@lru_cache(None)
def spectra(k,d):
    # A deliberately relaxed one-color test. No orientation, Langer bound,
    # or global packing assumptions. There are k leaves and d possible centers.
    ans=[]
    for cl in parts(k,d-2):
        m=len(cl)
        P=C(k,2)-sum(C(c,2) for c in cl)
        if m<2 or P<d: continue
        def rec(h,left,st,e):
            if h<2 or e>k*(d-2): return
            if h>2:
                for j in range(min(left//C(h,2),(k*(d-2)-e)//h)+1):
                    rec(h-1,left-j*C(h,2),st+(h,)*j,e+j*h)
                return
            st=st+(2,)*left
            e+=2*left
            if e>k*(d-2) or len(st)<max(d,cl[0]*cl[1]): return
            if sum(2-c for c in cl)+sum(3-h for h in st)<3: return
            sizes=tuple(sorted(set(st)))
            mult=tuple(st.count(h) for h in sizes)
            by={}
            for c in set(cl):
                tmp=list(cl); tmp.remove(c)
                degmin=max(tmp)
                opts=[]
                def point(j,left,degree,ns):
                    if j==len(sizes):
                        if not left and degree>=degmin: opts.append(ns)
                        return
                    h=sizes[j]
                    for s in range(min(mult[j],left//(h-1),d-2-degree)+1):
                        point(j+1,left-s*(h-1),degree+s,ns+(s,))
                point(0,k-c,0,())
                if not opts: return
                by[c]=opts
            for j,h in enumerate(sizes):
                target=h*mult[j]
                if not sum(c*min(z[j] for z in by[c]) for c in cl)<=target<=sum(
                        c*max(z[j] for z in by[c]) for c in cl): return
            # Any t classes absorb at most min(t,h) leaves of an h-secant.
            for t in range(1,m+1):
                subset=cl[:t]
                if C(sum(subset),2)-sum(C(c,2) for c in subset)>sum(C(min(h,t),2) for h in st):
                    return
            ans.append((cl,st,e))
        rec(min(m,d-1),P,(),0)
    return ans

def check(a,b):
    AA=spectra(a,b); BB=spectra(b,a)
    if not AA or not BB: return (len(AA),len(BB),0,0),[]
    profiles=[(r,s,p) for r in range(a+1) for s in range(b+1) for p in (0,1) if r+s+p>=3]
    @lru_cache(None)
    def loss(i,j,k):
        # Relative to the uniform point set: a surviving t-secant replaces
        # C(t,2) ordinary lines with one line contributing 3-t.
        # For an entirely collinear restriction (unique long line), add N.
        ret=[]
        for r,s,p in profiles:
            N=r+s+p
            val=0
            for h in range(max(0,r+i-a),min(i,r)+1):
                for u in range(max(0,s+j-b),min(j,s)+1):
                    t=h+u+k*p
                    if t>=3:
                        val+=C(i,h)*C(a-i,r-h)*C(j,u)*C(b-j,s-u)*(
                            C(t,2)-(3-t)-(N if t==N else 0))
            ret.append(val)
        return np.array(ret,dtype=np.int64)
    def side(T,blue):
        cl,st,_=T
        return sum(m*loss(0 if blue else k,k if blue else 0,1) for k,m in Counter(cl).items())+sum(
            m*loss(1 if blue else k,k if blue else 1,0) for k,m in Counter(st).items())
    room=np.array([C(a,r)*C(b,s)*(C(r+s+p,2)-3) for r,s,p in profiles],dtype=np.int64)
    V=np.stack([side(T,1) for T in BB])
    edges=np.array([T[2] for T in BB])
    full=profiles.index((a,b,1))
    first=last=0; ex=[]
    for i,T in enumerate(AA):
        avail=room-side(T,0)
        ok=(edges+T[2]<=a*b)&(V[:,full]<=avail[full])
        if a==b: ok[:i]=False
        inds=np.flatnonzero(ok); first+=len(inds)
        inds=inds[np.all(V[inds]<=avail,axis=1)]
        last+=len(inds)
        if len(inds) and len(ex)<2: ex.append((T,BB[int(inds[0])]))
    return (len(AA),len(BB),first,last),ex

print("Tail check: relaxed spectra per side, full Melchior pairs, all averaged Melchior pairs.")
for a in (4,5,6):
    for b in range(a,C(a,2)+1):
        if a*b<2*(a+b): continue
        result,ex=check(a,b)
        print((a,b),result,flush=True)
        if (a,b)==(6,8): print("residual spectra, if any:",ex,flush=True)

# Print a small, independently checkable real obstruction for the very
# first full-Melchior survivor from turn 1; no reliance on a SAT status.
a=b=5
rc=(1,2,4,8,16); bc=(1,8,22)
rs=((3,), (5,18), (14,), (20,), (25,))
bs=((12,), (24,), (17,), (11,), (5,))
p=1<<10
L=[p|s for s in rc]+[p|(s<<5) for s in bc]+[
    (1<<(5+j))|s for j,row in enumerate(rs) for s in row]+[
    (1<<i)|(s<<5) for i,row in enumerate(bs) for s in row]
L += [m for i,j in combinations(range(11),2) for m in ((1<<i)|(1<<j),)
      if not any((l&m)==m for l in L)]
for k in range(4,12):
    bad=0
    for inds in combinations(range(11),k):
        m=sum(1<<i for i in inds)
        cnt=Counter((l&m).bit_count() for l in L)
        if cnt[k] or sum((3-h)*v for h,v in cnt.items() if h>=2)>=3: continue
        if not bad:
            print("minimal-size witness: points",inds,"lines",
                  [tuple(i for i in inds if l>>i&1) for l in L if (l&m).bit_count()>=2],
                  "line counts",{h:v for h,v in cnt.items() if h>=2})
        bad+=1
    if bad:
        print("number of violating restrictions at this first size:",bad)
        break
```
