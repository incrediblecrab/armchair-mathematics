```python
from fractions import Fraction as F
from functools import lru_cache
from math import comb, gcd
from collections import Counter

def K(n,k,a):
    return sum((-1)**i*comb(a,i)*comb(n-a,k-i)
               for i in range(max(0,k-n+a),min(a,k)+1))

def wins(a,b,k,l,lo,hi):
    def at(x):
        if x is None:
            return a*a>k if k else (a>0 or b*b>l)
        d=k*x+l-a*a*x-b*b
        return d<0 or d*d<4*a*a*b*b*x
    if at(lo) or at(hi): return True
    if not (a and b and k and l): return False
    x=(a*l/(b*k))**2
    return lo<x and (hi is None or x<hi) and at(x)

def check(h,m):
    types=[(i,j) for i in range(h+1) for j in range(m+1)]
    odd={r for r in types if sum(r)%2}
    cells=[(a,b) for a,b in types if (a,b)<(h-a,m-b)]
    w=[comb(h,a)*comb(m,b) for a,b in cells]
    R={r:tuple(K(h,r[0],a)*K(m,r[1],b) for a,b in cells) for r in odd}
    N=2**(h+m-1)
    dirs=[(1,0),(0,1),(1,1)]+[(p,q) for p in range(1,9) for q in range(1,9)
                                if gcd(p,q)==1 and (p,q)!=(1,1)]
    C={(p,q):[p*x+q*y for x,y in zip(R[1,0],R[0,1])] for p,q in dirs}
    axes=[(p,q,F(sum(v*abs(x) for v,x in zip(w,C[p,q])),N)) for p,q in dirs]

    @lru_cache(None)
    def single(p,q,r):
        c=C[p,q]; z=R[r]
        line=sorted((F(u,v),n*abs(v)) for u,v,n in zip(c,z,w) if v)
        total=sum(v for _,v in line); acc=0
        for lam,v in line:
            acc+=v
            if 2*acc>=total: break
        return F(sum(n*abs(u-lam*v) for u,v,n in zip(c,z,w)),N)

    # A homogeneous Walsh level is another single valid correction if every
    # orbit it contains is forbidden.
    for j in range(3,h+m+1,2):
        R[j]=tuple(sum(R[r][a] for r in odd if sum(r)==j) for a in range(len(w)))

    knots=sorted({F(1)}|{F(j-l,k-i) for k,l in types for i,j in types if k!=i and F(j-l,k-i)>1})
    domains=[(x,x,x) for x in knots]+[(x,y,(x+y)/2 if y else x+1)
             for x,y in zip(knots,knots[1:]+[None])]
    stats=Counter(); hard=[]
    for lo,hi,mid in domains:
        for cap in sorted({i*mid+j for i,j in types}):
            S={r for r in types if r[0]*mid+r[1]<=cap}
            if not {(1,0),(0,1)}<=S: continue
            k,l=next(r for r in types if r[0]*mid+r[1]==cap)
            ch=2**(max(i+j for i,j in S if i)-1)
            cm=2**(max(i+j for i,j in S if j)-1)
            stats["cases"]+=1
            if min(ch,cm)==1: continue
            amax=min(F(h*(ch-1),ch),axes[0][2])
            candidates=[]
            for u in range(h,int(amax*ch)+1):
                a=F(u,ch)
                vmax=min([m*(cm-1)]+[((s-p*a)*cm/q).__floor__() for p,q,s in axes if q])
                if vmax<m or not wins(a,F(vmax,cm),k,l,lo,hi): continue
                # Only the smallest winning B at each A matters, since all
                # normals have nonnegative components.
                low=m; top=vmax
                while low<top:
                    v=(low+top)//2
                    if wins(a,F(v,cm),k,l,lo,hi): top=v
                    else: low=v+1
                candidates.append((a,F(low,cm)))
            if not candidates:continue
            stats["need_shift"]+=1
            levels=[j for j in range(3,h+m+1,2) if all(sum(s)!=j for s in S)]
            for r in levels+sorted(odd-S):
                for p,q in dirs:
                    bound=single(p,q,r)
                    candidates=[(a,b) for a,b in candidates if p*a+q*b<=bound]
                    if not candidates:break
                if not candidates:break
            if candidates:
                hard.append((h,m,lo,hi,k,l,ch,cm,candidates))
                stats["survive_single"]+=1
    return stats,hard

for n in range(2,9):
    total=Counter(); hard=[]
    for h in range(1,n):
        s,H=check(h,n-h); total+=s; hard.extend(H)
    print("n",n,dict(total),flush=True)
    for h,m,lo,hi,k,l,ch,cm,P in hard:
        print("  ",h,m,str(lo),str(hi),(k,l),ch,cm,[tuple(map(str,p)) for p in P],flush=True)
```
