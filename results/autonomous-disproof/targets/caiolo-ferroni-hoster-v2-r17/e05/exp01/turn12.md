```python
from itertools import product, combinations
from functools import cache
from fractions import Fraction as F
from math import comb, isqrt

# Prove integer optima, rather than rounding the continuous full/empty optimum.
# For q>5 include even unrealizable line-count signatures if they satisfy
# necessary incidence inequalities. An upper bound is attained only if
# every pattern in the winning mixture has an explicit affine mask.
def solve(q):
    D=(q-1)**3; N=q*(q+1); M=q*q
    fullmask=(1<<M)-1
    lines=([sum(1<<(q*i+j) for j in range(q)) for i in range(q)]
           +[sum(1<<(q*i+(a*i+b)%q) for i in range(q))
             for a,b in product(range(q),repeat=2)])
    reps={}
    def insert(mask):
        p=mask.bit_count()
        occ=[(mask&l).bit_count() for l in lines]
        e=occ.count(0)
        s=(M-p,e,e+occ.count(1),-int(not p),
           2 if not p else 1 if p==1 else 1-p if max(occ)==p else 0)
        reps.setdefault(s,mask)
        return s
    full=insert(fullmask); empty=insert(0)
    for k in range(q+1):
        for v in ((1<<k)-1,(1<<(q*k))-1,
                  sum(1<<(q*i+i*i%q) for i in range(k))):
            insert(v); insert(fullmask^v)
    for k in (1,2,3):
        for ll in combinations(lines[:2*q+1],k):
            holes=0
            for l in ll: holes|=l
            a=fullmask^holes
            for j in range(min(q, a.bit_count())+1):
                insert(a)
                if a: a&=a-1
    if q==5:
        tri=3|(1<<q)
        free=[1<<i for i in range(M) if not tri&(1<<i)]
        def pieces(bits,start):
            masks=[start]
            for z in bits: masks += [a|z for a in masks]
            out=[]
            for a in masks:
                e=s=0
                for i,l in enumerate(lines):
                    n=(a&l).bit_count()
                    if n==0: e|=1<<i
                    if n==1: s|=1<<i
                out.append((a,a.bit_count(),e,s))
            return out
        left=pieces(free[:11],tri); right=pieces(free[11:],0)
        for a,p,e1,s1 in left:
            for b,k,e2,s2 in right:
                e=(e1&e2).bit_count()
                s=((e1&s2)|(s1&e2)).bit_count()
                reps.setdefault((M-p-k,e,e+s,0,0),a|b)
        possible=set(reps)
        assert len(possible)==202
    else:
        possible=set(reps)
        for m in range(1,M-2):
            p=M-m
            for e in range(min(m,N)+1):
                h=min(e,q)
                if q*h-comb(h,2)>m: continue
                for s in range(min(N-e,((q+1)*m-q*e)//(q-1))+1):
                    n=N-e-s; T=(q+1)*p-s
                    if not n or not 2*n<=T<=q*n: continue
                    a,b=divmod(T,n)
                    low=n*comb(a,2)+a*b
                    a,b=divmod(T-2*n,q-2)
                    high=n+a*(comb(q,2)-1)+comb(b+2,2)-1
                    if low<=comb(p,2)<=high:
                        possible.add((m,e,e+s,0,0))

    @cache
    def gb(n,k):
        return 1 if k in (0,n) else gb(n-1,k-1)+q**k*gb(n-1,k)
    @cache
    def H(n):
        if not n: return (1,)
        h=[q**comb(n,2)]+[0]*(n-1)
        for j in range(n-1):
            t=gb(n,j)*q**comb(n-j,2)
            for i,b in enumerate(H(j)):
                for z in range(1,n-j): h[i+z]+=t*b
        return h
    def G(n):
        g=[]
        for i in range((n-1)//2+1):
            g.append(H(n)[i]-sum(a*comb(n-1-2*j,i-j) for j,a in enumerate(g)))
        return (g+[0]*3)[:3]
    P,X,Y,Z=map(G,(6,5,4,3))
    def vertex(sig):
        m,e,s,c,d=sig
        return tuple(p-(q+1+D*m)*x+(1+D*e)*y-(1+D*s)*ty+D*c*z+D*d*tz
                     for p,x,y,ty,z,tz in zip(P,X,Y,[0]+Y,Z,[0]+Z))
    def add(a,b,m=1): return tuple(x+m*y for x,y in zip(a,b))
    V={s:vertex(s) for s in possible}
    a,b,c=f=V[full]; A,B,C=e=V[empty]
    u=b*C-B*c; v=a*B-A*b; w=a*C-A*c
    step=add(e,f,-1)
    def slack(g): return w*g[1]-u*g[0]-v*g[2]
    base=tuple(D*z for z in f)
    def opt(g,remaining):
        a,b,c=g; x,y,z=step
        g0=(x*c+z*a)*b-2*y*a*c
        g1=2*x*z*b-y*(x*c+z*a)
        can={0,remaining}
        if g1:
            j=(-g0)//g1
            can.update(max(0,min(i,remaining)) for i in (j,j+1))
        choices=[]
        for j in can:
            aa,bb,cc=add(g,step,j)
            choices.append((F(4*aa*cc,bb**2),j,(aa,bb,cc)))
        return max(choices)
    lo,n,h=opt(base,D)
    best=(lo,n,h,())
    for s in reps.keys()-{empty,full}:
        value,n,h=opt(add(base,add(V[s],f,-1)),D-1)
        if value>best[0]: best=(value,n,h,(s,))
    lo=best[0]
    bmax=D*max(h[1] for h in V.values())
    rad=u*v*lo.numerator*bmax**2
    root=isqrt(rad//lo.denominator)
    cap=w*bmax-root-int(root*root*lo.denominator<rad)
    candidates=[]
    for s,h in V.items():
        if s in (empty,full): continue
        cost=slack(h)
        assert cost>0,(q,s,cost)
        if cost<=cap: candidates.append((cost,add(h,f,-1),s))
    print("q",q,"possible signatures",len(V),"eligible by budget",len(candidates),
          "max partial planes",cap//min((z for z,_,_ in candidates),default=cap+1),
          flush=True)
    # Merge identical aggregate polynomial shifts at fixed partial count.
    # Prefer an actual realization when a relaxed path has the same shift.
    layer={(0,0,0):(0,())}; states=0
    while layer:
        nxt={}
        for dx,(cost,path) in layer.items():
            states+=1
            val,n,h=opt(add(base,dx),D-len(path))
            if val>best[0] or (val==best[0] and all(s in reps for s in path)
                               and not all(s in reps for s in best[3])):
                best=val,n,h,path
            if len(path)==D: continue
            for z,dy,s in candidates:
                if cost+z>cap: continue
                shift=add(dx,dy)
                if shift not in nxt or (s in reps and all(t in reps for t in path)
                                        and not all(t in reps for t in nxt[shift][1])):
                    nxt[shift]=cost+z,path+(s,)
        layer=nxt
    value,n,h,path=best
    assert all(a%D==0 for a in h)
    a,b,c=(z//D for z in h)
    print("exhausted aggregate states",states,"attained optimum" if all(s in reps for s in path)
          else "relaxed upper bound","R",value,"empty",n,"full",D-n-len(path),
          "partial signatures",path,"partial masks",[reps.get(s) for s in path],
          "gamma",(a,b,c),"disc",b*b-4*a*c,flush=True)

for q in (5,7,11): solve(q)
```
