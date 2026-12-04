```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import comb

# Hereditary cubic-profile sieve. Unlike the preceding sieve, this does
# not assume the 3/2 unbiased singleton bound. All Fourier data are scaled
# by 4. A profile stores level totals and, for each variable, its incident
# totals at degrees 1,2,3. Zero rows may conceal genuinely relevant bits.
N=12
Z=(0,0,0)

def ch(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def kernel(n,k,d):
    return sum((-1)**j*ch(d,j)*ch(n-d,k-j) for j in range(d+1))

@lru_cache(None)
def bands(n,lev):
    for k in range(n+1):
        v=sum(y*kernel(n,k,d) for d,y in enumerate(lev))
        cap=4*ch(n,k)
        if abs(v)>cap or (cap-v)%8:return False
    return True

def mags(b,lo=1):
    yield ()
    for i in range(lo,min(4,b)+1):
        for rest in mags(b-i,i):yield (i,)+rest

@lru_cache(None)
def local(G,w,e,j):
    c,L,B,H=G
    en=(c-L+B-H)//4
    b=2*(e+en*j)
    h=2*(e-en*j)-w
    for s in (-1,1):
        g=c+s*w,L-w+s*b,B-b+s*h,H-h
        if 2*abs(g[1])+g[0]**2>16 or not bands(N-1,g):return None
    return w,b,h

def candidates():
    out=set()
    # I_i = sum of squared incident coefficients >= 4 |w_i| since
    # the scaled discrete derivative takes values -4,0,4. Summing and
    # using Parseval yields 2 sum |w_i| <= 16-c^2 (integer coefficients).
    for c in range(-4,5):
        for mag in mags((16-c*c)//2):
            X=sum(x*x for x in mag)
            rem=16-c*c-X
            if rem<0 or any(x>4-abs(c) for x in mag):continue
            for ws in {tuple(sorted(w*s for w,s in zip(mag,sg)))
                       for sg in product((-1,1),repeat=len(mag))}:
                L=sum(ws)
                for en in (-1,1):
                    B=2*(1+en)-c
                    H=2*(1-en)-L
                    G=c,L,B,H
                    if not bands(N,G):continue
                    dp=L+2*B+3*H
                    dn=L-2*B+3*H
                    if dp%4 or dn%4:continue
                    E=dp//4
                    J=-en*dn//4
                    if not (0<=E<=N and 0<=J<=N):continue
                    opts=[]
                    for w,m in Counter(ws).items():
                        p=[(e,j,local(G,w,e,j)) for e,j in product(range(2),repeat=2)]
                        opts.append(combinations_with_replacement([r for r in p if r[2]!=None],m))
                    for bl in product(*opts):
                        rows=sum(bl,())
                        e=E-sum(r[0] for r in rows)
                        j=J-sum(r[1] for r in rows)
                        n=N-len(ws)
                        if not (0<=e<=n and 0<=j<=n):continue
                        for both in range(max(0,e+j-n),min(e,j)+1):
                            v=[r[2] for r in rows]
                            for ep,ej,k in [(1,1,both),(1,0,e-both),(0,1,j-both),(0,0,n-e-j+both)]:
                                if not k:continue
                                r=local(G,0,ep,ej)
                                if r==None:break
                                v.extend([r]*k)
                            else:
                                bm=sum(abs(b) for w,b,h in v)
                                hm=sum(abs(h) for w,b,h in v)
                                im=sum(max(4*abs(w),4*int(r!=Z),w*w+abs(b)+abs(h))
                                       for r in v for w,b,h in [r])
                                if any((t-B)%2==0 and (rem-t-H)%2==0 and 2*t>=bm
                                       and 3*(rem-t)>=hm and X+3*rem-t>=im for t in range(rem+1)):
                                    out.add((G,tuple(sorted(r for r in v if r!=Z))))
    return out

C=candidates()
print("root profiles without assuming cubic singleton bound:",len(C),flush=True)

def neg(v):
    return tuple(-x for x in v)

# For each prior child level tuple and row r, mask[k] indexes those
# prior child profiles containing at least k copies of r.
def index(good,n):
    buckets=defaultdict(list)
    for G,v in good:
        vp=v+(Z,)*(n-len(v))
        buckets[G].append(Counter(vp))
        buckets[neg(G)].append(Counter(neg(r) for r in vp))
    out={}
    for G,ls in buckets.items():
        masks=defaultdict(lambda:[0]*(n+2))
        for i,counts in enumerate(ls):
            for r,num in counts.items():
                for j in range(1,num+1):masks[r][j]|=1<<i
        out[G]=((1<<len(ls))-1,dict(masks))
    return out

def split_ok(G,v,I,i):
    c,L,B,H=G
    w,b,h=i
    en=(c-L+B-H)//4
    gp=c+w,L-w+b,B-b+h,H-h
    gm=c-w,L-w-b,B-b-h,H-h
    if gp not in I or gm not in I:return False
    ap,mp=I[gp]
    am,mm=I[gm]
    ei=(w+b+h)//4
    ji=-en*(w-b+h)//4
    groups=Counter(v)
    groups[i]-=1
    choices=[]
    for r,num in groups.items():
        if not num:continue
        x,y,z=r
        ej=(x+y+z)//4
        jj=-en*(x-y+z)//4
        possible=[]
        # The double flips at each antipodal corner are Boolean. They
        # determine both W_ij and the sum T_ij of incident cubic entries.
        for u,t in product(range(2),repeat=2):
            a=ei+ej-u
            d=en*(ji+jj-t)
            W,T=a+d,a-d
            rp=x+W,y-W+T,z-T
            rm=x-W,y-W-T,z-T
            if rp in mp and rm in mm:possible.append((rp,rm))
        if not possible:return False
        choices.append((len(possible),num,possible))
    slots=[]
    for _,num,opts in sorted(choices,key=lambda a:a[0]):
        slots.extend([(opts,j>0) for j in range(num)])
    cp,cm=Counter(),Counter()
    def dfs(k,ip,im,last):
        if k==len(slots):return True
        opts,repeat=slots[k]
        for j in range(last if repeat else 0,len(opts)):
            rp,rm=opts[j]
            a=ip&mp[rp][cp[rp]+1]
            d=im&mm[rm][cm[rm]+1]
            if not (a and d):continue
            cp[rp]+=1;cm[rm]+=1
            if dfs(k+1,a,d,j):return True
            cp[rp]-=1;cm[rm]-=1
        return False
    return dfs(0,ap,am,0)

good={((4,0,0,0),())}
for n in range(1,N+1):
    I=index(good,n-1)
    new=set()
    for G,v in C-good:
        if len(v)>n:continue
        vp=v+(Z,)*(n-len(v))
        if all(split_ok(G,vp,I,i) for i in set(vp)):new.add((G,v))
    good|=new
    print("arity",n,"new",len(new),"cumulative",len(good),flush=True)

def hull(points):
    best={}
    for x,y,t in points:
        if x not in best or y>best[x][0]:best[x]=y,t
    h=[]
    for x,(y,t) in sorted(best.items()):
        while len(h)>1:
            a,b,_=h[-2];c,e,_=h[-1]
            if (e-b)*(x-c)>(y-e)*(c-a):break
            h.pop()
        h.append((x,y,t))
    return h

scores=[]
for p in sorted({F(a,128) for a in range(1,65)}|{F(1,2**k) for k in range(8,14)}):
    a,b=(1-2*p).as_integer_ratio()
    U=b**3
    pts=[]
    for G,rows in good:
        c,L,B,H=G
        V=c*U+L*a*b*b+B*a*a*b+H*a**3
        M=sum(abs(w*b*b+t*a*b+h*a*a) for w,t,h in rows)
        pts.extend([(4*U-V,M,(1,G,rows)),(4*U+V,M,(-1,G,rows))])
    hh=hull(pts)
    for (x,y,t),(u,v,s) in zip(hh,hh[1:]):
        if x<=8*U*p<=u:
            lam=(8*U*p-x)/(u-x)
            scores.append(((y+lam*(v-y))/(4*b*b),p,t,s,lam))
            break
print("largest stationary bound:",max(scores,key=lambda a:a[0]))
print("exceedances:",[(p,g) for g,p,*_ in scores if g*g>3])
```
