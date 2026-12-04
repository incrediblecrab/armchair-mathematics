```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product, combinations_with_replacement
from fractions import Fraction as F
from math import comb

# Certify a continuum bound for cubic two-gate selectors. Construct an
# arity-hereditary superset of biased profiles; then certify a common
# affine support for all mixtures on each closed interval, not just at nodes.
N=12
Z=(0,0,0)
def neg(t): return tuple(-x for x in t)
def ch(n,k): return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def K(n,k,d):
    return sum((-1)**j*ch(d,j)*ch(n-d,k-j) for j in range(d+1))
@lru_cache(None)
def band(n,g):
    for k in range(n+1):
        a=4*ch(n,k)
        s=sum(x*K(n,k,d) for d,x in enumerate(g))
        if abs(s)>a or (a-s)%8:return False
    return True
def mags(t,lo=1):
    yield ()
    for i in range(lo,min(4,t)+1):
        for v in mags(t-i,i):yield (i,)+v
def child(g,r,s):
    c,L,B,H=g
    w,b,h=r
    return c+s*w,L-w+s*b,B-b+s*h,H-h
@lru_cache(None)
def row(g,w,e,j):
    c,L,B,H=g
    en=(c-L+B-H)//4
    r=w,2*(e+en*j),2*(e-en*j)-w
    for s in (-1,1):
        a=child(g,r,s)
        if a[0]**2+2*abs(a[1])>16 or not band(N-1,a):return None
    return r
def root():
    out=set()
    for c in range(-4,5):
        for mag in mags((16-c*c)//2):
            X=sum(w*w for w in mag)
            rem=16-c*c-X
            if rem<0 or any(w+abs(c)>4 for w in mag):continue
            for ws in {tuple(sorted(w*s for w,s in zip(mag,sg)))
                       for sg in product((-1,1),repeat=len(mag))}:
                L=sum(ws)
                for en in (-1,1):
                    B=2*(1+en)-c
                    H=2*(1-en)-L
                    g=c,L,B,H
                    E0=L+2*B+3*H
                    J0=-en*(L-2*B+3*H)
                    if E0%4 or J0%4 or not band(N,g):continue
                    E,J=E0//4,J0//4
                    if not(0<=E<=N and 0<=J<=N):continue
                    opts=[]
                    for w,m in Counter(ws).items():
                        pp=[(u,v,row(g,w,u,v)) for u,v in product(range(2),repeat=2)]
                        opts.append(combinations_with_replacement([p for p in pp if p[2]!=None],m))
                    for bl in product(*opts):
                        known=sum(bl,())
                        e=E-sum(r[0] for r in known)
                        j=J-sum(r[1] for r in known)
                        n=N-len(known)
                        if not(0<=e<=n and 0<=j<=n):continue
                        for z in range(max(0,e+j-n),min(e,j)+1):
                            v=[r[2] for r in known]
                            for u,t,num in [(1,1,z),(1,0,e-z),(0,1,j-z),(0,0,n-e-j+z)]:
                                if not num:continue
                                r=row(g,0,u,t)
                                if r==None:break
                                v.extend([r]*num)
                            else:
                                bm=sum(abs(b) for w,b,h in v)
                                hm=sum(abs(h) for w,b,h in v)
                                im=sum(max(4*abs(w),4*int(r!=Z),w*w+abs(b)+abs(h))
                                       for r in v for w,b,h in [r])
                                if any((t-B)%2==0 and (rem-t-H)%2==0 and
                                       2*t>=bm and 3*(rem-t)>=hm and
                                       X+3*rem-t>=im for t in range(rem+1)):
                                    out.add((g,tuple(sorted(r for r in v if r!=Z))))
    return out
def index(S,n):
    groups=defaultdict(list)
    for g,v in S:
        a=v+(Z,)*(n-len(v))
        groups[g].append(Counter(a))
        groups[neg(g)].append(Counter(map(neg,a)))
    I={}
    for g,ll in groups.items():
        masks=defaultdict(lambda:[0]*(n+2))
        for i,counts in enumerate(ll):
            for r,t in counts.items():
                for j in range(1,t+1):masks[r][j]|=1<<i
        I[g]=(1<<len(ll))-1,dict(masks)
    return I
def compatible(g,v,I,i):
    a=child(g,i,1); d=child(g,i,-1)
    if a not in I or d not in I:return False
    ap,mp=I[a]; am,mm=I[d]
    c,L,B,H=g
    en=(c-L+B-H)//4
    w,b,h=i
    e=(w+b+h)//4
    j=-en*(w-b+h)//4
    C=Counter(v); C[i]-=1
    choices=[]
    for (x,y,z),num in C.items():
        if not num:continue
        ee=(x+y+z)//4
        jj=-en*(x-y+z)//4
        o=[]
        for u,t in product(range(2),repeat=2):
            a=e+ee-u
            b=en*(j+jj-t)
            W,T=a+b,a-b
            rp=x+W,y-W+T,z-T
            rm=x-W,y-W-T,z-T
            if rp in mp and rm in mm:o.append((rp,rm))
        if not o:return False
        choices.append((len(o),num,o))
    slots=[(o,t>0) for _,num,o in sorted(choices) for t in range(num)]
    cp,cm=Counter(),Counter()
    def dfs(k,ip,im,last):
        if k==len(slots):return True
        o,repeat=slots[k]
        for j in range(last if repeat else 0,len(o)):
            rp,rm=o[j]
            a=ip&mp[rp][cp[rp]+1]; b=im&mm[rm][cm[rm]+1]
            if not(a and b):continue
            cp[rp]+=1;cm[rm]+=1
            if dfs(k+1,a,b,j):return True
            cp[rp]-=1;cm[rm]-=1
        return False
    return dfs(0,ap,am,0)
C=root()
S={((4,0,0,0),())}
for n in range(1,N+1):
    I=index(S,n-1)
    new=set()
    for g,r in C-S:
        if len(r)>n:continue
        v=r+(Z,)*(n-len(r))
        if all(compatible(g,v,I,i) for i in set(v)):new.add((g,r))
    S|=new
print("candidates, hereditary survivors:",len(C),len(S),flush=True)

# For all profiles enforce  p*M <= R*p + slope*(q-p).
# Take Bernstein controls of 8q-8p, 8Rp, and each p times
# a coordinate derivative. Positivity and partition of unity imply
# that absolute values at common controls majorize the absolute value
# of the polynomial at every real point in the interval.
def qpoly(g,sg):
    c,L,B,H=g
    return (4-sg*(c+L+B+H),sg*(2*L+4*B+6*H)-8,
            -sg*(4*B+12*H),sg*8*H)
def dpoly(r):
    w,b,h=r
    return 0,w+b+h,-2*b-4*h,4*h
def controls(t,a,D):
    A,B,C,H=t
    def val(i):return A*D**3+B*i*D**2+C*i*i*D+H*i**3
    def der(i):return B*D**2+2*C*i*D+3*H*i*i
    x=3*val(a); y=3*val(a+1)
    return (x,x+der(a),y-der(a+1),y)
Tab=[(g,tuple(Counter(r).items())) for g,r in S]
def cert(a,D,R):
    @lru_cache(None)
    def dr(r):return tuple(abs(x) for x in controls(dpoly(r),a,D))
    @lru_cache(None)
    def qr(g,s):return controls(qpoly(g,s),a,D)
    pc=controls((0,1,0,0),a,D)
    lo=None; hi=None
    for g,rs in Tab:
        totals=[0]*4
        for r,num in rs:
            for j,h in enumerate(dr(r)):totals[j]+=2*num*h
        ys=[totals[j]*R.denominator-8*R.numerator*pc[j] for j in range(4)]
        for s in (-1,1):
            for v,y in zip(qr(g,s),ys):
                v*=R.denominator
                if v==0:
                    if y>0:return None
                elif v>0:
                    if lo is None or y*lo[1]>v*lo[0]:lo=y,v
                elif hi is None or -y*hi[1]<-v*hi[0]:hi=-y,-v
        if lo and hi and lo[0]*hi[1]>hi[0]*lo[1]:return None
    return (F(*lo) if lo else -100,F(*hi) if hi else 100)
def cover(R):
    work=[(0,2)]
    leaves=[]
    while work:
        a,D=work.pop()
        interval=cert(a,D,R)
        if interval:
            leaves.append((a,D,interval))
        elif D<8192:
            work.extend([(2*a+1,2*D),(2*a,2*D)])
        else:
            print("uncertified",R,F(a,D));return
    print("rigorous interior stationary bound",R,"cells",len(leaves),
          "denominators",sorted(Counter(D for a,D,j in leaves).items()),
          "first and last dual intervals",leaves[0],leaves[-1],flush=True)
cover(F(13,8))
cover(F(97,60))
```
