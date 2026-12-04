```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product, combinations_with_replacement
from math import comb, lcm
from fractions import Fraction as F

# Test whether the sharp cubic selector gain is the golden ratio.
# The exceptional scalar response is Q=5p^2(1-p), with Q'=phi at
# its smaller interior fixed point a=(3-phi)/5. Near a, use the
# removable secant (Q'-phi)/(Q-p) as the common separating slope.
N=12
Z=(0,0,0)
def neg(v): return tuple(-x for x in v)
def ch(n,k): return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def kernel(n,k,d):
    return sum((-1)**j*ch(d,j)*ch(n-d,k-j) for j in range(d+1))
@lru_cache(None)
def band(n,g):
    for k in range(n+1):
        cap=4*ch(n,k)
        s=sum(x*kernel(n,k,d) for d,x in enumerate(g))
        if abs(s)>cap or (cap-s)%8:return False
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
def roots():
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
C=roots()
S={((4,0,0,0),())}
for n in range(1,N+1):
    I=index(S,n-1)
    new=set()
    for g,r in C-S:
        if len(r)>n:continue
        v=r+(Z,)*(n-len(r))
        if all(compatible(g,v,I,i) for i in set(v)):new.add((g,r))
    S|=new
T=[(g,tuple(Counter(r).items())) for g,r in S]
print("candidate and hereditary profile counts",len(C),len(S),flush=True)

def qp(g,s):
    c,L,B,H=g
    return 4-s*(c+L+B+H),s*(2*L+4*B+6*H)-8,-s*(4*B+12*H),8*s*H
def dp(r):
    w,b,h=r
    return w+b+h,-2*b-4*h,4*h
def controls(P,a,D,n):
    # Scaled Bernstein controls on [a/D,(a+1)/D].
    u=[sum(P[i]*ch(i,j)*a**(i-j)*D**(n-i) for i in range(j,len(P))) for j in range(n+1)]
    L=lcm(*(ch(n,j) for j in range(n+1)))
    return tuple(sum(u[j]*ch(k,j)*(L//ch(n,j)) for j in range(k+1)) for k in range(n+1))

def ordinary(a,D):
    # Prove M <= 809/500 + slope*(q-p)/p with a constant slope on the cell.
    R=F(809,500)
    pc=controls((0,1),a,D,3)
    @lru_cache(None)
    def dr(r):return tuple(abs(x) for x in controls((0,)+dp(r),a,D,3))
    @lru_cache(None)
    def qr(g,s):return controls(qp(g,s),a,D,3)
    lo=None;hi=None
    for g,rs in T:
        tot=[-8*R.numerator*v for v in pc]
        for r,num in rs:
            for j,h in enumerate(dr(r)):tot[j]+=2*num*h*R.denominator
        for s in (-1,1):
            for v,y in zip(qr(g,s),tot):
                v*=R.denominator
                if v==0:
                    if y>0:return None
                elif v>0:
                    if lo is None or y*lo[1]>v*lo[0]:lo=y,v
                elif hi is None or -y*hi[1]<-v*hi[0]:hi=-y,-v
        if lo and hi and lo[0]*hi[1]>hi[0]*lo[1]:return None
    return max(F(-100),F(*lo) if lo else F(-100))

def prodp(f,g):
    return tuple(sum(f[i]*g[j-i] for i in range(len(f)) if 0<=j-i<len(g))
                 for j in range(len(f)+len(g)-1))
def pos(v):
    # Nonnegativity of v[0]+v[1]*phi via integer comparison.
    a,b=v
    s=2*a+b
    if b>=0:return s>=0 or 5*b*b>=s*s
    return s>=0 and s*s>=5*b*b
def absphi(a,b):return (a,b) if pos((a,b)) else (-a,-b)
def exceptional(a,D):
    # A+B*phi, with phi^2=1+phi. Multiply inequality by
    # 8p(2+phi-5p), which is positive on (0,1/2].
    def pair(f,g):
        return tuple(zip(controls(f,a,D,4),controls(g,a,D,4)))
    @lru_cache(None)
    def dr(r):
        P=dp(r)
        return tuple(absphi(x,y) for x,y in pair(prodp((0,2,-5),P),prodp((0,1),P)))
    @lru_cache(None)
    def rhs(g,s):
        Q=qp(g,s)
        v=pair(prodp((1,-15),Q),prodp((3,),Q))
        u=pair((0,8),(0,24,-40))
        return [(x+z,y+w) for (x,y),(z,w) in zip(v,u)]
    for g,rs in T:
        tot=[[0,0] for _ in range(5)]
        for r,num in rs:
            for t,(x,y) in zip(tot,dr(r)):
                t[0]+=2*num*x;t[1]+=2*num*y
        for s in (-1,1):
            if any(not pos((x-z,y-w)) for (x,y),(z,w) in zip(rhs(g,s),tot)):return False
    return True

work=[(0,2)]
leaves=[]
while work:
    a,D=work.pop()
    r=ordinary(a,D)
    if r is not None:
        leaves.append((a,D,str(r)))
    elif exceptional(a,D):
        leaves.append((a,D,"golden secant"))
    elif D<65536:
        work.extend([(2*a+1,2*D),(2*a,2*D)])
    else:
        print("unresolved cell:",a,D,flush=True)
        break
else:
    print("EXACT sharp upper certificate: cells (a,D,slope)",leaves,flush=True)

# Find a concrete lower-bound gate with Q=5p^2(1-p).
# Output 1 on all two-sets forming a pentagon edge, on all three-sets
# except complements of those edges as determined by the quartic test;
# enumerate the ten-bit choices on these two levels and check the degree.
from itertools import combinations
n=5
layers=[[x for x in range(32) if x.bit_count()==k] for k in range(6)]
# Q implies (0,0,5,10,5,0)?? Expand in unnormalized shell weights:
# desired kth count = 5*C(5-2,k-2) - 5*C(5-3,k-3).
counts=[5*ch(3,k-2)-5*ch(2,k-3) for k in range(6)]
print("required layer counts:",counts)
cyc={1<<i | 1<<((i+1)%5) for i in range(5)}
def walsh(t):
    return [sum((1-2*(t>>x&1))*(-1)**((x&s).bit_count()) for x in range(32)) for s in range(32)]
t=sum(1<<x for x in cyc)+sum(1<<x for k in (3,4) for x in layers[k])
for flip in [t,0x7eeefac0,0x7ff8eac8]:
    w=walsh(flip)
    print("gate",hex(flip),"degree",max(i.bit_count() for i,c in enumerate(w) if c),
          "layer counts",[sum(flip>>x&1 for x in l) for l in layers],
          "incident cubic-profile rows",[tuple(sum(c for s,c in enumerate(w)
            if s>>i&1 and s.bit_count()==k)//8 for k in (1,2,3)) for i in range(5)])
```
