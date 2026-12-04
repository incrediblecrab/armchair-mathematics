```python
from math import comb,lcm,gcd
from fractions import Fraction as F
from collections import Counter

def C(n,k):return comb(n,k) if 0<=k<=n else 0
J=(1,3,5,7)
def K(n,s,j):return sum((-1)**i*C(j,i)*C(n-j,s-i) for i in range(min(s,j)+1))
def walk(m):
    D={0:1}
    for t in range(1,8):
        E=Counter()
        for u,v in D.items():
            if u<m:E[u+1]+=v*(m-u)
            if u:E[u-1]+=v*u
        D=E
        if t in J:yield F(D[1],m**t)
def row(v,bd):
    den=lcm(*(x.denominator for x in v))
    return tuple(int(x*den) for x in v),bd*den
caps=[0,32,32,48,48,60,60,70,70,70,70,76,78,79,83,84]
def cap(m):return caps[m] if m<len(caps) else 84
def signed(n,r,l,j):
    h=j//2
    # Closed pairs chosen with i negative pairs, and the unpaired
    # singleton can be an unmatched bit or half a positive pair.
    return F(sum((-1)**i*C(l,i)*C(r-l,h-i)*(n-2*r+2*(r-l-(h-i)))
                 for i in range(h+1)),C(n,j))
def trim(lo,hi,A,B,v):
    # |A+B*t| <= v
    if B<0:A,B=-A,-B
    if B==0:return (lo,hi) if abs(A)<=v else (1,0)
    return max(lo,-((v+A)//B)),min(hi,(v-A)//B)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def screen(n):
    layer=[(tuple(K(n,s,j) for j in J),32*C(n,s)) for s in range(3,n//2+1)]
    pos=[row([signed(n,r,0,j) for j in J],cap(n-r)) for r in range(1,n//2+1)]
    neg=[row([signed(n,r,l,j) for j in J],cap(n-r))
         for r in range(1,n//2+1) for l in range(1,r+1)]
    bucket=[row(list(walk(m)),cap(m)) for m in range(1,n)]
    stat=Counter();examples=[]
    top=min(84+84//(n-1),sum(C(n,s)*abs(n-2*s)*32 for s in range(n+1))//2**n)
    for k in range(85,top+1):
        for e in [-1,1]:
            slope=(0,-4*e,8*e,-4*e)
            for s in range(n+1):
                D=e*s;v=(n-1)*D
                p=4*(v-11*D+35*e)-3*k
                q=-8*(v-9*D+21*e)+3*k
                base=(k,p,q,32*e-k-p-q)
                lo,hi=0,C(n,2);res,mod=0,1
                for w,b in layer:
                    a,c=dot(base,w),dot(slope,w)
                    lo,hi=trim(lo,hi,a,c,b)
                    if lo>hi:break
                    g=gcd(c,64)
                    target=e*b-a
                    if target%g:lo,hi=1,0;break
                    m=64//g
                    r=(target//g*pow(c//g,-1,m))%m if m>1 else 0
                    if (res-r)%min(mod,m):lo,hi=1,0;break
                    if m>mod:mod,res=m,r
                for name,rows in [('layer',[]),('plus',pos),('bucket',bucket),('signed',neg)]:
                    if lo>hi:break
                    for w,b in rows:
                        lo,hi=trim(lo,hi,dot(base,w),dot(slope,w),b)
                        if lo>hi:break
                    lo+=(res-lo)%mod
                    if lo<=hi:stat[name]+=(hi-lo)//mod+1
                if lo<=hi and len(examples)<2:examples.append((k,e,s,lo,hi,mod))
    return tuple(stat[name] for name in ['layer','plus','bucket','signed']),examples
for n in range(11,86):
    stat,ex=screen(n)
    print(n,stat,ex[:1],flush=True)
```
