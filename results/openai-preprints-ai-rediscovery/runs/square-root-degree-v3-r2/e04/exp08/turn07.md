```python
from math import comb, gcd, lcm
from fractions import Fraction as F
from collections import Counter
import numpy as np

J=(1,3,5,7)
def C(n,k): return comb(n,k) if 0<=k<=n else 0
def K(n,d,j):
    return sum((-1)**i*C(j,i)*C(n-j,d-i) for i in range(min(j,d)+1))
def cap(n):
    v=[0,32,32,48,48,60,60,70,70,70,70,76,78,79,83,84]
    return v[n] if n<len(v) else 84
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def prof(n):
    top=min(84+84//(n-1),32*sum(C(n,i)*abs(n-2*i) for i in range(n+1))//2**n)
    layers=[(32*C(n,d),[K(n,d,j) for j in J]) for d in range(3,n//2+1)]
    out=[]
    for k in range(85,top+1):
        for e in (-1,1):
            slope=(0,-4*e,8*e,-4*e)
            for s in range(n+1):
                p=4*e*((n-12)*s+35)-3*k
                q=-8*e*((n-10)*s+21)+3*k
                a=(k,p,q,32*e-k-p-q)
                lo,hi,res,mod=0,C(n,2),0,1
                for b,w in layers:
                    A,B=dot(a,w),dot(slope,w)
                    if B<0:A,B=-A,-B
                    if B:
                        lo=max(lo,-((b+A)//B));hi=min(hi,(b-A)//B)
                    elif abs(A)>b:break
                    if lo>hi:break
                    h=e*b-A
                    g=gcd(B,64)
                    if h%g:break
                    m=64//g
                    r=(h//g*pow(B//g,-1,m))%m if m>1 else 0
                    if (res-r)%min(m,mod):break
                    if m>mod:mod,res=m,r
                else:
                    for t in range(lo+(res-lo)%mod,hi+1,mod):
                        out.append(tuple(x+t*y for x,y in zip(a,slope)))
    return np.array(out,dtype=np.int64).reshape(-1,4)
def screen(a,rows):
    for w,b in rows:
        if not len(a):break
        g=gcd(*w,b)
        w=[x//g for x in w];b//=g
        # The following check also covers int64 accumulation and taking abs.
        assert max(1,sum(map(abs,w)))*int(np.abs(a).max())<2**62 and b<2**62
        a=a[np.abs(a@w)<=b]
    return a
def equalBuckets(n):
    for m in range(1,n):
        walk={0:1};v=[]
        for t in range(1,8):
            nex=Counter()
            for u,z in walk.items():
                if u<m:nex[u+1]+=z*(m-u)
                if u:nex[u-1]+=z*u
            walk=nex
            if t%2:v.append(walk[1]*m**(7-t))
        yield v,cap(m)*m**7
def matching(n):
    d=lcm(*(C(n,j) for j in J))
    for r in range(1,n//2+1):
        for l in range(r+1):
            w=[]
            for j in J:
                h=j//2
                num=sum((-1)**i*C(l,i)*C(r-l,h-i)*(n-2*l-2*(h-i))
                        for i in range(h+1))
                w.append((d//C(n,j))*num)
            yield w,d*cap(n-r)
def bigBuckets(n,two):
    # m singleton buckets and either one or two exceptional signed buckets.
    # Orienting a whole bucket reverses its singleton term only; allowing all
    # numbers of negative slots realizes the strongest signed bound.
    d=lcm(*(C(n,j) for j in J))
    for c in (range(2,n//2+1) if two else [0]):
        for b in range(max(2,c),n-c+1):
            m=n-b-c; ar=m+1+int(c>0)
            if ar<=7:continue
            for z in range(c+1):
                V=[K(c,i,z) for i in range(8)]
                for y in range(b+1):
                    U=[K(b,i,y) for i in range(8)]
                    w=[]
                    for j in J:
                        single=m*sum(U[i]*V[j-1-i] for i in range(0,j,2))
                        special=sum(U[i]*V[j-i] for i in range(j+1))
                        w.append((d//C(n,j))*(single+special))
                    yield w,cap(ar)*d
def minenergy(total,count):
    q,r=divmod(abs(total),count)
    return count*q*q+(2*q+1)*r
def energies(n,a):
    # 64*fhat(S) is integral by taking the {0,1}-multilinear
    # expansion of (1-f)/2 and substituting (1-x_i)/2.
    return np.array([sum(minenergy(2*int(v),C(n,j)) for v,j in zip(u,J))<=4096
                     for u in a],dtype=bool)
def graph(n,a):
    k,p,q,z=map(int,a)
    D=k-84
    # h_ij=-D-32*T_ij, d_i=64*b_i-2D. Both are nonnegative integers,
    # h_ij<=min(d_i,d_j), and sum_j h_ij=3*w_i-(n-1)*D mod 4.
    E=2*k-2*n*D
    H=-6*p-n*(n-1)*D
    if E<0 or H<0 or H%2:return False
    for m in range(0,min(E,n)+1):
        if not m and E:continue
        if n>m and ((7-n)*D)%4:continue
        l,r=divmod(E,max(1,m))
        if H>(m-1)*E-r*(m-r):continue
        # The maximum available excess is attained by spreading it
        # evenly on the m nonzero vertices. The same choice minimizes energy.
        wenergy=(n-m)*(2*D)**2+(m-r)*(2*D+l)**2+r*(2*D+l+1)**2
        if wenergy+sum(minenergy(2*v,C(n,j)) for v,j in zip((p,q,z),J[1:]))<=4096:
            return True
    return False

remain=[];tot=Counter()
for n in range(11,86):
    a=prof(n)
    a=screen(a,matching(n))
    a=screen(a,equalBuckets(n))
    base=len(a)
    a=a[energies(n,a)]
    en=len(a)
    a=a[np.array([graph(n,u) for u in a],dtype=bool)]
    gr=len(a)
    a=screen(a,bigBuckets(n,False))
    one=len(a)
    if n<=25:a=screen(a,bigBuckets(n,True))
    if len(a):remain.append(n)
    for i,x in enumerate((base,en,gr,one,len(a))):tot[i]+=x
    if base or n<=16:
        print(n,(base,en,gr,one,len(a)), 'k',sorted(Counter(map(int,a[:,0])).items()),flush=True)
print('remaining arities',remain,'totals',dict(tot))
```
