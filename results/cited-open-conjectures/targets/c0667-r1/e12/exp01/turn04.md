```python
from functools import lru_cache
from math import isqrt
from collections import Counter

Q, P = 1 << 32, 1 << 180
Ls = (4393828086496,1464609362165,488203120721,162734373573,54244791190,
      18071626956,95877598841340315,30319158892655616,9587759884134031,
      3031915889265561,958775988413402,303191588926555,95877598841339,
      30319158892655,9391216425064)

def up(a,b): return -(-a//b)
def sqrtup(a): return isqrt(a-1)+1 if a else 0

def dets(k,d,a,B):
    prev,cur=a,a*a-k*B*B
    for _ in range(d):
        prev,cur=cur,a*cur-B*B*prev
    return prev,cur

@lru_cache(None)
def broom(k,d,B):
    lo,hi=2*B,9*B
    if dets(k,d,lo,B)[1]>=0: return lo,lo
    while hi-lo>1:
        a=(hi+lo)//2
        if dets(k,d,a,B)[1]<0: lo=a
        else: hi=a
    return lo,hi

@lru_cache(None)
def Mbound(d,t):
    return min((t+max(d-1,0))*Q,2*Q+sqrtup((t*t+4)*Q*Q))

@lru_cache(None)
def relocated(d,m,t):
    D=m-t+int(d>0)
    M=Mbound(d,t)
    c=t+int(d>=2)
    s=up(D*Q+M+sqrtup((D*Q-M)**2+4*c*Q*Q),2)
    return min(sqrtup(s*Q),relocated(d,m,t-1) if t else broom(m,d,Q)[1])

@lru_cache(None)
def transfer(R):
    a=b=Q
    out=[a]
    for _ in range(75):
        b+=up((R-2*Q)*a,Q)
        a+=b
        out.append(a)
    return out

@lru_cache(350000)
def inverse_bounds(h,d,t,lo,hi):
    D=h-d-1-t+int(d>0)
    hub=min(h*Q,up(2*((h-1)*Q-lo)*Q*Q,lo*(lo-Q)))
    old=new=hub
    s0,s1=lo*lo//Q,up(hi*hi,Q)
    M=Mbound(d,t)
    if s0>M:
        cmax=t+int(d>=2)
        cmin=int(t>0 or d>=2)
        y=up(cmax*Q**3,(s0-M)**2)
        z=up(Q*(2*s0-M)*(s1-D*Q),s0*(s0-M))-cmin*Q**3//(s1*(s1-M))
        old=min(hub,2*(Q+y))
        new=min(old,2*(Q+z)) if z>=0 else 0
    f=transfer(hi)[d]**2
    return old*f,new*f

@lru_cache(None)
def limbs(h):
    rows=[]
    for d in range(h):
        m=h-d-1
        for t in range(m+1):
            D=m-t+int(d>0)
            if D<3: continue
            c=t+int(d>=2)
            hi=min(relocated(d,m,t),D*Q,sqrtup((D+c)*Q*Q))
            lo=max(broom(m-t,d,Q)[0],isqrt(D*Q*Q))
            if hi<=2*Q or hi<lo: continue
            old,new=inverse_bounds(h,d,t,lo,hi)
            rows.append((old,new,d,t,lo,hi))
    return sorted(rows,reverse=True)

def refine(k,d,j,e,U):
    l,r=broom(k,d,P)
    L,R=broom(j,e,P)
    if max(l-R,L-r)>=U: return 'sep'
    a=max(r,R,min(r,R)+U)+1
    v,w=dets(k,d,a,P)
    V,W=dets(j,e,a,P)
    assert min(v,w,V,W)>0
    return 'res' if P*P*v*V>=w*W else 'rank'

expected=(32,35,45,49,49,53,53,57,42,45,59,63,63,67,67)
total=Counter()
for n,Lgap in enumerate(Ls,61):
    B=1 << (104 if n<=66 else 128)
    A=Lgap+3
    cutoff=Q**6*B**2//A**2
    c=Counter()
    ranked=[]
    for h in range(6,n//2+1):
        H=n-h
        left,right=limbs(h),limbs(H)
        for i,(w,v,d,t,lo,hi) in enumerate(left):
            for j in range(i if h==H else 0,len(right)):
                W,V,e,u,Lo,Hi=right[j]
                if w*W<=cutoff: break
                if lo>Hi+1 or Lo>hi+1: continue
                x,y=inverse_bounds(h,d,t,max(lo,Lo-1),min(hi,Hi+1))
                X,Y=inverse_bounds(H,e,u,max(Lo,lo-1),min(Hi,hi+1))
                old=min(x,w)*min(X,W)
                new=min(y,v)*min(Y,V)
                assert new<=old
                if t+u:
                    c['pos_compared']+=1
                    c['pos_stronger']+=new<old
                    c['old_pos_pass']+=old>cutoff
                    c['new_pos_pass']+=new>cutoff
                    if new>cutoff: print("POSITIVE SURVIVOR",n,h,d,t,H,e,u)
                else:
                    c['old_broom_pass']+=old>cutoff
                    if new<=cutoff: continue
                    c['new_broom_pass']+=1
                    k,k2=h-1-d,H-1-e
                    status=refine(k,d,k2,e,A*(P//B))
                    c[status]+=1
                    if status=='rank':
                        ranked.append((k,d,k2,e))
    assert c['new_broom_pass']==expected[n-61] and not c['new_pos_pass']
    assert c['sep']+c['res']+c['rank']==c['new_broom_pass']
    print(n,dict(c),'ranked cuts',ranked,flush=True)
    total.update(c)
print("TOTAL",dict(total))
```
