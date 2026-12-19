```python
from math import factorial, comb, isqrt
from collections import defaultdict, Counter

def rows(N):
    W = (N+1)//2
    L = N+W
    fac = [factorial(s) for s in range(L+1)]
    B, H, mid = [], [], []
    p = [1]
    for s in range(L+1):
        b = p+[0]
        h = [b[i]*(b[i]-b[i+1]) for i in range(s+1)]
        B.append([v*v for v in p])
        H.append([h[i]+h[s-1-i] for i in range(s//2)])
        mid.append(h[s//2])
        p = [x+y for x,y in zip([0]+p,p+[0])]
    A = [[0]*(N+1) for _ in range(N+1)]
    prev,cur = [1]+[0]*L,[1]*(L+1)
    for s in range(1,N+1): A[s][1]=1
    for k in range(1,W):
        nxt=fac[:k+2]
        for s in range(k+2,len(cur)-1):
            b=B[s]
            z=cur[s+1]+sum(v*cur[i+1]*cur[s-i] for i,v in enumerate(H[s]))
            if s%2: z+=mid[s]*cur[s//2+1]**2
            nxt.append(z-sum(b[i]*nxt[i]*prev[s-i] for i in range(s)))
        for s in range(k+1,N+1): A[s][k+1]=nxt[s]-cur[s]
        prev,cur=cur,nxt
    for s in range(W,N+1):
        c=[fac[i]*B[s][i] for i in range(s-W+1)]
        for t in range(s-W+1):
            w=sum((-1 if (t-i)%2 else 1)*c[i]*comb(2*(s-i)-1,t-i)
                  for i in range(t+1))
            if s-t==W: assert w==A[s][W]
            else: A[s][s-t]=w
    assert all(sum(A[s])==fac[s] for s in range(1,N+1))
    return A

M=256
A=rows(M)
assert A[17][9]==4142847526101
U=[]
for a in A:
    u=[0]
    for v in a[1:]: u.append(u[-1]+v)
    U.append(u)
print("Gessel rows with independent high-width overlap through",M,flush=True)

def split_end(S,T,C,k,lo):
    if S<=T:
        return (k*(C-S)-1)//((k-1)*S+T)
    r=k*k
    if (lo+1)*(r*S+lo*T)>=C*(lo+r): return lo-1
    b=T+r*S-C
    return (isqrt(b*b+4*T*(r*(C-S)-1))-b)//(2*T)

def lower(x,k,S,T,C):
    if S>T:
        return (x+1)*T-C+(S-T)*(x+1)*k*k//(x+k*k)
    return (x+1)*S-C+(T-S)*x//k

tot=Counter()
last=(0,)
worst4=(0,)
bycut=Counter()
for m in range(97,M+1):
    P={}
    a,c=A[m-1],A[m]
    for j in range(2,m):
        S,T,C=a[j],a[j-1],c[j]
        assert C-T<=(2*m-3)*S
        for k in range(max(1,13-j),min(2*m-4,3*m-5-j)+1):
            d=j+k
            lo=max(193,m,k,d+49-m)
            hi=split_end(S,T,C,k,lo)
            if hi>=lo:
                if hi>=max(lo,4*m): assert S>T and k*k<4*m
                P.setdefault(d,[]).append((k,hi))
    rowlast=(0,)
    rcount=0
    for d,active in P.items():
        lo=max(193,m,d+49-m)
        hi=max(z for k,z in active)
        s=min(M,lo)
        # Freeze B_k at x, but propagate counts from s<=x. This can certify
        # all n>=x without needing Gessel rows out to x, let alone out to hi.
        def good(x):
            q=max((k*k for k,z in active if z>=max(k,x)),default=0)
            if not q: return True
            if q>=s+1: return False
            loss=0
            for k,z in active:
                if z>=max(k,x):
                    j=d-k
                    b=lower(x,k,a[j],a[j-1],c[j])
                    assert b<0
                    loss-=b*U[s][min(k,M)]
            gain=0
            for k in range(min(s,d-1),max(0,d-m-1),-1):
                if (s+1-q)*k*k<s*q: break
                j=d-k
                b=lower(x,k,a[j],a[j-1],c[j])
                if b>0:
                    gain+=b*A[s][k]
                    if gain>loss: return True
            return False
        if good(lo):
            first=lo
        else:
            left,right=lo,min(hi+1,lo+1)
            while not good(right):
                left,right=right,min(hi+1,lo+2*(right-lo))
            while left+1<right:
                t=(left+right)//2
                if good(t): right=t
                else: left=t
            first=right
        if hi>=max(4*m,lo): tot["panels above 4m"]+=1
        if first>max(4*m,lo):
            worst4=max(worst4,(first-1,m,d))
            tot["unsearched indices above 4m"]+=first-max(4*m,lo)
        tot["panels"]+=1
        tot["candidate envelope"]+=hi-lo+1
        tot["certified by growth"]+=hi-first+1
        if first>lo:
            rowlast=max(rowlast,(first-1,d,lo,hi))
            last=max(last,(first-1,m,d,lo,hi))
            tot["prefix panels"]+=1
            rcount+=first-lo
            for cut in (256,320,384,448,512,640,768,1024):
                if first-1>=cut:
                    bycut[cut]=max(bycut[cut],d)
    tot["prefix indices"]+=rcount
    if m%16==0 or m in (97,193):
        print("m, panels, finite prefix indices, last (n,d,lo,hi):",
              m,len(P),rcount,rowlast,flush=True)
print("totals",dict(tot))
print("last finite prefix (n,m,d,lo,hi)",last,"last at/above 4m",worst4)
print("max remaining prefix degree at or beyond each n cut",sorted(bycut.items()))
```
