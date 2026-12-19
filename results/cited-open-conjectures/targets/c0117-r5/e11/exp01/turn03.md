```python
from math import comb, factorial, isqrt
from fractions import Fraction
from collections import Counter

def gessel(N,W):
    L=N+W
    B=[[comb(s,i) for i in range(s+1)]+[0] for s in range(L+1)]
    H=[[b[i]*(b[i]-b[i+1]) for i in range(s+1)] for s,b in enumerate(B)]
    B=[[v*v for v in b[:-1]] for b in B]
    fac=[factorial(s) for s in range(L+1)]
    prev,cur=[1]+[0]*L,[1]*(L+1)
    U=[prev[:N+1],cur[:N+1]]
    for k in range(1,W):
        nxt=fac[:k+2]
        for s in range(k+2,len(cur)-1):
            h,b=H[s],B[s]
            z=cur[s+1]+sum((h[i]+h[s-1-i])*cur[i+1]*cur[s-i] for i in range(s//2))
            if s%2: z+=h[s//2]*cur[s//2+1]**2
            nxt.append(z-sum(b[i]*nxt[i]*prev[s-i] for i in range(s)))
        U.append(nxt[:N+1])
        prev,cur=cur,nxt
    return U

M,N=96,512
U0=gessel(M,M)
A=[[0]+[U0[k][s]-U0[k-1][s] for k in range(1,M+1)] for s in range(M+1)]
assert all(sum(A[s])==factorial(s) for s in range(1,M+1))
def end(S,T,C,k):
    if S<=T: return (k*(C-S)-1)//((k-1)*S+T)
    r=k*k
    b=T+r*S-C
    return (isqrt(b*b+4*T*(r*(C-S)-1))-b)//(2*T)

panels={}
for m in range(24,M+1):
    for j in range(2,m):
        S,T,C=A[m-1][j],A[m-1][j-1],A[m][j]
        for k in range(1,2*m-3):
            d=j+k
            lo=max(193,m,k,d+49-m)
            if not 13<=d<=3*m-5: continue
            hi=end(S,T,C,k)
            if hi>=lo: panels[m,d]=max(hi,panels.get((m,d),0))
W=max(d for m,d in panels)-1
U=gessel(N+1,W)
V=[None]+[[a-b for a,b in zip(U[k],U[k-1])] for k in range(1,W+1)]
assert all(V[k][s]==A[s][k] for k in range(1,W+1) for s in range(1,M+1))

# B_k(s) below is a nondecreasing lower bound on mean split contribution.
# V_k(s+1) >= E_k(s)*V_k(s), E_k(s)=(s+1)k²/(s+k²), directly by branching.
# If q=max_{B_k<0} k², losses bounded using U_k grow at most q per step;
# gains with E_k>=q grow at least q. A successful anchor never expires.
def anchor(terms,s):
    data=[]
    for k,S,T,C in terms:
        r=k*k
        E=Fraction((s+1)*r,s+r)
        B=((s+1)*T+(S-T)*E-C if S>T else
           (s+1)*S+Fraction((T-S)*s,k)-C)
        data.append((k,E,B))
    q=max((k*k for k,E,B in data if B<0),default=0)
    loss=sum(-B*U[k][s] for k,E,B in data if B<0)
    gain=sum(B*V[k][s] for k,E,B in data if B>0 and E>=q)
    return gain,loss,q

count=Counter()
last=(0,)
worst=None
prefixmin=None
unclosed=[]
for (m,d),hi in sorted(panels.items()):
    lo=max(193,m,d+49-m)
    assert d<=lo
    terms=[(k,A[m-1][d-k],A[m-1][d-k-1],A[m][d-k])
           for k in range(1,d) if 1<=d-k<=m]
    def good(s):
        g,l,q=anchor(terms,s)
        return g>l
    right=min(hi+1,N)
    if not good(right):
        unclosed.append((m,d,hi))
        first=right+1
    else:
        left=lo
        while left<right:
            mid=(left+right)//2
            if good(mid): right=mid
            else: left=mid+1
        first=left
        g,l,q=anchor(terms,first)
        count["panels passing at lo"]+=first==lo
        count["interval indices certified by growth"]+=max(0,hi-first+1)
        last=max(last,(first,m,d,hi,q))
        if l:
            ratio=g/l
            if worst is None or ratio<worst[0]: worst=ratio,m,d,first,q
        if first>lo: assert not good(first-1)
    for n in range(lo,min(hi,first-1)+1):
        R=sum(C*V[k][n] for k,S,T,C in terms)
        D=sum(S*V[k][n+1] for k,S,T,C in terms)-R
        count["prefix coefficients"]+=1
        if D<=0:
            print("nonpositive full coefficient",m,n,d,D,flush=True)
            assert D>=0
        if prefixmin is None or D*prefixmin[1]<prefixmin[0]*R: prefixmin=D,R,m,n,d
print("panels, totals:",len(panels),dict(count))
print("latest first successful anchor (s,m,d,hi,q):",last)
print("unclosed:",len(unclosed),unclosed[:20])
if worst:
    ratio,*key=worst
    print("weakest growth anchor (m,d,s,q), floor(10^9 gain/loss):",key,10**9*ratio.numerator//ratio.denominator)
if prefixmin:
    a,b,*key=prefixmin
    print("prefix minimum (m,n,d), floor(10^12 D/R):",key,10**12*a//b)
```
