```python
from math import comb, factorial, isqrt
from collections import defaultdict, Counter

def gessel(N, W):
    L = N + W
    binom = [[comb(s,i) for i in range(s+1)]+[0] for s in range(L+1)]
    H = [[b[i]*(b[i]-b[i+1]) for i in range(s+1)] for s,b in enumerate(binom)]
    B = [[v*v for v in b[:-1]] for b in binom]
    fac = [factorial(s) for s in range(L+1)]
    prev,cur = [1]+[0]*L,[1]*(L+1)
    U = [prev[:N+1],cur[:N+1]]
    for k in range(1,W):
        nxt = fac[:k+2]
        for s in range(k+2,len(cur)-1):
            # cur[i+1]*cur[s-i] pairs indices i and s-1-i; i=s is unpaired.
            h,b = H[s],B[s]
            z = cur[s+1] + sum((h[i]+h[s-1-i]) * cur[i+1]*cur[s-i]
                                for i in range(s//2))
            if s%2:
                z += h[s//2]*cur[s//2+1]**2
            z -= sum(b[i]*nxt[i]*prev[s-i] for i in range(s))
            nxt.append(z)
        U.append(nxt[:N+1])
        prev,cur = cur,nxt
    return U

M,N=96,512
U0=gessel(M,M)
A=[[0]+[U0[k][s]-U0[k-1][s] for k in range(1,M+1)] for s in range(M+1)]
assert all(sum(A[s])==factorial(s) for s in range(1,M+1))
def end(S,T,C,k):
    if S<=T:
        return (k*(C-S)-1)//((k-1)*S+T)
    r=k*k
    b=T+r*S-C
    return (isqrt(b*b+4*T*(r*(C-S)-1))-b)//(2*T)

splits=defaultdict(list)
for m in range(24,M+1):
    for j in range(2,m):
        S,T,C=A[m-1][j],A[m-1][j-1],A[m][j]
        for k in range(1,2*m-3):
            d=j+k
            lo=max(193,m,k,d+49-m)
            if not 13<=d<=3*m-5:
                continue
            hi=end(S,T,C,k)
            if hi>=lo:
                splits[m,d].append((hi,k,C))
                if hi>=max(lo,4*m):
                    assert S>T and k*k<4*m
W=max(d-1 for m,d in splits)
U=gessel(N+1,W)
V=[[U[k][s]-U[k-1][s] for s in range(N+2)] for k in range(1,W+1)]
V=[None]+V
assert all(V[k][s]==A[s][k] for s in range(1,M+1) for k in range(1,W+1))
print("width, candidate (m,d) panels, degree range:",W,len(splits),(min(d for m,d in splits),W+1),flush=True)

checked=Counter()
minimum=None
witness=None
tailstat=Counter()
unclosed=[]
hardest=None
maxhi=(0,)
for (m,d),v in sorted(splits.items()):
    lo=max(193,m,d+49-m)
    hi=max(h for h,k,c in v)
    maxhi=max(maxhi,(hi,m,d))
    K=d-1
    for n in range(lo,min(N,hi)+1):
        R=sum(A[m][d-k]*V[k][n] for k in range(1,K+1) if d-k<=m)
        D=sum(A[m-1][d-k]*V[k][n+1] for k in range(1,K+1) if d-k<m)-R
        checked[n>=4*m]+=1
        if minimum is None or D*minimum[1]<minimum[0]*R:
            minimum=D,R,m,n,d
        if D<0 and witness is None:
            witness=m,n,d,D
    if hi<=N:
        continue
    active=[(k,c) for h,k,c in v if h>N]
    q=max(k for k,c in active)**2
    # Skew concatenation: V[K][s+b] >= V[K][s]*U[K][b].
    # Haar support: U[k][s+b] <= k**(2*b)*U[k][s].
    # These propagate the single positive k=K split against ALL possible losses.
    b=next((t for t in range(1,N+1) if U[K][t]>=q**t),None)
    if b is None:
        unclosed.append((m,d,hi,"no block",q))
        continue
    margin=None
    for s in range(N+1-b,N+1):
        gain=(K-1)*V[K][s]
        loss=sum(c*U[k][s] for k,c in active)
        if margin is None or gain*margin[1]<margin[0]*loss:
            margin=gain,loss,s
    if margin[0]<=margin[1]:
        unclosed.append((m,d,hi,"base",b,margin[2],1000*margin[0]//margin[1]))
    else:
        tailstat["panels"]+=1
        tailstat["coefficients"]+=hi-N
        tailstat["largest block"]=max(tailstat["largest block"],b)
        cand=(*margin[:2],m,d,b,margin[2],q)
        if hardest is None or cand[0]*hardest[1]<hardest[0]*cand[1]:
            hardest=cand
print("exact full convolutions below 4m, at/above 4m:",checked[False],checked[True])
a,b,*key=minimum
print("minimum D/R: (m,n,d), floor(10^12 D/R):",key,10**12*a//b)
print("negative full coefficient:",witness)
print("max candidate endpoint (n,m,d):",maxhi)
print("certified residual tails after 512:",dict(tailstat))
if hardest:
    a,b,*key=hardest
    print("weakest tail certificate (m,d,block,base s,max negative k^2), floor(1000 gain/loss):",key,1000*a//b)
print("unclosed tails:",len(unclosed),unclosed[:20])
```
