```python
from math import comb, factorial, isqrt
from collections import Counter

def rows(N):
    W=(N+1)//2
    L=N+W
    fac=[factorial(i) for i in range(L+1)]
    B,H,mid=[],[],[]
    p=[1]
    for s in range(L+1):
        b=p+[0]
        h=[b[i]*(b[i]-b[i+1]) for i in range(s+1)]
        B.append([u*u for u in p])
        H.append([h[i]+h[s-1-i] for i in range(s//2)])
        mid.append(h[s//2])
        p=[x+y for x,y in zip([0]+p,p+[0])]
    A=[[0]*(N+1) for _ in range(N+1)]
    prev,cur=[1]+[0]*L,[1]*(L+1)
    for s in range(1,N+1): A[s][1]=1
    for k in range(1,W):
        nxt=fac[:k+2]
        for s in range(k+2,len(cur)-1):
            z=cur[s+1]+sum(v*cur[i+1]*cur[s-i] for i,v in enumerate(H[s]))
            if s%2: z+=mid[s]*cur[s//2+1]**2
            nxt.append(z-sum(B[s][i]*nxt[i]*prev[s-i] for i in range(s)))
        for s in range(k+1,N+1): A[s][k+1]=nxt[s]-cur[s]
        prev,cur=cur,nxt
    for s in range(W,N+1):
        c=[fac[i]*B[s][i] for i in range(s-W+1)]
        for t in range(s-W+1):
            w=sum((-1 if (t-i)%2 else 1)*c[i]*comb(2*(s-i)-1,t-i)
                  for i in range(t+1))
            if s-t==W: assert w==A[s][W]
            else: A[s][s-t]=w
    assert all(sum(a)==fac[s] for s,a in enumerate(A) if s)
    return A

M=256
A=rows(M)
U=[]
for a in A:
    u=[0]
    for v in a[1:]: u.append(u[-1]+v)
    U.append(u)

def lower(x,k,S,T,C):
    if S>T: return (x+1)*T-C+(S-T)*(x+1)*k*k//(x+k*k)
    return (x+1)*S-C+(T-S)*x//k

def end(S,T,C,k):
    r=k*k
    b=T+r*S-C
    return (isqrt(b*b+4*T*(r*(C-S)-1))-b)//(2*T)

counts=Counter()
failed=[]
largest=(0,)
worst=None
tightest_full=None
for m in range(24,M+1):
    a,c=A[m-1],A[m]
    x=max(193,4*m)
    P={}
    for j in range(2,m):
        S,T,C=a[j],a[j-1],c[j]
        assert C-T<=(2*m-3)*S
        if S<=T: continue
        for k in range(max(1,13-j),isqrt(4*m-1)+1):
            d=j+k
            if lower(x,k,S,T,C)<0:
                hi=end(S,T,C,k)
                assert hi>=x and d+49-m<=x and d<=3*m-5
                P[d]=max(hi,P.get(d,0))
    s=min(x,M)
    steps=x-s
    for d,hi in P.items():
        counts["panels"]+=1
        counts["interval indices"]+=hi-x+1
        largest=max(largest,(hi,m,d))
        assert d-1<=min(s,m-1)
        B=[0]+[lower(x,k,a[d-k],a[d-k-1],c[d-k]) for k in range(1,d)]
        q=max(k*k for k in range(1,d) if B[k]<0)
        loss=sum(-B[k]*U[s][k]*(k*k)**steps for k in range(1,d) if B[k]<0)
        method=None
        gain=0
        # A sum over consecutive positive widths [l,b] is U_b-U_{l-1}.
        # Propagate U_b by its nondecreasing Haar moment ratio, and the two
        # types of subtracted terms by their respective spectral endpoints.
        for b in range(d-1,0,-1):
            if B[b]<=0: continue
            r=U[s][b]//U[s-1][b]
            if r<q: continue
            high=U[s][b]*r**steps
            p=B[b]
            for l in range(b,0,-1):
                p=min(p,B[l])
                if p<=0: break
                j=l-1
                if j*j>r: continue
                g=p*(high-U[s][j]*(j*j)**steps)
                if g>loss:
                    gain,method=g,"band"
                    break
            if method: break
        if not method:
            # A(n,b) >= A(t,b) U_b(n-t) by skew concatenation.
            for b in range(d-1,0,-1):
                if B[b]<=0: continue
                for t in sorted({b,2*b,4*b,8*b,s//2,s},reverse=True):
                    if not b<=t<=min(M,x-2): continue
                    v=min(M,x-t)
                    r=U[v][b]//U[v-1][b]
                    if r<q: continue
                    g=B[b]*A[t][b]*U[v][b]*r**(x-t-v)
                    if g>loss:
                        gain,method=g,"skew"
                        break
                if method: break
        if method:
            counts[method]+=1
            if worst is None or gain*worst[1]<worst[0]*loss:
                worst=gain,loss,m,d,x,q,method
        else:
            failed.append((m,d,x,hi,q))
        if x<=M-1:
            R=sum(c[d-k]*A[x][k] for k in range(1,d))
            D=sum(a[d-k]*A[x+1][k] for k in range(1,d))-R
            counts["full boundary coefficients"]+=1
            if D<=0: print("nonpositive full coefficient",m,x,d,D,flush=True)
            if tightest_full is None or D*tightest_full[1]<tightest_full[0]*R:
                tightest_full=D,R,m,x,d
    if m%32==0:
        print("through",m,"panels",counts["panels"],"unclosed",len(failed),flush=True)

print("counts:",dict(counts))
print("greatest candidate endpoint (hi,m,d):",largest)
if worst:
    g,l,*key=worst
    print("weakest accepted certificate (m,d,x,q,method), floor(10^6 gain/loss):",key,10**6*g//l)
if tightest_full:
    D,R,*key=tightest_full
    print("tightest full boundary coefficient (m,n,d), floor(10^12 D/R):",key,10**12*D//R)
print("unclosed panels:",len(failed),"first:",failed[:8],"last:",failed[-8:])
print("unclosed by degree:",sorted(Counter(d for m,d,x,hi,q in failed).items()))
```
