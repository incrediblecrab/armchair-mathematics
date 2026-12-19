```python
from math import comb, factorial, isqrt
from collections import Counter

def gessel(N,W):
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
    prev,cur=[1]+[0]*L,[1]*(L+1)
    U=[prev[:N+1],cur[:N+1]]
    for k in range(1,W):
        nxt=fac[:k+2]
        for s in range(k+2,len(cur)-1):
            z=cur[s+1]+sum(v*cur[i+1]*cur[s-i] for i,v in enumerate(H[s]))
            if s%2: z+=mid[s]*cur[s//2+1]**2
            nxt.append(z-sum(B[s][i]*nxt[i]*prev[s-i] for i in range(s)))
        U.append(nxt[:N+1])
        prev,cur=cur,nxt
    return U

N,W=385,34
U=gessel(N,W)
A=[[u-v for u,v in zip(U[k],U[k-1])] if k else [0]*(N+1)
   for k in range(W+1)]
assert A[9][17]==4142847526101
assert all(sum(A[k][s] for k in range(1,s+1))==factorial(s) for s in range(1,W+1))

def lower(x,k,S,T,C):
    if S>T: return (x+1)*T-C+(S-T)*(x+1)*k*k//(x+k*k)
    return (x+1)*S-C+(T-S)*x//k

def terms(m,d):
    return [(k,A[d-k][m-1],A[d-k-1][m-1],A[d-k][m]) for k in range(1,d)]

def band(s,x,B):
    neg=[k for k in range(1,len(B)) if B[k]<0]
    q=max(k*k for k in neg)
    loss=sum(-B[k]*U[k][s]*(k*k)**(x-s) for k in neg)
    best=(0,0,0,0)
    for b in range(1,len(B)):
        if B[b]<=0: continue
        r=U[b][s]//U[b][s-1]
        if r<q: continue
        high=U[b][s]*r**(x-s)
        p=B[b]
        for l in range(b,0,-1):
            p=min(p,B[l])
            if p<=0: break
            j=l-1
            if j*j<=r:
                g=p*(high-U[j][s]*(j*j)**(x-s))
                best=max(best,(g,l,b,r))
    return best,loss,q

counts=Counter()
worst=None
unclosed=[]
for m in range(238,257):
    x=4*m
    for d in (33,34,35):
        B=[0]+[lower(x,*v) for v in terms(m,d)]
        if min(B)>=0: continue
        if band(256,x,B)[0][0]>band(256,x,B)[1]: continue
        counts["old failures reproduced"]+=1
        found=False
        for s in (288,320,352,384):
            (gain,l,b,r),loss,q=band(s,x,B)
            if gain>loss:
                counts[s]+=1
                if worst is None or gain*worst[1]<worst[0]*loss:
                    worst=gain,loss,m,d,x,s,l,b,r,q
                found=True
                break
        if not found: unclosed.append((m,d,x,q))
print("41-panel recheck by first passing anchor:",dict(counts))
print("unclosed:",unclosed)
if worst:
    g,l,*info=worst
    print("weakest accepted (m,d,x,s,band lo,band hi,growth floor,q), floor(10^6 gain/loss):",info,10**6*g//l)

# Direct Gessel test of the actual width aggregate, not just its lower bound.
# Of all rank extensions ending with width <=k, exactly (n+1)U_{k-1}(n)
# come from a permutation of width <k. The rest preserve width k.
cnt=Counter()
first=None
maxk=(0,)
minD=None
for m in range(24,97):
    x=max(193,4*m)
    for d in range(13,24):
        t=terms(m,d)
        if all(lower(x,*v)>=0 for v in t): continue
        for n in range(x,N):
            if all(lower(n,*v)>=0 for v in t): break
            R=D=0
            negs=[]
            for k,S,T,C in t:
                w=A[k][n]
                eW=U[k][n+1]-(n+1)*U[k-1][n]
                assert k*w<=eW<=n*w
                assert (n+k*k)*eW>=(n+1)*k*k*w
                assert k*eW<=(k*(n+1)-n)*w
                contribution=(S-T)*eW+((n+1)*T-C)*w
                if contribution<0:
                    assert S>T and k*k<4*m
                    negs.append((k,d-k,contribution))
                    maxk=max(maxk,(k,m,n,d))
                D+=contribution
                R+=C*w
            assert D==sum(S*A[k][n+1] for k,S,T,C in t)-R
            cnt["full candidate coefficients"]+=1
            cnt["coefficients with a genuinely negative split"]+=bool(negs)
            cnt["negative splits"]+=len(negs)
            if D<=0:
                print("nonpositive full coefficient:",m,n,d,D,flush=True)
                assert D>=0
            if negs:
                key=(m,n,d,negs[0][0])
                if first is None or key<first[0]: first=key,negs[0][2],D,R
            if minD is None or D*minD[1]<minD[0]*R: minD=D,R,m,n,d
print("exact split/full tests, n<=384:",dict(cnt))
print("largest actual negative width (k,m,n,d):",maxk)
if first:
    key,z,D,R=first
    print("first observed genuinely negative split (m,n,d,k):",key,
          "split sign, floor(10^12 split/R), floor(10^12 D/R):",-1,10**12*z//R,10**12*D//R)
if minD:
    D,R,*key=minD
    print("minimum full D/R (m,n,d), floor(10^12 D/R):",key,10**12*D//R)
```
