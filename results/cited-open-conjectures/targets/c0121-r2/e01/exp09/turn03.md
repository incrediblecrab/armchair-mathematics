```python
from math import comb
from fractions import Fraction
from functools import lru_cache
from random import Random
from itertools import product
from collections import Counter

@lru_cache(120000)
def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def arm(g,a,b,s,K):
    P, U = a+b, a+b if g==1 else a
    @lru_cache(None)
    def W(t,k,m):
        # t selected inner sources; k of them force the outer sink,
        # m of those k copies also contain the endpoint vertex.
        v = K-t
        if not (0 <= v <= min(s,U) and k <= s):
            return 0
        return sum(B(m,h)*B(U-m,v-h)*B(P-k-v+h,s-k-v+h)
                   for h in range(max(0,v-(U-m)),min(m,v)+1))
    def row(f,l,r):
        out = [0]*(f+l+r+1)
        for x,y,z in product(range(f+1),range(l+1),range(r+1)):
            t,k = x+y+z,x+y
            out[t] += B(f,x)*B(l,y)*B(r,z)*W(t,k,k if g==1 else x)
        return out
    return row

def slices(g,a,b,c,H,s,K,u,R,neighbors):
    offsets = (0,-1,1) if neighbors else (0,)
    left = [arm(g,a,b,s,K+d) for d in offsets]
    right = [arm(g,a,c,u,R+d) for d in offsets]
    pairs = [(0,0)] + ([(1,0),(2,0),(0,1),(0,2)] if neighbors else [])
    out = [[0]*(2*H+1) for p in pairs]
    for f in range(min(H,a)+1):
        for l in range(max(0,H-f-c),min(b,H-f)+1):
            r = H-f-l
            w = B(a,f)*B(b,l)*B(c,r)
            L = [row(f,l,r) for row in left]
            V = [row(f,r,l) for row in right]
            for A,(i,j) in zip(out,pairs):
                for t,n in enumerate(L[i]):
                    if n:
                        wn = w*n
                        for z,m in enumerate(V[j]):
                            if m:
                                A[t+z] += wn*m
    return out

# Cross-check the sparse extraction on whole small products, independently
# generating successor-closed sets without conditioning on sink 4.
def brute(g,a,b,c):
    terms = Counter({(0,)*6:1})
    for (lo,hi),power in zip(((1,7),(1 if g==1 else 2,5),(3,7 if g==1 else 6)),(a,b,c)):
        marks = Counter()
        for bits in product(range(2),repeat=hi-lo+1):
            e = [0]*8
            e[lo:hi+1] = bits
            if any(e[i]>e[j] for i in range(lo,hi+1) if i%2
                   for j in (i-1,i+1) if lo<=j<=hi):
                continue
            marks[e[4],e[2],e[1]+e[3],e[6],e[5]+e[7],e[3]+e[5]] += 1
        for _ in range(power):
            T = Counter()
            for v,m in terms.items():
                for w,n in marks.items():
                    T[tuple(x+y for x,y in zip(v,w))] += m*n
            terms=T
    return terms

for g in (1,2):
    a=b=c=1
    T=brute(g,a,b,c)
    for H,s,K,u,R in {v[:-1] for v in T}:
        assert slices(g,a,b,c,H,s,K,u,R,False)[0] == [
            T[H,s,K,u,R,q] for q in range(2*H+1)]
    print("independent extraction agrees",g,len(T),flush=True)

rng = Random(934082)
def choose(hi):
    return rng.choice((0,1 if hi else 0,hi,max(hi-1,0),hi//2,
                       rng.randrange(hi+1),rng.randrange(hi+1)))
def KR(P,U,s,H):
    hi=min(U,s)
    # Include both sides of the endpoint-source support threshold.
    return rng.choice((choose(hi),hi+rng.randrange(H+1),
                       max(0,hi-rng.randrange(H+1)),rng.randrange(hi+H+1)))
def run():
    for H,reps in ((1,7000),(2,7000),(3,3500),(4,1600),(6,400)):
        cnt=Counter()
        tight={}
        for case in range(reps):
            g=1+case%2
            n=rng.choice((16,31,64,127,256,511,1024))
            a=rng.choice((0,1,n//3,choose(n),rng.randrange(n+1)))
            b=choose(n-a)
            c=n-a-b
            s,u=choose(a+b),choose(a+c)
            K=KR(a+b,a+b if g==1 else a,s,H)
            R=KR(a+c,a+c if g==1 else a,u,H)
            pars=(g,(a,b,c),H,s,K,u,R)
            C,KL,KRt,RL,RR=slices(g,a,b,c,H,s,K,u,R,True)
            nz=[q for q,x in enumerate(C) if x]
            if nz:
                cnt["nonempty central slices"]+=1
                if len(nz)!=nz[-1]-nz[0]+1:
                    print("CENTRAL GAP",pars,C); return
            for j,X,Y,Z in ((4,C[:-2],C[1:-1],C[2:]),(2,KL,C,KRt),(6,RL,C,RR)):
                for i,(x,y,z) in enumerate(zip(X,Y,Z)):
                    if x and z:
                        q=i+(j==4)
                        p,d=y*y,x*z
                        cnt[j]+=1
                        if p<d:
                            print("FAIL",pars,"direction",j,"q",q,"triple",(x,y,z),
                                  "determinant",p-d,"central slice",C,flush=True)
                            return
                        if p==d:
                            cnt["equality"]+=1
                        if j not in tight or p*tight[j][1]<d*tight[j][0]:
                            tight[j]=(p,d,pars,q)
                        # Extra comparison only for central slices: binomial of degree 2H.
                        if j==4 and p*q*(2*H-q)<d*(q+1)*(2*H-q+1):
                            cnt["below binomial curvature"]+=1
        # Exact rationals can have hundreds of digits. Print an exact tight
        # interval of width 10^-6, plus the parameters that define the ratio.
        print("H,draws",H,reps,"counts",dict(cnt),"min ratio floors at scale 10^6, case, q",
              {j:(10**6*p//d,pars,q) for j,(p,d,pars,q) in tight.items()},flush=True)
run()
```
