```python
from math import comb
from functools import lru_cache
from collections import Counter

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
@lru_cache(None)
def H(n,r,j):
    return sum((-1)**i*C(j,i)*C(n-j,r-i) for i in range(j+1))
def parts(n,k,m):
    if n==0:
        if not k: yield ()
        return
    for i in range(m,k//n+1):
        for p in parts(n-1,k-i,i): yield (i,)+p

# Write g_S = 16 fhat(S). Boolean Mobius differences at + give
# sum_{S >= I} g_S divisible by 2^(5-|I|) for nonempty I.
# Fix a pair; let T,U be the sums of its incident triples, quints.
# Thus T+U=0 mod 8. Summing the congruence for incident triples gives
# T+3U=0 mod 4. In particular T and U are both even.
def search(n,K,u,r,ps):
    d=K-35
    b=40*u-2*K-8*u*r
    c=16*u-K-b
    high=2*((-d)//2)
    if 3*b > high*C(n,2): return []
    S=[]
    for l in range(n+1):
        z=16*C(n,l)-K*H(n,l,1)-b*H(n,l,3)-c*H(n,l,5)
        if z%32 or not 0<=z<=32*C(n,l): return []
        S.append(z//32)

    @lru_cache(None)
    def row(a,B,e):
        Q=16*u*e-a-B
        D=[0]
        total=0
        for l in range(n):
            num=a*C(n-1,l)+B*H(n-1,l,2)+Q*H(n-1,l,4)
            if num%16: return None
            v=num//16
            total+=abs(v)
            z=S[l]-D[-1]+v
            if not max(0,S[l+1]-C(n-1,l+1))<=z<=min(S[l+1],C(n-1,l)):
                return None
            D.append(z)
        cost=max((256*total+(1<<(n-1))-1)//(1<<(n-1)),a*a+abs(B)+abs(Q),16*a)
        return D,cost

    @lru_cache(None)
    def pair(h,k):
        a,B,e=h
        a1,B1,e1=k
        D=row(*h)[0]; F=row(*k)[0]
        out=[]
        for T in range(-high-2*min(a,a1),high+1,2):
            for m in (0,1): # f on this two-set differs from u iff m=1
                U=8*u*(e+e1-m)-T
                E=[0,0]
                for l in range(n-1):
                    v=T*H(n-2,l,1)+U*H(n-2,l,3)
                    if v%8: break
                    z=-v//8-S[l]+D[l]+F[l]-E[l]+D[l+1]+F[l+1]-2*E[l+1]
                    j=l+2
                    if not (0<=z<=C(n-2,j-2) and
                            0<=D[j]-z<=C(n-2,j-1) and 0<=F[j]-z<=C(n-2,j-1) and
                            0<=S[j]-D[j]-F[j]+z<=C(n-2,j)): break
                    E.append(z)
                else: out.append((T,m))
        return out

    hits=[]
    for p in ps:
        W=sum(x*x for x in p)
        if W+abs(b)+abs(c)>256: continue
        def low(x,y): return -high-2*min(x,y)
        if any(low(x,y)>high for i,x in enumerate(p) for y in p[i+1:]): continue
        if sum(low(x,y) for i,x in enumerate(p) for y in p[i+1:])>3*b: continue
        cap=1280-4*W-2*abs(b)
        opt={}
        for a in set(p):
            lo=sum(low(a,y) for y in p)-low(a,a)
            hi=high*(n-1)
            opt[a]=[(a,B,e) for B in range(-((-lo)//2),hi//2+1)
                     if (B+2*a)%4==0 for e in (0,1) if row(a,B,e)]
        # Each vertex must extend to a star with its matched pair sums 2B
        # and its prescribed number of differing two-sets through that vertex.
        changed=True
        while changed and all(opt.values()):
            changed=False
            for a in opt:
                keep=[]
                for h in opt[a]:
                    a0,B,e=h
                    target=row(*h)[0][2]
                    if u==-1: target=n-1-target
                    reach={(0,0)}
                    for y in list(p[:p.index(a)])+list(p[p.index(a)+1:]):
                        edge={v for k in opt[y] for v in pair(h,k)}
                        reach={(s+t,z+m) for s,z in reach for t,m in edge
                               if s+t>=2*B and z+m<=target}
                        if not reach: break
                    if (2*B,target) in reach: keep.append(h)
                changed |= (len(keep)!=len(opt[a]))
                opt[a]=keep
        if not all(opt.values()): continue
        dp={(0,0):0}
        for a in sorted(p,key=lambda a:len(opt[a])):
            nd={}
            for (s,z),v in dp.items():
                for h in opt[a]:
                    _,B,e=h
                    key=(s+B,z+e)
                    nv=v+row(*h)[1]
                    if key[0]>=3*b and key[1]<=r and nv<=cap and nv<nd.get(key,cap+1):
                        nd[key]=nv
            dp=nd
        if (3*b,r) in dp:
            hits.append((p,opt))
    return hits

hits={}
for n in range(13,37):
    for K in range(36,35*n//(n-1)+1):
        ps=list(parts(n,K,K-35))
        for u in (-1,1):
            for r in range(n+1):
                sol=search(n,K,u,r,ps)
                if sol: hits[n,K,u,r]=sol
    rec=[(K,u,r,len(v)) for (m,K,u,r),v in hits.items() if m==n]
    if rec: print(n,rec)
print("total",sum(map(len,hits.values())))
for k,ss in list(hits.items())[:5]:
    p,opt=ss[0]
    print(k,dict(Counter(p)),opt)
```
