```python
from functools import lru_cache
from itertools import product
from math import prod, factorial
from time import monotonic
import numpy as np

P = 65537

def shapes(n):
    return [(a,b,c,n-a-b-c) for a in range(n,0,-1)
            for b in range(min(n-a,a),0,-1)
            for c in range(min(n-a-b,b),0,-1) if 0 <= n-a-b-c <= c]

def sources(L):
    def rec(t):
        k=len(t[0])
        if k==1:
            if t[0][0]%3==0:
                yield t
        else:
            a=t[0]
            for b in product(*(range(y,x+1) for x,y in zip(a,a[1:]))):
                if (sum(a)-sum(b))%3==(0,0,1,2)[k-1]:
                    yield from rec((b,)+t)
    return sorted(rec((L,)))

def raw(L):
    top=L+(0,)
    def inter(a,b):
        return all(x>=z>=y for x,y,z in zip(a,a[1:],b))
    @lru_cache(None)
    def opts(a,b,h):
        low=tuple(x-(k==h) for k,x in enumerate(b))
        ans=[]
        for i,v in enumerate(a):
            if not v or (i+1<len(a) and v==a[i+1]): continue
            c=a[:i]+(v-1,)+a[i+1:]
            if not inter(c,low): continue
            z=v-i
            num=prod(z-y+k for k,y in enumerate(b) if k!=h)
            den=prod(z-y+k for k,y in enumerate(a) if k!=i)
            if num: ans.append((i,c,num*pow(den,-1,P)%P))
        return ans
    @lru_cache(60000)
    def step(t,j):
        def rec(k,h,rows,f):
            if k==4:
                if inter(top,rows[-1]): yield rows,f
            else:
                for i,c,g in opts(t[k],t[k-1] if k else (),h):
                    yield from rec(k+1,i,rows+(c,),f*g%P)
        return tuple(rec(j,-1,t[:j],1))
    S=sources(L); cols={}
    for t in S:
        ss=(0,)+tuple(map(sum,t))
        C={}
        for j in range(4):
            w=ss[j+1]-ss[j]
            vec={t:1}
            for d in range(1,w-w%3+1):
                nv={}
                for a,x in vec.items():
                    for b,y in step(a,j):
                        nv[b]=nv.get(b,0)+x*y
                vec={a:y%P for a,y in nv.items() if y%P}
                if d%3==0:
                    for a,y in vec.items():
                        assert a not in C
                        C[a]=(y,(w-d)*y%P)
        cols[t]=C
    step.cache_clear(); opts.cache_clear()
    return S,cols

def block(S,C,sg):
    O=[]
    for t in S:
        x=t[0][0]; u,v=t[1]
        s=((u+v-x,),)+t[1:]
        if t<s:
            O.append(((t,1),(s,sg*(-1)**v*(factorial(u-x)//factorial(x-v))%P)))
        elif t==s and sg==(-1)**v:
            O.append(((t,1),))
    rows=sorted({a for orb in O for t,_ in orb for a in C[t]})
    idx={a:i for i,a in enumerate(rows)}
    A=np.zeros((len(rows),len(O)),dtype=np.int64); B=A.copy()
    for j,orb in enumerate(O):
        for t,h in orb:
            for a,(x,y) in C[t].items():
                i=idx[a]; A[i,j]+=h*x; B[i,j]+=h*y
    return A%P,B%P

def rankdet(M):
    H=M.copy()%P
    k=0; det=1
    for j in range(H.shape[1]):
        ix=np.flatnonzero(H[k:,j])
        if not len(ix): continue
        u=k+int(ix[0])
        if u!=k: H[[k,u],j:]=H[[u,k],j:]
        v=int(H[k,j]); det=det*v%P
        ii=np.flatnonzero(H[k+1:,j])+k+1
        if ii.size:
            w=H[ii,j]*pow(v,-1,P)%P
            H[ii,j:]=(H[ii,j:]-w[:,None]*H[k,j:])%P
        k+=1
    return k,det

start=monotonic()
for N in (9,12,15,18):
    dims=rs=pos=0; check=0
    for num,L in enumerate(shapes(N),1):
        S,C=raw(L)
        for sg in (1,-1):
            A,B=block(S,C,sg)
            n=A.shape[1]; r,det=rankdet(A)
            dims+=n; rs+=r
            check=(check*257+det)%P
            if r<n:
                pair=[rankdet(A+q*B)[0] for q in (1,2)]
                pos+=1
                print("survivor N,L,sign,n,R,det,r1,r2:",N,L,sg,n,r,det,*pair,flush=True)
        if N==18 and num%10==0:
            print("progress",N,num,"elapsed",round(monotonic()-start,1),flush=True)
        if monotonic()-start>255:
            print("STOP after",N,num,L,flush=True)
            raise SystemExit
    print("summary N,blocks,columns,sum ranks,survivors,pivot checksum:",N,2*num,dims,rs,pos,check,
          "seconds",round(monotonic()-start,2),flush=True)
```
