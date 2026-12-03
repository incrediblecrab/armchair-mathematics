```python
from functools import lru_cache
from itertools import product, combinations
from math import gcd, comb, prod
from time import monotonic

rho = (0, 1, 4, 6, 9)

@lru_cache(None)
def comp(d,n):
    if d < 0: return ()
    if n == 1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(d-i,n-1))

@lru_cache(None)
def upto(d,n):
    return tuple(u for i in range(d+1) for u in comp(i,n))

@lru_cache(None)
def inc(u,j,k):
    return u[:j]+(u[j]+k,)+u[j+1:] if j < len(u) else u

def forbidden(u,b,c):
    return (u[0]==0 and b[0]+c[0]>0) or (u[1]==0 and b[1]+c[1]>1)

@lru_cache(None)
def expand(a):
    return tuple((b,(-1)**sum(b)*prod(comb(i,j) for i,j in zip(a,b)))
                 for b in product(*(range(i+1) for i in a[:4])))

def accum(v,i,x):
    x += v.get(i,0)
    if x: v[i]=x
    else: v.pop(i,None)

def make(t,H,S,sg):
    coords=[(u,b,c) for u,b,c in product(upto(t-1,5),upto(H,4),upto(S,4))
            if forbidden(u,b,c) and (not sg or b<c or (sg==1 and b==c))]
    ix={v:i for i,v in enumerate(coords)}
    n=len(coords)
    def put(v,u,b,c,x,off=0):
        if not x or not forbidden(u,b,c):return
        if sg:
            if b==c and sg<0:return
            if b>c:b,c,x=c,b,x*sg
        accum(v,off+ix[u,b,c],x)
    M=[]
    for a,z in product(comp(H,5),comp(S,5)):
        if sg and a>z:continue
        J=[j for j in range(5) if a[j]+z[j]==0]
        for u0 in upto(t-1-len(J),5):
            v={}
            for mask in range(1<<len(J)):
                u=u0
                for i,j in enumerate(J):
                    if mask&(1<<i):u=inc(u,j,1)
                coeff=(-1)**mask.bit_count()
                for b,x in expand(a):
                    for c,y in expand(z):put(v,u,b,c,coeff*x*y)
            if v:M.append(v)
    K=[]
    for (k,h,s),(l,g,a) in combinations(product(range(1,t),range(H+1),range(S+1)),2):
        if k+l>t or h+g>H or s+a>S:continue
        for u,b,c in product(comp(t-k-l,5),comp(H-h-g,4),comp(S-s-a,4)):
            if not forbidden(u,b,c):continue
            v={}
            for j in range(5):
                if j<4 or g+a==0:
                    x=inc(u,j,l),inc(b,j,g),inc(c,j,a)
                    put(v,*x,1); put(v,*x,rho[j]+11*(u[j]+l),n)
                if j<4 or h+s==0:
                    x=inc(u,j,k),inc(b,j,h),inc(c,j,s)
                    put(v,*x,-1); put(v,*x,-rho[j]-11*(u[j]+k),n)
            put(v,u,b,c,-11*(l-k),n)
            if v:K.append(v)
    return n,M,K

def reduce(v,B,n):
    while v:
        i=min(v)
        if i>=n or i not in B:break
        w=B[i]; a,b=v[i],w[i]; g=gcd(a,b);a//=g;b//=g
        if b!=1:
            for j in v:v[j]*=b
        for j,x in w.items():accum(v,j,-a*x)
        if v:
            g=gcd(*v.values())
            if g>1:
                for j in v:v[j]//=g
    return v

def pencil(n,M,K):
    const={}
    for v in sorted(M,key=len):
        v=reduce(v.copy(),const,n)
        if v:const[min(v)]=v
    K.sort(key=len)
    history=[]
    while True:
        B=const.copy()
        tails=[]
        for v in K:
            v=reduce(v.copy(),B,n)
            if not v:continue
            i=min(v)
            if i<n:B[i]=v
            else:tails.append({j-n:a for j,a in v.items()})
        before=len(const)
        for v in sorted(tails,key=len):
            v=reduce(v,const,n)
            if v:const[min(v)]=v
        history.append((len(B),len(const)-before))
        if before==len(const):return history

expected={
 3:[(0,0),1,(11,9),11,141,(390,377)],
 4:[(0,0),5,(49,39),49,543,(1347,1270)],
 5:[(0,0),17,(147,113),147,1438,(3340,3096)]}
start=monotonic()
for t in (3,4,5):
    totals=[0,0]
    for (H,S),ref in zip(((0,0),(1,0),(1,1),(2,0),(2,1),(2,2)),expected[t]):
        for sg in ((1,-1) if H==S else (0,)):
            n,M,K=make(t,H,S,sg)
            hist=pencil(n,M,K)
            pred=ref if not sg else ref[int(sg<0)]
            assert hist[0][0]==hist[-1][0]==pred,(t,H,S,sg,hist,pred)
            for i in ((int(sg<0),) if sg else (0,1)):totals[i]+=pred
            print(t,H,S,sg,"(pivots,new q-divided constants)",hist,
                  "seconds",round(monotonic()-start,1),flush=True)
    print("full joint projected ranks over Q at zero and Q(q):",t,*totals,flush=True)
```
