```python
from itertools import product
from functools import cache, lru_cache
from collections import defaultdict
from math import comb, gcd
from fractions import Fraction
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
import ctypes as ct
import subprocess
import numpy as np

native = r'''
#include <cstdint>
#include <algorithm>
using u=uint64_t;
using wide=__uint128_t;
static bool lessrat(wide a,wide b,wide c,wide d){
    if(((a|b|c|d)>>64)==0) return a*d<c*b;
    bool reverse=false;
    for(;;){
        wide p=a/b,q=c/d;
        if(p!=q) return reverse?p>q:p<q;
        a%=b;c%=d;
        if(!a || !c) return reverse?(!c && a):(!a && c);
        std::swap(a,b);std::swap(c,d);reverse=!reverse;
    }
}
extern "C" void audit(int n,int m,int t,int p,int q,const u*L,const u*R,
  const u*lm,const u*rm,const u*ln,const u*rn,u*out){
    wide bestn=0,bestd=0;
    for(int i=0;i<n;i++) for(int j=0;j<m;j++){
        u mask=lm[i]&rm[j];
        if(!mask)continue;
        u v[64]={};
        while(mask){
            int k=__builtin_ctzll(mask);
            mask&=mask-1;
            const u*x=L+((size_t)i*t+k)*p;
            const u*y=R+((size_t)j*t+k)*q;
            for(int a=0;a<p;a++) if(x[a])
                for(int b=0;b<q;b++)v[a+b]+=x[a]*y[b];
        }
        int lo=0,hi=p+q-2;
        while(!v[lo])lo++;
        while(!v[hi])hi--;
        u cnt=ln[i]*rn[j];
        out[0]+=cnt;out[1]+=cnt*std::max(0,hi-lo-1);out[2]++;
        for(int k=lo+1;k<hi;k++){
            wide a=(wide)v[k]*v[k],b=(wide)v[k-1]*v[k+1];
            if(!v[k] || a<b){
                out[3]=i;out[4]=j;out[5]=k-lo;out[6]=2;return;
            }
            if(!bestd || lessrat(a,b,bestn,bestd)){
                bestn=a;bestd=b;out[3]=i;out[4]=j;out[5]=k-lo;out[6]=1;
            }
        }
    }
}
'''
tmp = TemporaryDirectory()
so = Path(tmp.name)/"audit.so"
subprocess.run(["g++","-x","c++","-O3","-shared","-fPIC","-o",str(so),"-"],
               input=native,text=True,check=True)
audit=ct.CDLL(str(so)).audit
audit.argtypes=[ct.c_int]*5+[ct.c_void_p]*7
audit.restype=None

W=128; Z=1<<W; MASK=Z-1; U={0:1}
I=(1,3,5); PS=((0,1),(1,0)); QS=((1,2),(2,1))
L0=((0,2),(2,4),(2,7),(4,6),(4,7))
R0=((0,6),(1,6),(2,4),(2,6),(4,6))
BASE=((0,0,1),(1,1,1),(2,2,2))
def dec(k):
    t=[]
    for i in range(5):
        d=(k+64)%128-64;t.append(d);k=(k-d)//128
    assert not k
    return tuple(t)
def low(x):return ((x&-x).bit_length()-1)//W
@lru_cache(maxsize=131072)
def digits(x):
    v=[]
    while x:v.append(x&MASK);x>>=W
    return tuple(v)
def ev(f):return sum(sum(digits(x)) for x in f.values())
def mul(f,g):
    if f is U:return g
    if g is U:return f
    h=defaultdict(int)
    for k,x in f.items():
        for l,y in g.items():h[k+l]+=x*y
    return dict(h)
class Half:
    def __init__(self,T,right):
        D={e:1<<(7*i) for i,e in enumerate(T)}
        @cache
        def arc(i,j):
            if (i,j)==(0,7):return {0:Z}
            if j==i+1:return U
            if (i,j) in D:return {D[i,j]:1}
            c,d=next((c,d) for c,d in T if i<c<j<d or c<i<d<j)
            w,x,y,z=sorted((c,d,i,j)); f=mul(arc(w,x),arc(y,z)).copy()
            for k,v in mul(arc(w,z),arc(x,y)).items():f[k]=f.get(k,0)+v
            return {k-D[c,d]:v for k,v in f.items()}
        A=[arc(0,i) for i in I];B=[arc(i,7) for i in I]
        self.f=B+A if right else A+B
        self.local=mul(arc(3,5),arc(5,7)) if right else U
        self.e=list(map(ev,self.f));self.T=T
        assert 12*max(abs(v) for f in self.f for k in f for v in dec(k))+max(abs(v) for k in self.local for v in dec(k))<64
        @lru_cache(maxsize=160)
        def poly(p):
            if not any(p):return self.local
            i=max((j for j in range(6) if p[j]),key=lambda j:(len(self.f[j]),p[j]))
            t=list(p);t[i]-=1
            return mul(poly(tuple(t)),self.f[i])
        self.poly=poly
    def get(self,d,s):return self.poly(s+tuple(x-y for x,y in zip(d,s)))

@lru_cache(maxsize=65536)
def content(x):return gcd(*digits(x))
def normalized(v):
    h=W*min(low(x) for x in v if x);g=0
    for x in v:
        g=gcd(g,content(x))
        if g==1:break
    return tuple((x>>h)//g for x in v)
def insert(D,k,n,w):
    if k in D:D[k][0]+=n
    else:D[k]=[n,w]
def profiles(HH,d,ss,tr=None):
    out={}
    for H in HH:
        by={}
        for i,s in enumerate(ss):
            for k,x in H.get(d,s).items():by.setdefault(k,[]).append((i,x))
        cls={}
        for k,it in by.items():
            ii,xx=zip(*it)
            insert(cls,(ii,normalized(xx)),1,k)
        for (ii,xx),(n,k) in cls.items():
            if tr is not None:
                dim,adj=tr
                v=[0]*dim
                for i,x in zip(ii,xx):
                    for j,m in adj[i]:v[j]+=m*x
            else:
                v=[0]*len(ss)
                for i,x in zip(ii,xx):v[i]=x
            insert(out,normalized(v),n,(H,k))
    return out
def arrays(cl):
    vec=list(cl)
    n=len(vec); t=len(vec[0]); p=max(x.bit_length() for v in vec for x in v)
    p=(p+W-1)//W
    arr=np.zeros((n,t,p),np.uint64)
    masks=[];nums=[];wits=[];mass=0
    for r,v in enumerate(vec):
        mask=0;z=0
        for j,x in enumerate(v):
            if x:
                mask|=1<<j
                vals=digits(x);z+=sum(vals)
                arr[r,j,:len(vals)]=vals
        masks.append(mask);mass=max(mass,z)
        n,w=cl[v];nums.append(n);wits.append(w)
    return arr,np.array(masks,np.uint64),np.array(nums,np.uint64),wits,mass

def scan(LL,RR,c,deadline):
    ip,iq,a,b=c
    E=BASE+tuple((i,j,w) for (i,j),w in ((PS[ip],a),(QS[iq],b)) if w)
    dl=tuple(sum(w for l,r,w in E if l==i) for i in range(3))
    dr=tuple(sum(w for l,r,w in E if r==i) for i in range(3))
    mass=max(ev(R.local) for R in RR)
    for i,j,w in E:
        mass*=max(L.e[i]*R.e[j]+L.e[i+3]*R.e[j+3] for L in LL for R in RR)**w
    assert mass<Z
    A=defaultdict(list)
    for xs in product(*(range(w+1) for l,r,w in E)):
        s=[0]*3;t=[0]*3;m=1
        for (l,r,w),x in zip(E,xs):s[l]+=x;t[r]+=x;m*=comb(w,x)
        A[sum(s)].append((tuple(s),tuple(t),m))
    def exact(hw,gw):
        H,k=hw;G,l=gw
        x=sum(m*H.get(dl,s).get(k,0)*G.get(dr,t).get(l,0)
              for aa in A.values() for s,t,m in aa)
        h=low(x)
        return H.T,G.T,dec(k),dec(l),h-sum(dl),digits(x>>(W*h))
    rows=triples=pairs=0;best=None
    for S,aa in A.items():
        if monotonic()>deadline:raise TimeoutError((S,rows,triples))
        ss=sorted({s for s,t,m in aa});ts=sorted({t for s,t,m in aa})
        si={s:i for i,s in enumerate(ss)};tj={t:j for j,t in enumerate(ts)}
        adj=[[] for s in ss]
        for s,t,m in aa:adj[si[s]].append((tj[t],m))
        L,lm,ln,lw,lb=arrays(profiles(LL,dl,ss,(len(ts),adj)))
        R,rm,rn,rw,rb=arrays(profiles(RR,dr,ts))
        n,t,p=L.shape;m,_,q=R.shape
        assert p+q-1<=64 and t<=64 and lb*rb<2**64,(lb,rb)
        assert sum(map(int,ln))*sum(map(int,rn))*(p+q)<2**64
        o=np.zeros(7,np.uint64)
        audit(n,m,t,p,q,*(x.ctypes.data for x in (L,R,lm,rm,ln,rn,o)))
        nr,ni,npair,i,j,idx,flag=map(int,o)
        rows+=nr;triples+=ni;pairs+=npair
        if flag:
            w=exact(lw[i],rw[j]);v=w[-1]
            if flag==2:raise ValueError(("full row failure",c,w,idx))
            rat=Fraction(v[idx]**2,v[idx-1]*v[idx+1])
            if best is None or rat<best[0]:best=(rat,*w,idx)
    return rows,triples,pairs,best

LL=[Half(L0,False)];RR=[Half(R0,True)]
start=monotonic(); deadline=start+266
baseline=scan(LL,RR,(0,0,0,0),deadline)
assert baseline[:2]==(43109,1865) and baseline[-1][5:]==(0,(52,12,1),1)
cases=[(i,j,a,b) for a,b in product(range(5),repeat=2)
       for i in range(2 if a else 1) for j in range(2 if b else 1)]
def passed(c):
    i,j,a,b=c
    return a+b<=3 or (i,j)==(0,1) or c in ((0,0,0,4),(0,0,1,3))
todo=sorted((c for c in cases if not passed(c)),key=lambda c:(sum(c[2:]),c))
assert len(todo)==40
rows=triples=done=0;best=None
for c in todo:
    t=monotonic()
    try:n,nt,npair,w=scan(LL,RR,c,deadline)
    except TimeoutError as e:
        print("Incomplete, excluded:",c,e,flush=True);break
    rows+=n;triples+=nt;done+=1
    if best is None or w[0]<best[0]:
        best=(w[0],c,w[3:]);print("New minimum in remaining cases:",best,flush=True)
    print(c,n,nt,npair,w[0],round(monotonic()-t,2),flush=True)
print("Additional complete cases/rows/triples:",done,rows,triples,"minimum:",best,flush=True)
print("Cumulative recorded-seed cases/rows/triples:",41+done,261253314+rows,167114030+triples)
tmp.cleanup()
```
