```python
from functools import cache, lru_cache
from collections import defaultdict
from itertools import product
from math import gcd, comb
from fractions import Fraction
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess, ctypes as ct
import numpy as np

W=128; Z=1<<W; MASK=Z-1; U={0:1}
I=(1,3,5); PS=((0,1),(1,0)); QS=((1,2),(2,1))
BASE=((0,0,1),(1,1,1),(2,2,2))
@cache
def triang(i,j):
    if j<=i+1:return ((),)
    return tuple(tuple(sorted(L+R+(((i,k),) if k>i+1 else ())+(((k,j),) if j>k+1 else ())))
                 for k in range(i+1,j) for L in triang(i,k) for R in triang(k,j))
TT=sorted(triang(0,7))
assert len(TT)==len(set(TT))==132 and all(len(T)==5 for T in TT)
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
        @lru_cache(maxsize=128)
        def poly(p):
            if not any(p):return self.local
            i=max((j for j in range(6) if p[j]),key=lambda j:(len(self.f[j]),p[j]))
            t=list(p);t[i]-=1
            return mul(poly(tuple(t)),self.f[i])
        self.poly=poly
    def get(self,d,s):return self.poly(s+tuple(x-y for x,y in zip(d,s)))
@lru_cache(maxsize=65536)
def content(x):return gcd(*digits(x))
def norm(v):
    h=W*min(low(x) for x in v if x);g=0
    for x in v:
        g=gcd(g,content(x))
        if g==1:break
    return tuple((x>>h)//g for x in v)
def insert(D,k,n,w):
    if k in D:D[k][0]+=n
    else:D[k]=[n,w]
def prep(c):
    ip,iq,a,b=c
    E=BASE+tuple((i,j,w) for (i,j),w in ((PS[ip],a),(QS[iq],b)) if w)
    dl=tuple(sum(w for l,r,w in E if l==i) for i in range(3))
    dr=tuple(sum(w for l,r,w in E if r==i) for i in range(3))
    A=defaultdict(list)
    for xs in product(*(range(w+1) for l,r,w in E)):
        s=[0]*3;t=[0]*3;m=1
        for (l,r,w),x in zip(E,xs):s[l]+=x;t[r]+=x;m*=comb(w,x)
        A[sum(s)].append((tuple(s),tuple(t),m))
    return E,dl,dr,A
def pool(HH,d,states):
    C=[{} for ss in states]
    for H in HH:
        seen=set()
        for S,ss in enumerate(states):
            D={}
            for i,s in enumerate(ss):
                for k,x in H.get(d,s).items():D.setdefault(k,[]).append((i,x))
            assert seen.isdisjoint(D);seen.update(D)
            for k,it in D.items():
                ii,xx=zip(*it)
                insert(C[S],(ii,norm(xx)),1,(H,k))
        H.poly.cache_clear()
    return C
def transport(C,dim,adj):
    out={}
    for (ii,xx),(n,w) in C.items():
        v=[0]*dim
        if adj is None:
            for i,x in zip(ii,xx):v[i]=x
        else:
            for i,x in zip(ii,xx):
                for j,m in adj[i]:v[j]+=m*x
        insert(out,norm(v),n,w)
    return out
def arrays(cl):
    vec=list(cl);n=len(vec);t=len(vec[0])
    p=(max(x.bit_length() for v in vec for x in v)+W-1)//W
    arr=np.zeros((n,t,p),np.uint64);masks=[];nums=[];wits=[];mass=0
    for r,v in enumerate(vec):
        mask=0;z=0
        for j,x in enumerate(v):
            if x:
                mask|=1<<j;ds=digits(x);z+=sum(ds);arr[r,j,:len(ds)]=ds
        masks.append(mask);mass=max(mass,z)
        n,w=cl[v];nums.append(n);wits.append(w)
    return arr,np.array(masks,np.uint64),np.array(nums,np.uint64),wits,mass

native=r'''
#include <cstdint>
#include <vector>
#include <algorithm>
using u=uint64_t;
using wide=__uint128_t;
static bool lessrat(wide a,wide b,wide c,wide d){
    if(((a|b|c|d)>>64)==0)return a*d<c*b;
    bool rev=false;
    for(;;){
        wide p=a/b,q=c/d;
        if(p!=q)return rev?p>q:p<q;
        a%=b;c%=d;
        if(!a||!c)return rev?(!c&&a):(!a&&c);
        std::swap(a,b);std::swap(c,d);rev=!rev;
    }
}
extern "C" void audit(int n,int m,int t,int p,int q,int bits,const u*L,const u*R,
const u*lm,const u*rm,const u*ln,const u*rn,u*out){
    bool packed=bits*(p+q-1)<=128;
    std::vector<wide>X,Y;
    if(packed){
        auto fill=[&](std::vector<wide>&V,const u*in,int size,int deg){
            V.resize((size_t)size*t);
            for(size_t h=0;h<V.size();h++)
                for(int j=deg-1;j>=0;j--)V[h]=(V[h]<<bits)+in[h*deg+j];
        };
        fill(X,L,n,p);fill(Y,R,m,q);
    }
    wide bestn=0,bestd=0;
    for(int i=0;i<n;i++)for(int j=0;j<m;j++){
        u mask=lm[i]&rm[j];if(!mask)continue;
        u v[64]={};int len=p+q-1;
        if(packed){
            wide x=0;
            while(mask){
                int k=__builtin_ctzll(mask);mask&=mask-1;
                x+=X[(size_t)i*t+k]*Y[(size_t)j*t+k];
            }
            len=0;const wide digit=((wide)1<<bits)-1;
            while(x){v[len++]=(u)(x&digit);x>>=bits;}
        }else{
            while(mask){
                int k=__builtin_ctzll(mask);mask&=mask-1;
                const u*x=L+((size_t)i*t+k)*p,*y=R+((size_t)j*t+k)*q;
                for(int a=0;a<p;a++)if(x[a])for(int b=0;b<q;b++)v[a+b]+=x[a]*y[b];
            }
        }
        int lo=0,hi=len-1;
        while(!v[lo])lo++;while(!v[hi])hi--;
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
tmp=TemporaryDirectory();so=Path(tmp.name)/"audit.so"
subprocess.run(["g++","-x","c++","-O3","-shared","-fPIC","-o",str(so),"-"],input=native,text=True,check=True)
audit=ct.CDLL(str(so)).audit;audit.argtypes=[ct.c_int]*6+[ct.c_void_p]*7;audit.restype=None

def scan(LL,RR,c,deadline):
    E,dl,dr,A=prep(c)
    mass=max(ev(R.local) for R in RR)
    for i,j,w in E:
        mass*=max(H.e[i] for H in LL)**0 * (max(H.e[i] for H in LL)*max(H.e[j] for H in RR)+max(H.e[i+3] for H in LL)*max(H.e[j+3] for H in RR))**w
    assert mass<Z
    ns=sum(dl)+1
    ss=[sorted({s for s,t,m in A[S]}) for S in range(ns)]
    ts=[sorted({t for s,t,m in A[S]}) for S in range(ns)]
    FL=pool(LL,dl,ss);GR=pool(RR,dr,ts)
    def exact(hw,gw):
        H,k=hw;G,l=gw
        x=sum(m*H.get(dl,s).get(k,0)*G.get(dr,t).get(l,0) for aa in A.values() for s,t,m in aa)
        h=low(x)
        return H.T,G.T,dec(k),dec(l),h-sum(dl),digits(x>>(W*h))
    rows=triples=pairs=0;best=None
    for S in range(ns):
        si={s:i for i,s in enumerate(ss[S])};tj={t:j for j,t in enumerate(ts[S])}
        adj=[[] for s in ss[S]]
        for s,t,m in A[S]:adj[si[s]].append((tj[t],m))
        L,lm,ln,lw,lb=arrays(transport(FL[S],len(tj),adj))
        R,rm,rn,rw,rb=arrays(transport(GR[S],len(tj),None))
        n,t,p=L.shape;m,_,q=R.shape;bits=(lb*rb).bit_length()
        assert p+q-1<=64 and t<=64 and bits<=64
        assert sum(map(int,ln))*sum(map(int,rn))*(p+q)<2**64
        batch=max(1,1_000_000//m)
        for st in range(0,n,batch):
            if monotonic()>deadline:raise TimeoutError((S,st,n,m,rows,triples))
            o=np.zeros(7,np.uint64)
            audit(min(batch,n-st),m,t,p,q,bits,*(x.ctypes.data for x in (L[st:],R,lm[st:],rm,ln[st:],rn,o)))
            nr,ni,npair,i,j,idx,flag=map(int,o)
            rows+=nr;triples+=ni;pairs+=npair
            if flag:
                w=exact(lw[st+i],rw[j]);v=w[-1]
                if flag==2:raise ArithmeticError(("full row failure",c,w,idx))
                rat=Fraction(v[idx]**2,v[idx-1]*v[idx+1])
                if best is None or rat<best[0]:best=(rat,*w,idx)
    return rows,triples,pairs,best

LL=[Half(T,False) for T in TT];RR=[Half(T,True) for T in TT]
start=monotonic();deadline=start+262
cs=[(0,0,0,0),(0,0,1,1),(0,1,1,1),(1,0,1,1),(1,1,1,1)]
cs+=sorted({(i,j,a,b) for a,b in product(range(5),repeat=2) for i in range(2 if a else 1) for j in range(2 if b else 1)}-set(cs),key=lambda c:(sum(c[2:]),c))
total=nt=done=0;best=None
for c in cs:
    t=monotonic()
    try:n,k,p,w=scan(LL,RR,c,deadline)
    except TimeoutError as e:
        print("Incomplete, excluded:",c,e,flush=True);break
    done+=1;total+=n;nt+=k
    if w and (best is None or w[0]<best[0]):best=(w[0],c,w[1:])
    print("ALL 132^2:",c,"rows/triples/signature pairs:",n,k,p,"min and witness:",w,"seconds",round(monotonic()-t,2),flush=True)
print("COMPLETE ALL-SEED TOTALS:",done,total,nt,best,flush=True)
tmp.cleanup()
```
