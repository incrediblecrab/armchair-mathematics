```python
from math import comb, gcd, lcm, prod, log2
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from ctypes import CDLL, POINTER, c_uint64, c_uint32, c_int, c_size_t
from time import monotonic
import numpy as np

# The native join returns every matching (old state, left mask, right mask).
# A 64-bit hash collision only adds work; Python checks lattice membership exactly.
native = r'''
#include <cstdint>
#include <vector>
#include <algorithm>
using U=uint64_t;
struct K { U v[4]{}; };
static inline U hash(const K& k,int d) {
    U x=0;
    for(int i=0;i<d;i++) x=x*0x9e3779b97f4a7c15ULL+k.v[i];
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
static K add(K x,const U* y,const U* m,int d){
    for(int i=0;i<d;i++){x.v[i]+=y[i];if(x.v[i]>=m[i])x.v[i]-=m[i];}
    return x;
}
extern "C" size_t join(int d,const U* m,const U* col,int nl,int nr,
                        const U* old,size_t f,U* out,size_t cap){
    const unsigned R=1u<<nr,L=1u<<nl;
    unsigned buckets=2*R;
    std::vector<int> head(buckets,-1),chain(R);
    std::vector<U> keys(R);
    std::vector<K> left(L);
    for(unsigned i=1;i<L;i++)left[i]=add(left[i&(i-1)],col+4*__builtin_ctz(i),m,d);
    K s{};
    for(unsigned t=0;t<R;t++){
        unsigned g=t^(t>>1);
        if(t){
            unsigned b=__builtin_ctz(t);
            const U* y=col+4*(nl+b);
            for(int j=0;j<d;j++){
                U e=(g&(1u<<b))?(y[j]?m[j]-y[j]:0):y[j];
                s.v[j]+=e;if(s.v[j]>=m[j])s.v[j]-=m[j];
            }
        }
        U h=hash(s,d);unsigned slot=h&(buckets-1);
        keys[g]=h;chain[g]=head[slot];head[slot]=g;
    }
    size_t cnt=0;
    for(size_t i=0;i<f;i++)for(unsigned l=0;l<L;l++){
        U h=hash(add(left[l],old+4*i,m,d),d);
        for(int r=head[h&(buckets-1)];r>=0;r=chain[r])if(keys[r]==h){
            if(cnt==cap)return cap+1;
            out[2*cnt]=i;out[2*cnt+1]=(U(r)<<nl)|l;cnt++;
        }
    }
    return cnt;
}
'''
def reducev(x,H,start=0):
    for i in range(start,len(H)):
        q=x[i]//H[i][i]
        if q: x=tuple(a-q*b for a,b in zip(x,H[i]))
    return x

def insert(H,x):
    B=list(H); change=False
    for i,h in enumerate(B):
        d=h[i]; q,r=divmod(x[i],d)
        if q: x=tuple(a-q*b for a,b in zip(x,h))
        if r:
            g=gcd(d,r); a=d//g; b=r//g
            v=pow(b,-1,a) if a>1 else 0
            u=(g-v*r)//d
            B[i]=reducev(tuple(u*p+v*q for p,q in zip(h,x)),B,i+1)
            x=reducev(tuple(a*q-b*p for p,q in zip(h,x)),B,i+1)
            change=True
    if any(x):
        assert len(B)<4 and x[len(B)]
        B.append(x if x[len(B)]>0 else tuple(-p for p in x))
        change=True
    if change:
        for i in reversed(range(len(B)-1)): B[i]=reducev(B[i],B,i+1)
        return tuple(B)
    return H

def forms(H,K,n):
    out=[]
    for j in range(4):
        c=[Fraction(0)]*4
        for i in reversed(range(j+1)):
            c[i]=(int(i==j)-sum(K[i][h]*c[h] for h in range(i+1,j+1)))/K[i][i]
        den=lcm(*(x.denominator for x in c))
        u=tuple(int(x*den) for x in c)
        g=gcd(den,*(sum(a*b for a,b in zip(u,h)) for h in H))
        m=den//g
        if m>=2**60:
            mm=1
            for p in range(2,n+5):
                while m%p==0 and mm*p<2**60:
                    mm*=p;m//=p
            m=mm
        if m>1: out.append((u,g,m))
    return out

Z=(0,0,0,0)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def moments(n,h):
    return tuple(sum((-1)**k*comb(n,k)*(2*k-n)**j for k in range(n+1) if h>>k&1)
                 for j in range(4))

class Limit(Exception): pass
def scan(n,planted=False):
    depth=n//2+1; H=[()]*(depth+1); det=[0]*(depth+1)
    w=1; V=[]
    for k in range(n+1):
        V.append((w,w*k,w*k*k,w*k**3));w=-w*(n-k)//(k+1)
    for a in reversed(range(depth)):
        b=insert(H[a+1],V[a])
        if n-a!=a: b=insert(b,V[n-a])
        H[a]=b
        if len(b)==4:det[a]=prod(x[i] for i,x in enumerate(b))
    shift=n+3*n.bit_length()+4; half=1<<(shift-1); field=half*2-1
    P=[sum(p<<(j*shift) for j,p in enumerate(v)) for v in V]
    def unpack(x):
        out=[]
        for _ in range(4):
            p=((x+half)&field)-half
            out.append(p);x=(x-p)>>shift
        assert x==0
        return out
    target=sum(1<<k for k in range(1,n+1) if (k*k+3*k+7)%13<5) if planted else 0
    front=[(-sum(P[k] for k in range(1,n+1) if target>>k&1),0)]
    a=0;peak=1;joins=0
    while a<depth:
        if monotonic()>deadline: raise Limit((n,a,len(front),"time"))
        # Look past 16 layers when a longer block reaches a much stronger lattice.
        if n+1-2*a<=20: choices=[depth]
        else:
            opts=[]
            for t in range(a+1,min(depth-1,a+22)+1):
                if not det[t]: break
                gain=log2(det[t]//det[a]);bits=2*(t-a)-(a==0)
                if gain>0:
                    opts.append((gain-bits,t))
                    if gain>=bits+3:break
            if opts: choices=[t for _,t in sorted(opts,reverse=True)]
            else: choices=[min(a+8,depth)]
        for t in choices:
            final=t==depth
            ids=([k for k in range(a,n-a+1) if k] if final else
                 [k for k in range(a,t) if k]+list(range(n-t+1,n-a+1)))
            nr=min(22,len(ids),(len(ids)+(len(front)-1).bit_length()+1)//2)
            nl=len(ids)-nr
            if nl>22 or len(front)*(1<<nl)>210_000_000: continue
            if final:
                mods=[(1<<61)-1]; cv=[(P[k]%mods[0],) for k in ids]
                ov=[(b%mods[0],) for b,h in front]
            else:
                F=forms(H[a],H[t],n);mods=[m for u,g,m in F]
                def encode(x):return tuple((dot(x,u)//g)%m for u,g,m in F)
                cv=[encode(V[k]) for k in ids]
                ov=[encode(unpack(b)) if b else (0,)*len(F) for b,h in front]
            d=len(mods)
            def array(rows):
                x=np.zeros((len(rows),4),dtype=np.uint64)
                if d:x[:,:d]=rows
                return x
            md=np.asarray(mods+[1]*(4-d),dtype=np.uint64)
            cc=array(cv);oo=array(ov)
            rows=join(d,ptr(md),ptr(cc),nl,nr,ptr(oo),len(front),ptr(buf),len(buf))
            if rows>len(buf): continue
            chunks=[]
            for i in range(0,len(ids),8):
                sub=[(0,0)]
                for k in ids[i:i+8]:sub += [(b+P[k],h|(1<<k)) for b,h in sub]
                chunks.append(sub)
            nextfront=[]
            for idx,pat in buf[:rows].tolist():
                b,h=front[idx]
                for sub in chunks:
                    p,m=sub[pat&255];b+=p;h|=m;pat>>=8
                if final:
                    if b:continue
                    if h and (not planted or h==target):return h,peak,joins+1
                elif b and any(reducev(unpack(b),H[t])):continue
                nextfront.append((b,h))
            assert nextfront
            front=nextfront;peak=max(peak,len(front));joins+=1;a=t
            break
        else: raise Limit((n,a,len(front),"no affordable join",choices[:5]))
    return 0,peak,joins

with TemporaryDirectory() as td:
    src=Path(td)/"join.cc";so=Path(td)/"join.so"
    src.write_text(native)
    run(["g++","-std=c++17","-O3","-shared","-fPIC",str(src),"-o",str(so)],check=True)
    lib=CDLL(str(so));join=lib.join
    P64=POINTER(c_uint64);ptr=lambda a:a.ctypes.data_as(P64)
    join.restype=c_size_t
    join.argtypes=[c_int,P64,P64,c_int,c_int,P64,c_size_t,P64,c_size_t]
    buf=np.zeros((240000,2),dtype=np.uint64)
    deadline=monotonic()+243
    for n in (15,52,215):
        assert scan(n,True)[0]
    peak=(0,0);joins=0;last=789
    try:
        for n in range(790,1801):
            h,p,s=scan(n);last=n;peak=max(peak,(p,n));joins+=s
            if h:
                M=moments(n,h);assert M==Z and not h&1
                print("HIT",n,[k for k in range(n+1) if h>>k&1],M,flush=True)
                break
            if n==790 or n%20==0 or p>=80000:
                print("Complete",n,"peak",peak,"joins since 789",joins,flush=True)
    except Limit as e:
        print("Incomplete:",e,flush=True)
    print("Last complete",last,"peak",peak,"joins",joins,flush=True)
```
