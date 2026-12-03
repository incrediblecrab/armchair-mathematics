```python
import ctypes
import math
import os
import shutil
import subprocess
import tempfile
from sympy import isprime

# Measure the proposed adverse effect itself, relative to the amount needed
# for a sign change.  With z_i=1/rho_i in row L^r P, define
# H = [1-(1-z_i)^2/((1-z_-)(1-z_+))]/(1-z_i^2).
# Exactly: rho_(r+1)-1 = (1-H)*(rho_r^2-1).
# Thus H>0 is adverse, H=1 erases curvature, and H>1 gives a negative
# L^(r+2) entry. Compare the same soft-edge band at t=3 and t=4.
src = r"""
#include <stdint.h>
#include <string.h>
#define B 128
#define W 256
#define C 38
#define MAX (B*C)
typedef uint32_t U;
typedef uint64_t V;
static U p,tw[2][W],sh[2][W],iw,ii[MAX+1];
static V mu;
static inline U red(V x){
    V q=(V)(((__uint128_t)x*mu)>>64),y=x-q*p;return y>=p?y-p:y;
}
static inline U add(U x,U y){U z=x+y;return z>=p?z-p:z;}
static inline U sub(U x,U y){return x>=y?x-y:x+(p-y);}
static inline U mul(U x,U y){return red((V)x*y);}
static U pw(U x,U n){U y=1;while(n){if(n&1)y=mul(y,x);x=mul(x,x);n>>=1;}return y;}
static void init(U prime,int N){
    p=prime;mu=UINT64_MAX/p;
    U z=2;while(pw(z,(p-1)/2)==1)++z;
    U root=pw(z,(p-1)/W);
    for(int dir=0;dir<2;dir++){
        for(int h=1;h<W;h*=2){
            U v=1,delta=pw(root,W/(2*h));
            for(int j=0;j<h;j++){tw[dir][h+j]=v;sh[dir][h+j]=((V)v<<32)/p;v=mul(v,delta);}
        }
        root=pw(root,p-2);
    }
    iw=pw(W,p-2);ii[0]=ii[1]=1;
    for(int j=2;j<=N;j++)ii[j]=p-mul(p/j,ii[p%j]);
}
static inline U tmul(U x,U w,U ws){U q=((V)x*ws)>>32,y=x*w-q*p;return y>=p?y-p:y;}
static void fft(U *a){
    for(int h=B;h;h/=2)for(int i=0;i<W;i+=2*h)for(int j=0;j<h;j++){
        U x=a[i+j],y=a[i+h+j];a[i+j]=add(x,y);a[i+h+j]=tmul(sub(x,y),tw[0][h+j],sh[0][h+j]);
    }
}
static void ifft(U *a){
    for(int h=1;h<W;h*=2)for(int i=0;i<W;i+=2*h)for(int j=0;j<h;j++){
        U x=a[i+j],y=tmul(a[i+h+j],tw[1][h+j],sh[1][h+j]);a[i+j]=add(x,y);a[i+h+j]=sub(x,y);
    }
}
static void solve(int N,U *b,U *f,U *y,int integ){
    U bf[C][W],yf[C][W],last[W]={0},tmp[W],rev[B];
    int nb=(N+B)/B,z=1;while(z<B && z<=N && b[z]==0)++z;
    for(int j=0;j<B;j++)rev[B-1-j]=j && j<=N?b[j]:0;
    for(int l=0;l<nb;l++){
        U *v=bf[l];int cnt=N+1-l*B;if(cnt>B)cnt=B;
        memcpy(v,b+l*B,cnt*sizeof(U));memset(v+cnt,0,(W-cnt)*sizeof(U));if(!l)v[0]=0;fft(v);
        V acc[W]={0};
        for(int j=1;j<=l;j++)for(int w=0;w<W;w++)acc[w]+=(V)bf[j][w]*yf[l-j][w];
        for(int w=0;w<W;w++){
            U d=red(acc[w]);tmp[w]=w<B?add(d,last[w]):sub(d,last[w]);last[w]=d;
        }
        if(l)ifft(tmp);
        U *seg=y+l*B;
        for(int i=0;i<cnt;i++){
            int s=l*B+i;V sum=0;
            for(int j=0;j<=i-z;j++)sum+=(V)seg[j]*rev[B-1-i+j];
            U d=sub(f[s],add(red(sum),l?mul(iw,tmp[i]):0));seg[i]=integ?mul(ii[s],d):d;
        }
        if(l+1<nb){
            U *h=yf[l];memcpy(h,seg,B*sizeof(U));memset(h+B,0,B*sizeof(U));fft(h);
            for(int w=0;w<W;w++)last[w]=add(last[w],mul(h[w],bf[0][w]));
        }
    }
}
void cdf(int n,int lo,int K,U prime,U *out){
    int M=n+K-1;init(prime,M);
    U g[3][MAX]={0},b[MAX]={0},f[MAX]={0},y[MAX];
    U *old=g[0],*cur=g[1],*next=g[2];
    old[1]=p-1;U fi=1,fact=1;
    for(int j=0;j<=M;j++){
        if(j){fi=mul(fi,ii[j]);if(j<=n)fact=mul(fact,j);}
        b[j]=mul(fi,fi);f[j]=mul(b[j],j);
    }
    solve(M,b,f,cur,0);cur[1]=sub(cur[1],1);U scale=mul(fact,fact);
    for(int k=1;k<=K;k++,M--){
        if(k>=lo){
            memset(f,0,(n+1)*sizeof(U));f[0]=1;
            for(int j=0;j<=n;j++)b[j]=cur[j]?p-cur[j]:0;
            b[1]=sub(b[1],1);solve(n,b,f,y,1);out[k-lo]=mul(scale,y[n]);
        }
        if(k==K)break;
        for(int j=0;j<M;j++){b[j]=mul(j+1,cur[j+1]);f[j]=mul(j,b[j]);}
        solve(M-1,b,f,y,0);
        for(int j=0;j<M;j++)next[j]=add(sub(add(cur[j],cur[j]),old[j]),y[j]);
        U *v=old;old=cur;cur=next;next=v;
    }
}
"""

def exact_row(cdf,t,lo,K):
    n=t**6
    assert n+K<38*128
    F=math.factorial(n)
    u=[0]*(K-lo+1)
    buf=(ctypes.c_uint32*len(u))()
    p=(1<<28)+1
    prod=1
    while True:
        p-=256
        if not isprime(p):
            continue
        cdf(n,lo,K,p,buf)
        if prod>F:
            assert all(a%p==b for a,b in zip(u,buf))
            break
        inv=pow(prod,-1,p)
        u=[a+prod*(((b-a)*inv)%p) for a,b in zip(u,buf)]
        prod*=p
    assert all(0<a<b<=F for a,b in zip(u,u[1:]))
    return [b-a for a,b in zip(u,u[1:])]

S=1<<448
S2=S*S
scale=10**9
def pack(l,h,e):
    shift=max(0,h.bit_length()-512)
    return l>>shift,((h-1)>>shift)+1,e+shift

def step(a):
    b=[]
    for (ll,hl,el),(l,h,e),(lr,hr,er) in zip(a,a[1:],a[2:]):
        s=max(2*e,el+er)
        low=((l*l)>>(s-2*e))-(((hl*hr-1)>>(s-el-er))+1)
        high=(((h*h-1)>>(s-2*e))+1)-((ll*lr)>>(s-el-er))
        assert low>0
        b.append(pack(low,high,s))
    return b

def floor_dyadic(N,D,e):
    if e>=0:
        return (N<<e)//D
    return (N//D)>>-e

def z_bounds(a):
    ans=[]
    for (ll,hl,el),(l,h,e),(lr,hr,er) in zip(a,a[1:],a[2:]):
        sh=el+er-2*e
        x=floor_dyadic(S*ll*lr,h*h,sh)
        y=floor_dyadic(S*hl*hr,l*l,sh)+1
        assert 0<=x<=y<S
        ans.append((x,y))
    return ans

def h_bounds(zl,zc,zr):
    l,h=zc
    dl=(S-zl[1])*(S-zr[1])
    dh=(S-zl[0])*(S-zr[0])
    nl=dl-(S-l)**2
    nh=dh-(S-h)**2
    bl=dl*(S2-h*h)
    bh=dh*(S2-l*l)
    return ((scale*S2*nl)//(bl if nl<0 else bh),
            (scale*S2*nh)//(bh if nh<0 else bl))

def direct_H(initial,left,k,r):
    a=initial[k-left-r-2:k-left+r+3]
    for _ in range(r):
        a=[y*y-x*z for x,y,z in zip(a,a[1:],a[2:])]
    assert len(a)==5
    x,y,z=[v*v-u*w for u,v,w in zip(a,a[1:],a[2:])]
    A,B=a[2]**2,a[1]*a[3]
    # H=1-(rho_(r+1)-1)/(rho_r^2-1), without any logarithms.
    D=x*z*(A*A-B*B)
    N=D-(y*y-x*z)*B*B
    assert D>0
    return scale*N//D

with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"det.so")
    cc=shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    subprocess.run([cc,"-O3","-march=native","-std=c99","-shared","-fPIC",
                    "-x","c","-","-o",path],input=src,text=True,check=True)
    lib=ctypes.CDLL(path)
    cdf=lib.cdf
    U=ctypes.c_uint32
    cdf.argtypes=[ctypes.c_int]*3+[U,ctypes.POINTER(U)]
    cdf.restype=None
    for t,lo,K in [(3,5,130),(4,56,205)]:
        initial=exact_row(cdf,t,lo,K)
        a=[pack(v,v,0) for v in initial]
        center=2*t**3
        allvals=[]
        r=0
        while len(a)>=5:
            z=z_bounds(a)
            vals=[]
            for j in range(len(z)-2):
                k=lo+1+r+j+2
                if -12*t<=k-center<=16*t:
                    low,high=h_bounds(*z[j:j+3])
                    vals.append((low,high,r,k))
            allvals.extend(vals)
            if vals and r in (0,1,2,3,4,5,6,7,8,16,17,24,40,52,64):
                ml=max(v[0] for v in vals)
                mh=max(v[1] for v in vals)
                poss=[v[3] for v in vals if v[1]>=ml]
                print("t,r,count, certified bounds on floor(1e9*max H),"
                      " possible maximizing k range:",
                      t,r,len(vals),(ml,mh),(min(poss),max(poss)),flush=True)
            a=step(a)
            r+=1
        for label,group in [
            ("all",allvals),("s=0",[v for v in allvals if v[3]==center]),
            ("r>=16",[v for v in allvals if v[2]>=16])]:
            ml=max(v[0] for v in group)
            mh=max(v[1] for v in group)
            pos=[(r,k) for l,h,r,k in group if h>=ml]
            print("SUMMARY",t,label,"tests",len(group),"max floor interval",
                  (ml,mh),"possible maximizers",len(pos),pos[:4],flush=True)
            if len(pos)==1 and pos[0][0]<=8:
                r,k=pos[0]
                v=direct_H(initial,lo+1,k,r)
                assert ml==mh==v
                print("verified exact integer maximizing stencil: (t,q,r,H floor)",
                      (t,k-center,r,v),flush=True)
```
