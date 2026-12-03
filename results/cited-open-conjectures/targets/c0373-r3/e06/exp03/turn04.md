```python
import ctypes
import math
import os
import shutil
import subprocess
import tempfile
import time
from sympy import isprime

# Advance to t=4.  Use g_k=x(log(exp(-x)D_k))' to reduce each
# Toda step to one triangular series division:
# b=1+g_k',  g_(k+1)=2g_k-g_(k-1)+x*b'/b.
# Recover the determinant itself from x D_k'=(x+g_k)D_k.
src = r"""
#include <stdint.h>
#include <string.h>
#define B 128
#define W (2*B)
#define C 38
#define MAX (B*C)
typedef uint32_t U;
typedef uint64_t V;
static U p, tw[2][W], sh[2][W],iw,ii[MAX+1];
static V mu;
static inline U reduce(V x) {
    V q=(V)(((__uint128_t)x*mu)>>64), y=x-q*p;
    return y>=p ? y-p:y;
}
static inline U add(U x,U y){U z=x+y;return z>=p?z-p:z;}
static inline U sub(U x,U y){return x>=y?x-y:x+(p-y);}
static inline U mul(U x,U y){return reduce((V)x*y);}
static U pw(U x,U n){U y=1;while(n){if(n&1)y=mul(y,x);x=mul(x,x);n>>=1;}return y;}
static void init(U prime,int N){
    p=prime;mu=UINT64_MAX/p;
    U z=2;
    while(pw(z,(p-1)/2)==1)++z;
    U root=pw(z,(p-1)/W);
    for(int dir=0;dir<2;++dir){
        for(int h=1;h<W;h*=2){
            U v=1,delta=pw(root,W/(2*h));
            for(int j=0;j<h;++j){
                tw[dir][h+j]=v;sh[dir][h+j]=((V)v<<32)/p;
                v=mul(v,delta);
            }
        }
        root=pw(root,p-2);
    }
    iw=pw(W,p-2);ii[0]=ii[1]=1;
    for(int j=2;j<=N;++j)ii[j]=p-mul(p/j,ii[p%j]);
}
static inline U tmul(U x,U w,U ws){
    U q=((V)x*ws)>>32, y=x*w-q*p;return y>=p?y-p:y;
}
static void fft(U *a){
    for(int h=B;h;h/=2) for(int i=0;i<W;i+=2*h) for(int j=0;j<h;j++){
        U x=a[i+j],y=a[i+h+j];a[i+j]=add(x,y);
        a[i+h+j]=tmul(sub(x,y),tw[0][h+j],sh[0][h+j]);
    }
}
static void ifft(U *a){
    for(int h=1;h<W;h*=2) for(int i=0;i<W;i+=2*h) for(int j=0;j<h;j++){
        U x=a[i+j],y=tmul(a[i+h+j],tw[1][h+j],sh[1][h+j]);
        a[i+j]=add(x,y);a[i+h+j]=sub(x,y);
    }
}
/* Solve a_s*y_s=f_s-sum_{j>=1} b_j*y_{s-j}. a_s=1, or s for s>0.
   The current block's strictly triangular part is handled in time order.
   Previous block products use exact length-256 transforms modulo p. */
static void solve(int N,U *b,U *f,U *y,int integ){
    U bf[C][W],yf[C][W],last[W]={0},tmp[W],rev[B];
    int nb=(N+B)/B, z=1;
    while(z<B && z<=N && b[z]==0)++z;
    for(int j=0;j<B;++j)rev[B-1-j]= j && j<=N ? b[j]:0;
    for(int l=0;l<nb;l++){
        U *v=bf[l];int cnt=N+1-l*B;if(cnt>B)cnt=B;
        memcpy(v,b+l*B,cnt*sizeof(U));memset(v+cnt,0,(W-cnt)*sizeof(U));
        if(!l)v[0]=0;
        fft(v);
        V acc[W]={0};
        for(int j=1;j<=l;++j) for(int w=0;w<W;++w)
            acc[w]+=(V)bf[j][w]*yf[l-j][w];
        for(int w=0;w<W;w++){
            U d=reduce(acc[w]);tmp[w]=(w<B)?add(d,last[w]):sub(d,last[w]);
            last[w]=d;
        }
        if(l)ifft(tmp);
        U *seg=y+l*B;
        for(int i=0;i<cnt;i++){
            int s=l*B+i; V sum=0;
            /* p<2^28, so even B unshortened products fit in uint64. */
            for(int j=0;j<=i-z;j++)sum+=(V)seg[j]*rev[B-1-i+j];
            U d=sub(f[s],add(reduce(sum),l?mul(iw,tmp[i]):0));
            seg[i]=integ?mul(ii[s],d):d;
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
    old[1]=p-1;
    U fi=1,fact=1;
    for(int j=0;j<=M;j++){
        if(j){fi=mul(fi,ii[j]);if(j<=n)fact=mul(fact,j);}
        b[j]=mul(fi,fi);f[j]=mul(b[j],j);
    }
    solve(M,b,f,cur,0);cur[1]=sub(cur[1],1);
    U scale=mul(fact,fact);
    for(int k=1;k<=K;k++,M--){
        if(k>=lo){
            memset(f,0,(n+1)*sizeof(U));f[0]=1;
            for(int j=0;j<=n;j++)b[j]=cur[j]?p-cur[j]:0;
            b[1]=sub(b[1],1);
            solve(n,b,f,y,1);out[k-lo]=mul(scale,y[n]);
        }
        if(k==K)break;
        for(int j=0;j<M;j++){
            b[j]=mul(j+1,cur[j+1]);f[j]=mul(j,b[j]);
        }
        solve(M-1,b,f,y,0);
        for(int j=0;j<M;j++)next[j]=add(sub(add(cur[j],cur[j]),old[j]),y[j]);
        U *v=old;old=cur;cur=next;next=v;
    }
}
"""
t, n, ctr = 4, 4096, 128
F = math.factorial(n)
lo, K = 56, 205
assert n+K < 38*128
now = time.monotonic
with tempfile.TemporaryDirectory() as td:
    path = os.path.join(td,"series.so")
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    subprocess.run([cc,"-O3","-march=native","-std=c99","-shared","-fPIC",
                    "-x","c","-","-o",path], input=src, text=True, check=True)
    lib=ctypes.CDLL(path)
    cdf=lib.cdf
    U=ctypes.c_uint32
    cdf.argtypes=[ctypes.c_int]*3+[U,ctypes.POINTER(U)]
    cdf.restype=None
    def primes():
        p=(1<<28)-255
        while True:
            if isprime(p):
                yield p
            p-=256
    ps=primes()
    p=next(ps)
    test=(U*8)()
    cdf(8,1,8,p,test)
    assert [b-a for a,b in zip([0]+list(test),test)]==[
        1,1429,14337,17557,6105,841,49,1]
    test=(U*280)()
    cdf(280,1,280,p,test)
    assert test[0]==1 and test[1]==math.comb(560,280)//281%p
    assert test[-1]==math.factorial(280)%p
    assert (test[-1]-test[-2])%p==1 and (test[-2]-test[-3])%p==279**2
    buf=(U*(K-lo+1))()
    start=now()
    cdf(n,lo,K,p,buf)
    elapsed=now()-start
    print("seconds per modulus at t=4, k=56..205:",round(elapsed,4),
          "factorial bits",F.bit_length(),flush=True)
    # Choose the widest exact calculation feasible in this run. If a
    # narrower band is needed, retain the outside-mesh left soft edge.
    needed=(F.bit_length()+26)//27
    if elapsed*needed>230:
        maxcost=max(6,int((K+(K-lo+1))*225/(elapsed*needed)))
        K=min(205,max(3,(maxcost+12)//2))
        lo=max(1,K-23) if K<84 else max(50,2*K-maxcost)
        if lo>K: lo=K-2
        buf=(U*(K-lo+1))()
        tic=now()
        cdf(n,lo,K,p,buf)
        elapsed=now()-tic
        if elapsed*needed>255:
            K=max(3,int(K*225/(elapsed*needed)))
            lo=max(1,K-10)
            buf=(U*(K-lo+1))()
            cdf(n,lo,K,p,buf)
    print("reconstructing exact CDFs from k",lo,"through",K,flush=True)
    count=1; prod=p; u=list(buf)
    while prod<=F:
        p=next(ps);cdf(n,lo,K,p,buf)
        inv=pow(prod,-1,p)
        u=[a+prod*(((b-a)*inv)%p) for a,b in zip(u,buf)]
        prod*=p;count+=1
        if count%512==0:
            print("CRT progress",count,"elapsed",round(now()-start,1),flush=True)
    p=next(ps);cdf(n,lo,K,p,buf)
    assert all(a%p==b for a,b in zip(u,buf))
assert all(0<a<b<=F for a,b in zip(u,u[1:]))
a=[b-a for a,b in zip(u,u[1:])]
left=lo+1
print("exact P: k range",left,K,"CRT count/bits",count,prod.bit_length(),flush=True)

def pack(l,h,e):
    s=max(0,h.bit_length()-512)
    return l>>s,((h-1)>>s)+1,e+s

initial=a
a=[pack(v,v,0) for v in a]
def key(N,D,shift):
    d=N.bit_length()-D.bit_length()
    if d>=0:d-=N<(D<<d)
    else:d-=(N<<-d)<D
    H=((10**9*N)//(D<<d) if d>=0 else ((10**9*N)<<-d)//D)
    return d+shift,H
checked=0
for r in range((K-lo-1)//2+1):
    if r:checked+=len(a)
    if len(a)>=3 and r in (0,1,3,5,7,9,16,17,24,32,40,48,64):
        pairs=[]
        for i in range(1,len(a)-1):
            l,h,e=a[i];l0,h0,e0=a[i-1];l2,h2,e2=a[i+1]
            pairs.append((key(l*l,h0*h2,2*e-e0-e2),
                          key(h*h,l0*l2,2*e-e0-e2),left+i))
        hi,i=min((v,i) for _,v,i in pairs)
        assert all(w>hi if j!=i else w==hi for w,v,j in pairs)
        print("r, k range for rho, minimizing k, floor(log2 rho), mantissa(1e9):",
              r,(left+1,left+len(a)-2),i,*hi,flush=True)
    if len(a)<3: break
    out=[]
    for j in range(1,len(a)-1):
        l,h,e=a[j];ll,hl,el=a[j-1];lr,hr,er=a[j+1]
        s=max(2*e,el+er)
        low=((l*l)>>(s-2*e))-(((hl*hr-1)>>(s-el-er))+1)
        high=(((h*h-1)>>(s-2*e))+1)-((ll*lr)>>(s-el-er))
        if low<=0:
            i=left+j
            w=initial[i-(r+1)-(lo+1):i+(r+1)-(lo+1)+1]
            for _ in range(r+1): w=[b*b-a*c for a,b,c in zip(w,w[1:],w[2:])]
            assert len(w)==1
            if w[0]<0:
                print("COUNTEREXAMPLE t,q,j,entry (hex):",t,i-ctr,r,hex(w[0]))
                raise SystemExit
            assert w[0]>0
            low,high,s=w[0],w[0],0
        out.append(pack(low,high,s))
    a=out;left+=1
print("strictly positive stencil entries at t=4:",checked,flush=True)
```
