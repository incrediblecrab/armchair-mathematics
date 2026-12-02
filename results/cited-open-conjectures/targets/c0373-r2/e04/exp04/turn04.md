```python
from collections import defaultdict
from math import factorial, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time

start = time.monotonic()

def add(a,b,sgn=1):
    c=a.copy()
    for ij,v in b.items():
        c[ij]=c.get(ij,0)+sgn*v
        if not c[ij]: del c[ij]
    return c

def mul(a,b):
    c=defaultdict(int)
    for (d,j),u in a.items():
        for (e,i),v in b.items(): c[d+e,j+i]+=u*v
    return {ij:v for ij,v in c.items() if v}

def det(M):
    dp={0:{(0,0):1}}
    for row in M:
        nd={}
        for mask,p in dp.items():
            for j,a in enumerate(row):
                if mask>>j&1: continue
                m=mask|(1<<j)
                nd[m]=add(nd.get(m,{}),mul(p,a),(-1)**((mask>>(j+1)).bit_count()))
        dp=nd
    return dp[(1<<len(M))-1]

def operator(k):
    I=[{(0,0):1},{(0,1):1}]
    for j in range(1,k-1):
        I.append(add(I[-2],{(d+1,i):-j*v for (d,i),v in I[-1].items()}))
    l=k//2
    A=[[add(I[abs(i-j)],I[k-1-i-j],-1) for j in range(l)] for i in range(l)]
    S=[[add(I[abs(i-j)],I[k-1-i-j]) for j in range(l)] for i in range(l)]
    if k%2:
        for i in range(l): S[i].append(I[l-i])
        S.append([add(I[l-j],I[l-j]) for j in range(l)]+[I[0]])
    p=mul(det(A),det(S))
    assert all((d-j)%2==0 for d,j in p)
    return "".join(f"{(d-j)//2} {(d+j)//2} {j} {v}\n" for (d,j),v in p.items())

src=r'''
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <algorithm>
using namespace std;
using Z=mpz_class;
struct Term{int s,b,j;Z v;};
int main(int argc,char**argv){
 int k=stoi(argv[1]),n=stoi(argv[2]),prec=stoi(argv[3]);
 int S=0,T=0,lo=0;vector<Term> p;Term e;
 while(cin>>e.s>>e.b>>e.j>>e.v){p.push_back(e);S=max(S,e.s);lo=min(lo,e.s);T=max(T,e.b);}
 if(p.empty()||n+lo<0)return 1;
 vector<Z> wa(S-lo+1),wb(T+1),a(k+1),b(k+1);
 wa.back()=1;wb.back()=1;
 for(int i=S;i>lo;i--)wa[i-1-lo]=wa[i-lo]*(n+i);
 for(int i=T;i>0;i--)wb[i-1]=wb[i]*(n+i);
 for(auto &x:p)x.v*=wa[x.s-lo]*wb[x.b];
 a[0]=1;for(int j=1;j<=k;j++)a[j]=a[j-1]*j;b=a;
 int E=0,base=-1;Z L=0,H=0;
 for(int t=0;t<=n+S;t++){
   if(t){
     a[0]=k*a[1];if(prec)b[0]=k*b[1];
     for(int j=1;j<k;j++){
       unsigned long w=(unsigned long)t*(k-j);
       auto z=a[j].get_mpz_t();
       mpz_mul_ui(z,a[j+1].get_mpz_t(),w);
       if(prec)mpz_fdiv_q_ui(z,z,t+j);else mpz_divexact_ui(z,z,t+j);
       mpz_addmul_ui(z,a[j-1].get_mpz_t(),j);
       if(prec){
         auto y=b[j].get_mpz_t();
         mpz_mul_ui(y,b[j+1].get_mpz_t(),w);mpz_cdiv_q_ui(y,y,t+j);
         mpz_addmul_ui(y,b[j-1].get_mpz_t(),j);
       }
     }
     a[k]=k*a[k-1];if(prec)b[k]=k*b[k-1];
     if(prec && t%8==0){
       int shift=(int)mpz_sizeinbase(a[0].get_mpz_t(),2)-prec;
       if(shift>0){for(int j=0;j<=k;j++){
         a[j]>>=shift;
         mpz_cdiv_q_2exp(b[j].get_mpz_t(),b[j].get_mpz_t(),shift);
       }E+=shift;}
     }
   }
   if(t<n+lo)continue;
   if(base<0)base=E;
   for(auto &x:p)if(t==n+x.s){
     Z w=x.v<<(E-base);
     if(!prec)mpz_addmul(L.get_mpz_t(),w.get_mpz_t(),a[x.j].get_mpz_t());
     else{
       mpz_addmul(L.get_mpz_t(),w.get_mpz_t(),(w>=0?a:b)[x.j].get_mpz_t());
       mpz_addmul(H.get_mpz_t(),w.get_mpz_t(),(w>=0?b:a)[x.j].get_mpz_t());
     }
   }
 }
 Z den=wa[-lo]*wb[0];
 if(!prec){
   if(!mpz_divisible_p(L.get_mpz_t(),den.get_mpz_t()))return 2;
   mpz_divexact(L.get_mpz_t(),L.get_mpz_t(),den.get_mpz_t());H=L;
 }else{
   mpz_fdiv_q(L.get_mpz_t(),L.get_mpz_t(),den.get_mpz_t());
   mpz_cdiv_q(H.get_mpz_t(),H.get_mpz_t(),den.get_mpz_t());
 }
 if(L<=0||H<L)return 3;
 int shift=max(0,(int)mpz_sizeinbase(L.get_mpz_t(),2)-192);
 L>>=shift;mpz_cdiv_q_2exp(H.get_mpz_t(),H.get_mpz_t(),shift);
 cout<<base+shift<<" "<<L<<" "<<H<<endl;
}
'''

def parts(n,cap):
    if not n: yield ()
    for i in range(1,min(cap,n)+1):
        for t in parts(n-i,i): yield (i,)+t

def compare(U):
    lo,hi=zip(*U)
    lows=[a-b for a,b in zip(lo[1:],hi)]
    highs=[a-b for a,b in zip(hi[1:],lo)]
    assert min(lows)>0
    xl,yl=lows[0]*lows[2],highs[1]**2
    xh,yh=highs[0]*highs[2],lows[1]**2
    e=yl.bit_length()-xl.bit_length()
    if xl<<e < yl: e+=1
    fl=((10**18*xl)<<e)//yl
    fh=((10**18*xh)<<e)//yh
    assert fl==fh and 8*xh<3*yh
    print("q14: e, exact floor(10^18 * 2^e * q), certified 8ac<3b²:",
          e,fl,True,flush=True)

with TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"counts")
    subprocess.run(["g++","-x","c++","-","-O3","-std=c++17","-o",exe,"-lgmpxx","-lgmp"],
                   input=src,text=True,check=True)
    ops={k:operator(k) for k in range(12,16)}
    def run(k,n,prec,timeout=60):
        p=subprocess.run([exe,str(k),str(n),str(prec)],input=ops[k],text=True,
                         capture_output=True,check=True,timeout=timeout)
        e,l,h=map(int,p.stdout.split())
        return (l<<e,h<<e),(e,l,h)
    ref=[0]*19
    for lam in parts(18,18):
        hooks=prod(x-j+sum(y>j for y in lam[i+1:]) for i,x in enumerate(lam) for j in range(x))
        f,r=divmod(factorial(18),hooks)
        assert not r
        ref[lam[0]]+=f*f
    assert sum(ref)==factorial(18)
    for k in ops:
        pair,_=run(k,18,0)
        assert pair==(sum(ref[:k+1]),)*2
    print("exact Gessel operators agree with independent RSK hook sums at n=18",flush=True)
    n=8**6
    U={}
    for k in ops:
        U[k],short=run(k,n,4096)
        print("certified cumulative",k,*short,flush=True)
    compare([U[k] for k in ops])
    for k in reversed(ops):
        remaining=275-(time.monotonic()-start)
        if remaining<8: break
        t=time.monotonic()
        try: pair,short=run(k,n,0,remaining)
        except subprocess.TimeoutExpired:
            print("full-count time budget reached at k =",k,flush=True)
            break
        assert max(pair[0],U[k][0])<=min(pair[1],U[k][1])
        print("full integer cumulative",k,*short,"seconds",round(time.monotonic()-t,2),flush=True)
```
