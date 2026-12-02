```python
from collections import defaultdict, Counter
from functools import lru_cache
from math import factorial, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time

start = time.monotonic()

def add(a,b,sgn=1):
    c=a.copy()
    for ij,v in b.items():
        w=c.get(ij,0)+sgn*v
        if w: c[ij]=w
        else: c.pop(ij,None)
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
                nd[m]=add(nd.get(m,{}),mul(p,a),1-2*((mask>>(j+1)).bit_count()%2))
        dp=nd
    return dp[(1<<len(M))-1]

@lru_cache(None)
def op(k):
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
    return [((d-j)//2,(d+j)//2,j,v) for (d,j),v in p.items()]

@lru_cache(None)
def cumul(k,N):
    terms=op(k)
    S=max(0,max(s for s,b,j,v in terms))
    T=max(b for s,b,j,v in terms)
    a=[factorial(j) for j in range(k+1)]
    coeff=[tuple(a)]
    for t in range(1,N+S+1):
        a[0]=k*a[1]
        for j in range(1,k):
            u,r=divmod(t*(k-j)*a[j+1],t+j)
            assert not r
            a[j]=u+j*a[j-1]
        a[k]=k*a[k-1]
        coeff.append(tuple(a))
    out=[1]
    for n in range(1,N+1):
        if k>=n: out.append(factorial(n)); continue
        low=min(0,min(s for s,b,j,v in terms if n+s>=0))
        w={S:1}; z={T:1}
        for i in range(S,low,-1): w[i-1]=w[i]*(n+i)
        for i in range(T,0,-1): z[i-1]=z[i]*(n+i)
        num=sum(w[s]*z[b]*v*coeff[n+s][j] for s,b,j,v in terms if n+s>=0)
        val,r=divmod(num,w[0]*z[0])
        assert not r and val>0
        out.append(val)
    return out

u=[cumul(k,1280) for k in range(6,10)]
candidates=[]
ma,mb,arg=0,1,None
for n in range(8,1281):
    a,b,c=[v[n]-w[n] for w,v in zip(u,u[1:])]
    x,y=a*c,b*b
    if 8*x>3*y: candidates.append(n)
    if x*mb>y*ma: ma,mb,arg=x,y,n
print("fixed k=8, n=8..1280: exact initial maximum at n, floor(10^15 q):",
      arg,10**15*ma//mb,"initial threshold exceedances:",candidates,flush=True)
N=max(candidates)
def P(n,k):
    if not 1<=k<=n:return 0
    return cumul(k,N)[n]-(cumul(k-1,N)[n] if k>1 else 0)
@lru_cache(None)
def entry(n,k,t):
    if not 1<=k<=n:return 0
    if t==0:return P(n,k)
    return entry(n,k,t-1)**2-entry(n,k-1,t-1)*entry(n,k+1,t-1)
groups=defaultdict(list)
for n in candidates:
    for t in range(1,9):
        a,b,c=[entry(n,i,t) for i in (7,8,9)]
        assert min(a,b,c)>=0 and b>0
        if 8*a*c<=3*b*b:
            groups[t].append(n); break
    else: raise AssertionError(n)
print("fixed k=8: first local crossing depth for the initial exceedances:",dict(groups),flush=True)

src=r'''
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <algorithm>
using namespace std;using Z=mpz_class;
struct Term{int s,b,j;Z v;};
int main(int argc,char**argv){
 int k=stoi(argv[1]),n=stoi(argv[2]),prec=stoi(argv[3]);
 if(!prec){
   int h=n/k,r=n%k;Z f,den=1,v,top;
   mpz_fac_ui(f.get_mpz_t(),n);
   for(int i=0;i<k;i++){
     int l=h+(i<r)+k-1-i;
     mpz_fac_ui(v.get_mpz_t(),l);den*=v;
     for(int j=0;j<i;j++)f*=i-j+(j<r)-(i<r);
   }
   if(!mpz_divisible_p(f.get_mpz_t(),den.get_mpz_t()))return 1;
   mpz_divexact(f.get_mpz_t(),f.get_mpz_t(),den.get_mpz_t());
   mpz_ui_pow_ui(top.get_mpz_t(),k*k-1,2UL*n);top*=8;
   mpz_pow_ui(f.get_mpz_t(),f.get_mpz_t(),4);f*=3;
   cout<<(top<=f)<<" "<<long(mpz_sizeinbase(top.get_mpz_t(),2))-long(mpz_sizeinbase(f.get_mpz_t(),2))<<endl;
   return 0;
 }
 int S=0,T=0,lo=0;vector<Term> p;Term e;
 while(cin>>e.s>>e.b>>e.j>>e.v){p.push_back(e);S=max(S,e.s);lo=min(lo,e.s);T=max(T,e.b);}
 if(p.empty()||n+lo<0)return 2;
 vector<Z> wa(S-lo+1),wb(T+1),a(k+1),b(k+1);
 wa.back()=1;wb.back()=1;
 for(int i=S;i>lo;i--)wa[i-1-lo]=wa[i-lo]*(n+i);
 for(int i=T;i>0;i--)wb[i-1]=wb[i]*(n+i);
 for(auto &x:p)x.v*=wa[x.s-lo]*wb[x.b];
 a[0]=1;for(int j=1;j<=k;j++)a[j]=a[j-1]*j;b=a;
 int E=0,base=-1;Z L=0,H=0;
 for(int t=0;t<=n+S;t++){
   if(t){
     a[0]=k*a[1];b[0]=k*b[1];
     for(int j=1;j<k;j++){
       unsigned long w=(unsigned long)t*(k-j);
       auto z=a[j].get_mpz_t(),y=b[j].get_mpz_t();
       mpz_mul_ui(z,a[j+1].get_mpz_t(),w);mpz_fdiv_q_ui(z,z,t+j);
       mpz_addmul_ui(z,a[j-1].get_mpz_t(),j);
       mpz_mul_ui(y,b[j+1].get_mpz_t(),w);mpz_cdiv_q_ui(y,y,t+j);
       mpz_addmul_ui(y,b[j-1].get_mpz_t(),j);
     }
     a[k]=k*a[k-1];b[k]=k*b[k-1];
     if(t%8==0){
       int shift=(int)mpz_sizeinbase(a[0].get_mpz_t(),2)-prec;
       if(shift>0){for(int j=0;j<=k;j++){
         a[j]>>=shift;mpz_cdiv_q_2exp(b[j].get_mpz_t(),b[j].get_mpz_t(),shift);
       }E+=shift;}
     }
   }
   if(t<n+lo)continue;
   if(base<0)base=E;
   for(auto &x:p)if(t==n+x.s){
     Z w=x.v<<(E-base);
     mpz_addmul(L.get_mpz_t(),w.get_mpz_t(),(w>=0?a:b)[x.j].get_mpz_t());
     mpz_addmul(H.get_mpz_t(),w.get_mpz_t(),(w>=0?b:a)[x.j].get_mpz_t());
   }
 }
 Z den=wa[-lo]*wb[0];
 mpz_fdiv_q(L.get_mpz_t(),L.get_mpz_t(),den.get_mpz_t());
 mpz_cdiv_q(H.get_mpz_t(),H.get_mpz_t(),den.get_mpz_t());
 if(L<=0||H<L)return 3;
 int shift=max(0,(int)mpz_sizeinbase(L.get_mpz_t(),2)-192);
 L>>=shift;mpz_cdiv_q_2exp(H.get_mpz_t(),H.get_mpz_t(),shift);
 cout<<base+shift<<" "<<L<<" "<<H<<endl;
}
'''
with TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"tail")
    subprocess.run(["g++","-x","c++","-","-O3","-std=c++17","-o",exe,"-lgmpxx","-lgmp"],
                   input=src,text=True,check=True)
    for m in (9,10):
        n=m**6
        for k in range(m+1,3*m):
            ok,gap=map(int,subprocess.check_output([exe,str(k),str(n),"0"],text=True).split())
            if not ok: break
            prev=gap
        else: raise AssertionError(m)
        print("m,n,first unprotected k, bit-length gaps at k-1 and k:",m,n,k,prev,gap,flush=True)
        U=[]
        for s in range(k-2,k+2):
            data="".join("%d %d %d %d\n"%t for t in op(s))
            budget=285-(time.monotonic()-start)
            if budget<1: break
            try:
                raw=subprocess.check_output([exe,str(s),str(n),"4096"],text=True,input=data,timeout=budget)
            except subprocess.TimeoutExpired: break
            e,l,h=map(int,raw.split())
            print("u_s: s, binary exponent, lower mantissa, mantissa width:",s,e,l,h-l,flush=True)
            U.append((l<<e,h<<e))
        if len(U)<4: break
        lo=[b[0]-a[1] for a,b in zip(U,U[1:])]
        hi=[b[1]-a[0] for a,b in zip(U,U[1:])]
        assert min(lo)>0
        xl,yl=lo[0]*lo[2],hi[1]**2
        xh,yh=hi[0]*hi[2],lo[1]**2
        e=yl.bit_length()-xl.bit_length()
        if xl<<e<yl: e+=1
        fl=((10**18*xl)<<e)//yl
        assert fl==((10**18*xh)<<e)//yh and 8*xh<3*yh
        print("m,k,e,floor(10^18 * 2^e * q):",m,k,e,fl,flush=True)
```
