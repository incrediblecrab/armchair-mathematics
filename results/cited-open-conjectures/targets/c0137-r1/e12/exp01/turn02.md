```python
import sys, shutil, tempfile, subprocess, time, math, json, os
from pathlib import Path
from collections import Counter
import sympy as s

work = Path(tempfile.mkdtemp(prefix="nicol_trace_", dir=".")).resolve()
print("work:", work, "compiler:", shutil.which("g++"), flush=True)
src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <gmp.h>
using namespace std;
using W=uint32_t;
using V=vector<W>;
W p;
void trim(V& a){while(!a.empty()&&!a.back())a.pop_back();}
W inv(W a){for(W j=1;j<p;j++)if(a*j%p==1)return j; abort();}
void monic(V& a){if(!a.empty()&&a.back()!=1){W k=inv(a.back());for(auto& x:a)x=x*k%p;}}
V mul(const V& a,const V& b){
 if(a.empty()||b.empty())return {};
 V c(a.size()+b.size()-1);
 if(min(a.size(),b.size())<24){
  for(size_t i=0;i<a.size();i++)if(a[i])for(size_t j=0;j<b.size();j++)c[i+j]+=a[i]*b[j];
 }else{
  mpz_t x,y;mpz_inits(x,y,NULL);
  mpz_import(x,a.size(),-1,4,0,0,a.data());
  if(&a==&b)mpz_mul(x,x,x);
  else{mpz_import(y,b.size(),-1,4,0,0,b.data());mpz_mul(x,x,y);}
  size_t count;mpz_export(c.data(),&count,-1,4,0,0,x);assert(count<=c.size());
  mpz_clears(x,y,NULL);
 }
 for(auto& k:c)k%=p;
 trim(c);return c;
}
V sub(V a,const V& b){
 a.resize(max(a.size(),b.size()));
 for(size_t j=0;j<b.size();j++){W t=a[j]+p-b[j];a[j]=t>=p?t-p:t;}
 trim(a);return a;
}
V divrem(V a,const V& b,bool quotient=false){
 assert(!b.empty());int d=b.size()-1,k=int(a.size())-1-d;
 if(k<0)return quotient?V{}:a;
 W mi=inv(b.back());V q(quotient?k+1:0);
 for(int j=k;j>=0;j--){
  W t=(a[d+j]%p)*mi%p;
  if(quotient)q[j]=t;
  if(t){W m=p-t;for(int i=0;i<d;i++)a[j+i]+=m*b[i];}
 }
 a.resize(d);for(auto& x:a)x%=p;trim(a);
 if(quotient){assert(a.empty());return q;}return a;
}
V gcdp(V a,V b){
 while(!b.empty()){V r=divrem(move(a),b);a=move(b);b=move(r);}
 monic(a);return a;
}
V seriesinv(const V& a,int n){
 V b{1};assert(a[0]==1);
 for(int m=1;m<n;m*=2){
  int l=min(2*m,n);V cut(a.begin(),a.begin()+min(int(a.size()),l));
  V e=mul(cut,b);e.resize(l);
  for(auto& x:e)if(x)x=p-x;
  e[0]=(e[0]+2)%p;
  b=mul(b,e);b.resize(l);
 }
 return b;
}
struct Mod{
 V f,iv;int d;
 Mod(const V& a):f(a),d(int(a.size())-1){V r(a.rbegin(),a.rend());iv=seriesinv(r,d);}
 V red(V a){
  int k=int(a.size())-d;if(k<=0)return a;
  if(d<48||k<12||k>d)return divrem(move(a),f);
  V top(a.rbegin(),a.rbegin()+k);
  V v(iv.begin(),iv.begin()+k);
  V q=mul(top,v);q.resize(k);reverse(q.begin(),q.end());V z=mul(q,f);
  z.resize(d);a.resize(d);return sub(move(a),z);
 }
 V prod(const V& a,const V& b){return red(mul(a,b));}
 V frob(const V& a){
  if(p==2){if(a.empty())return {};V b(2*a.size()-1);for(size_t i=0;i<a.size();i++)b[2*i]=a[i];return red(move(b));}
  V b=a;int bit=1;while(2*bit<=int(p))bit*=2;
  for(bit/=2;bit;bit/=2){b=prod(b,b);if(bit&p)b=prod(b,a);}
  return b;
 }
};
vector<int> degs;
void ddf(V f,int mult){
 V x{0,1},xp=x;int k=1;
 while(int(f.size())-1>=2*k){
  Mod M(f);bool changed=false;
  while(int(f.size())-1>=2*k){
   int last=min(k+47,(int(f.size())-1)/2);V product;vector<V> vals;
   for(int i=k;i<=last;i++){
    xp=M.frob(xp);V z=sub(xp,x);
    product=(i==k)?z:M.prod(product,z);
    vals.push_back(move(z));
   }
   V found=gcdp(f,product);
   if(found.size()>1){
    V t=found;
    for(int i=k;i<=last && t.size()>1;i++){
     V h=gcdp(t,vals[i-k]);int degree=int(h.size())-1;
     assert(degree%i==0);
     if(degree){degs.insert(degs.end(),mult*degree/i,i);t=divrem(t,h,true);}
    }
    assert(t.size()==1);
    f=divrem(f,found,true);xp=divrem(xp,f);changed=true;
   }
   k=last+1;if(changed)break;
  }
 }
 if(f.size()>1)degs.insert(degs.end(),mult,int(f.size())-1);
}
void factor_degrees(V f,int mult){
 if(f.size()<2)return;
 V der(f.size()-1);
 for(size_t i=1;i<f.size();i++)der[i-1]=i*f[i]%p;
 trim(der);V c=gcdp(f,der), w=divrem(f,c,true);
 for(int i=1;w.size()>1;i++){
  V y=gcdp(w,c);V z=divrem(w,y,true);
  if(z.size()>1)ddf(move(z),mult*i);
  w=move(y);c=divrem(c,w,true);
 }
 if(c.size()>1){
  V root;
  for(size_t i=0;i<c.size();i++){if(i%p==0)root.push_back(c[i]);else assert(!c[i]);}
  factor_degrees(move(root),mult*p);
 }
}
int main(){
 int d;cin>>p>>d;
 assert(p<=127 && d>0 && (uint64_t)(2*d+2)*p*p<(1ULL<<32));
 vector<int> h(d+1);for(auto& v:h)cin>>v;
 V a(d+1),b(d+1),t(d+1);a[0]=2%p;b[1]=1;
 t[0]=(h[0]%int(p)+p)%p;
 for(int k=1;k<=d;k++){
  W c=(h[k]%int(p)+p)%p;
  if(c)for(int j=k%2;j<=k;j+=2)t[j]=(t[j]+c*b[j])%p;
  if(k<d){
   for(int j=(k+1)%2;j<=k+1;j+=2){
    W v=(j?b[j-1]:0)+p-a[j];a[j]=v>=p?v-p:v;
   }
   swap(a,b);
  }
 }
 assert(t.back()==1);factor_degrees(t,1);
 sort(degs.begin(),degs.end());int sum=0;
 for(int v:degs){cout<<v<<" ";sum+=v;}assert(sum==d);cout<<"\n";
}
'''
(work/"ddf.cpp").write_text(src)
cmd = ["g++","-std=c++17","-O3","-march=native",str(work/"ddf.cpp"),"-lgmp","-o",str(work/"ddf")]
subprocess.run(cmd, check=True)

driver = r'''
import sys, time, subprocess, math, json
from pathlib import Path
from functools import cache
from collections import Counter
import sympy as s
work=Path(__file__).resolve().parent
start=time.monotonic()
limit=30000
fac=[[] for _ in range(limit+1)]
for p in s.primerange(2,limit+1):
 for j in range(p,limit+1,p):fac[j].append(p)
cases=[u for u in range(3,limit+1,2) if len(fac[u])>=4 and math.prod(fac[u])==u]
Dmax=max(math.prod(p-1 for p in fac[u])//2 for u in cases)
a=b=1
for p in s.primerange(2,100):
 if a*p>2*Dmax**2:break
 a*=p;b*=p-1
N=Dmax*a//b
ph=list(range(N+1))
for p in range(2,N+1):
 if ph[p]==p:
  for j in range(p,N+1,p):ph[j]-=ph[j]//p
@cache
def ds(n):return tuple(map(int,s.divisors(n)))
@cache
def mu(n):return int(s.mobius(n))
@cache
def at2(n):return ((1<<n)-1)//math.prod(at2(d) for d in ds(n) if d<n)
def cyclo(n):
 if n==1:return [-1,1]
 D=ph[n];a=[1]+[0]*D
 for d in ds(n):
  m=mu(n//d)
  if m==1:
   for j in range(D,d-1,-1):a[j]-=a[j-d]
  if m==-1:
   for j in range(d,D+1):a[j]+=a[j-d]
 assert a[-1]==1
 return a
def divide(a,b):
 if len(a)<len(b):return None
 v=a[:];q=[0]*(len(a)-len(b)+1);bs=[(i,c) for i,c in enumerate(b) if c]
 for k in reversed(range(len(q))):
  q[k]=t=v[k+len(b)-1]
  if t:
   for j,c in bs:v[k+j]-=t*c
 return None if any(v) else q
def strip(e):
 D=len(e)-1;h=e;val=0
 for c in reversed(e):val=2*val+c
 assert val
 removed=[]
 for n in range(1,D*a//b+1):
  if ph[n]>=len(h) or val%at2(n):continue
  C=cyclo(n)
  while (q:=divide(h,C)) is not None:
   removed.append(n);h=q;val//=at2(n)
 return h,removed
def parts(H,p):
 d=len(H)//2
 res=subprocess.run([str(work/"ddf")],input=f"{p} {d}\n"+" ".join(map(str,H[d:])),
                    text=True,capture_output=True,timeout=max(1,start+253-time.monotonic()))
 if res.returncode:raise RuntimeError(res.stderr)
 L=list(map(int,res.stdout.split()));assert sum(L)==d
 return L
def sign(h,k,b):
 d=len(h)//2
 # b^d T(k/b), by homogeneous Clenshaw evaluation.
 v=0;w=0;scale=1
 for j in range(d,0,-1):
  v,w=h[d+j]*scale+k*v-b*b*w,v
  scale*=b
 return h[d]*scale+k*v-2*b*b*w
def inside(h):
 for b,ks in [(1,range(-2,3)),(16,range(-32,33)),(128,range(-256,257))]:
  old=None
  for k in ks:
   z=sign(h,k,b)
   if not z and abs(k)<2*b:return(k,k,b)
   if z:
    if old and (z>0)!=old[1]:return(old[0],k,b)
    old=(k,z>0)
def lifts(h,P):
 sums=[0];pending=set(P);w={}
 for n in range(1,max(P)*24+1):
  z=-(n*h[n] if n<len(h) else 0)-sum(h[i]*sums[n-i] for i in range(1,min(n,len(h))))
  sums.append(z)
  if any(n%p==0 for p in pending):
   e,rem=divmod(sum(mu(d)*sums[n//d] for d in ds(n)),n);assert not rem
   for p in tuple(pending):
    if n%p==0 and n//p<len(h) and e%p:
     w[p]=(n//p,(-p*e)%(p*p));pending.remove(p)
  if not pending:break
 return w,sorted(pending)
def run(i):
 u=cases[i];h,rem=strip(cyclo(u)[::2]);d=len(h)//2
 assert len(h)==2*d+1 and h==h[::-1]
 if not d:return dict(i=i,u=u,removed=rem,status="constant")
 allowed=(1<<(d+1))-1;logs=[]
 for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
  L=parts(h,p);bits=1
  for j in L:bits|=bits<<j
  allowed&=bits;logs.append((p,L))
  if allowed.bit_count()==2:break
 if allowed.bit_count()!=2:
  return dict(i=i,u=u,status="trace unresolved",degrees=[j for j in range(1,d//2+1) if allowed>>j&1],logs=logs,removed=rem)
 witness=inside(h)
 if witness is None:return dict(i=i,u=u,status="quadratic unresolved",removed=rem,logs=logs)
 w,pending=lifts(h,[2]+fac[u])
 return dict(i=i,u=u,status="ok" if not pending else "lift unresolved",d=d,removed=rem,
             logs=logs,interval=witness,w=w,pending=pending)
if __name__=="__main__":
 ix=int(sys.argv[1]);count=0
 if ix==20:
  test=run(0)
  assert test["logs"]==[(2,[4,15,24,77]),(3,[8,16,23,73]),(5,[4,12,14,22,68])]
  assert test["w"]=={2:(1,2),5:(1,5),7:(1,14),3:(3,3),11:(1,22)}
  print("cross-checked 1155:",test["interval"],flush=True)
 with (work/"certs.jsonl").open("a") as out:
  for i in range(ix,len(cases)):
   try:r=run(i)
   except subprocess.TimeoutExpired:
    print("time limit at",i,cases[i],flush=True);break
   print(json.dumps(r),file=out,flush=True)
   if r["status"] not in ("ok","constant"):
    print("needs resolution:",r,flush=True);break
   count+=1
   if i==ix or r["removed"] or count%10==0:
    print("certified",i,cases[i],"removed",r["removed"],"time",round(time.monotonic()-start,2),flush=True)
   if time.monotonic()-start>243:break
 print("batch finished:",count,"next index:",ix+count,"elapsed:",round(time.monotonic()-start,2),flush=True)
'''
(work/"scan.py").write_text(driver)
subprocess.run([sys.executable,str(work/"scan.py"),"20"], check=True)
```
