```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools as it
import math
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
import numpy as np
import networkx as nx

# Test full-dimensional cones, not equal-weight partitions. For pi an order
# of the ten independent weights, its rays are the ten prefix indicators.
# With the heaviest cell h fixed, every degree-d polar coefficient on these
# rays is a dominance sum on {0,...,d}^9. One zeta transform supplies ALL
# coefficients for ALL 9! orders with that h, using one work array at a time.
codes = ['I@UR|zeyW','IKNJlnYyW','IIe`}nj~?','I?LTMRo~w','I?LT]^u}W','IGL\\mrrzo','I@T|]ni{W','IKLT]Zr~?','IFHL]Zu}O','I@VfVe}vO','IHUuS~k{_','IB]leZRx_','I@R|uvi{W','I@VdUf|~_','I@Y]nfl}_','I@UmfZr~_','I@UmfVt~_','I@Um~Zr~?','I@UmfNx~_','I@UmfF|~_','I@U^F^u}_']
X=(np.arange(1024)[:,None]>>np.arange(10))&1
def words(t,d):
    return np.array(list(it.combinations_with_replacement(range(t),d)),dtype=int)
W2,W5=words(10,2),words(10,5)
tuples=np.indices((10,)*5).reshape(5,-1)
pow10=np.array([10000,1000,100,10,1])
idx=np.searchsorted(W5@pow10,np.sort(tuples,axis=0).T@pow10)
def banks(G):
    A=nx.to_numpy_array(G,dtype=int)
    ind=set(map(int,np.flatnonzero(((X@A)*X).sum(1)==0)))
    col={s|a for s in {b|c for b in ind for c in ind} for a in ind}
    D=[]
    for s in sorted(col):
        if any((s|1<<i) in col for i in range(10) if not s>>i&1):continue
        h=X[s];B=4-6*A-3*A*(1-np.outer(h,h))
        D.append(B)
        for a in ind:
            if a&~s:continue
            for b in ind:
                if b&~s or a&b or b<a:continue
                c=s^a^b
                if c<b or c not in ind:continue
                H=X[[a,b,c]]
                D.append(B-6*H.T@H+2*np.outer(h,h))
    for delta in ind:
        if (1023^delta) not in col:continue
        h=X[1023^delta];C=A*(1-np.outer(h,h))
        B=4-6*A-3*C
        for k in (3,5,7,9,11,13,15,16):
            D.append(4*64**2*B+81*(64*k*C-k*k))
    D=np.unique(D,axis=0)
    # D is already a symmetric polarization. For degree five use 5! times
    # its symmetric polarization (monomial coefficient times product alpha!).
    ys={(1,)*10}
    for s in it.combinations(range(10),6):
        H=G.subgraph(s)
        if sorted(dict(H.degree()).values())==[3,3,3,3,3,5]:
            hub=next(i for i,d in H.degree if d==5)
            b=np.zeros(10,int);b[list(s)]=1;b[hub]=3
            # A positive test vector makes the denominator positive on faces.
            ys.add(tuple(np.maximum(1,A@b)))
    i,j,k,l,m=tuples
    e=A[i,j];f=e*A[j,k];g=f*A[k,l]
    tri=f*A[k,i];four=g*A[l,i];path4=g*A[l,m]
    P=[]
    for yy in sorted(ys):
        y=np.array(yy)
        def collect(v):
            out=np.zeros(len(W5),dtype=np.int64)
            np.add.at(out,idx,v)
            return out
        base=collect(y[m]**2*(4-9*e))
        t3=collect(y[m]**2*tri-y[i]*y[l]*g)
        t4=collect(y[m]**2*four-y[i]*y[m]*path4)
        for u4 in (11,12,14,16):
            P.append(16*base-9*(8*u4*t3+u4*u4*t4))
    P=np.array(P)*np.array([math.prod(math.factorial(list(w).count(i)) for i in set(w)) for w in W5])
    P//=np.gcd.reduce(abs(P),axis=1)[:,None]
    P=P[:,idx]
    assert len(P)<=64 and int(np.abs(P).sum(1).max())<2**60
    assert np.abs(P).max()<2**31
    autos=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    classes=[]
    for h in range(10):
        orbit={a[h] for a in autos}
        if h==min(orbit):classes.append((h,len(orbit)))
    return D.reshape(-1,100),P,classes

src=r'''
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U=uint64_t;using L=int64_t;
struct Data{int d,n,nt;std::vector<int> coeff;};
template<int d>struct Lut{
 int h,n=1,pw[10];std::vector<U> good;int banks;
 std::vector<std::array<int,d>> ranks;
 Lut(int h,const Data& B):h(h),banks((B.n+63)/64){
  for(int j=0;j<10;j++){pw[j]=(j==h?0:n);if(j!=h)n*=d+1;}
  good.assign(size_t(banks)*n,0);
  std::vector<int> index(B.nt);
  for(int k=0;k<B.nt;k++){
   int a=k,need[10]={};
   for(int z=1;z<=d;z++){int i=a%10;a/=10;need[i]=std::max(need[i],z);}
   for(int j=0;j<10;j++)index[k]+=pw[j]*need[j];
  }
  std::vector<L> acc(n);
  for(int b=0;b<B.n;b++){
   std::fill(acc.begin(),acc.end(),0);
   auto row=B.coeff.data()+size_t(b)*B.nt;
   for(int k=0;k<B.nt;k++)acc[index[k]]+=row[k];
   for(int p=1;p<n;p*=d+1)
     for(int s=0;s<n;s+=p*(d+1))
       for(int j=s+p;j<s+p*(d+1);j++)acc[j]+=acc[j-p];
   auto mask=U(1)<<(b%64);auto dst=good.data()+size_t(b/64)*n;
   for(int s=0;s<n;s++)if(acc[s]>=0)dst[s]|=mask;
   if(b==0 || b==B.n-1){
    // Independent direct multilinear evaluation on mixed prefix rays.
    for(int q=0;q<7;q++){
     int at=(L(369103)*q+3011)%n,z=at,level[10];
     for(int j=0;j<10;j++){if(j==h)level[j]=d;else{level[j]=z%(d+1);z/=d+1;}}
     L sum=0;for(int k=0;k<B.nt;k++){
      int a=k;bool ok=true;for(int j=1;j<=d;j++){if(level[a%10]<j){ok=false;break;}a/=10;}
      if(ok)sum+=row[k];
     }if(sum!=acc[at])std::abort();
    }
   }
  }
  for(int k=0;k<B.nt;k++){
   int a=k;std::array<int,d> r;
   for(int j=d-1;j>=0;j--){r[j]=a%10;a/=10;}
   if(std::is_sorted(r.begin(),r.end()))ranks.push_back(r);
  }
  std::stable_sort(ranks.begin(),ranks.end(),[](auto a,auto b){
   auto score=[](auto r){int uniq=1;for(int j=1;j<d;j++)uniq+=r[j]!=r[j-1];
    return 40*uniq+abs(3-r[d/2])+r.back();};return score(a)<score(b);});
 }
 bool passes(const std::array<int,10>& pi)const{
  int pr[10],s=0;for(int j=0;j<10;j++){s+=pw[pi[j]];pr[j]=s;}
  for(int b=0;b<banks;b++){
   U avail=~U(0);auto lut=good.data()+size_t(b)*n;
   for(const auto&r:ranks){
    int ix=0;for(int a:r)ix+=pr[a];
    avail&=lut[ix];if(!avail)break;
   }if(avail)return true;
  }return false;
 }
};
int main(int argc,char**argv){
 int dims[3];if(fread(dims,4,3,stdin)!=3)return 2;
 Data D{2,dims[0],100,{}},P{5,dims[1],100000,{}};
 for(auto*b:{&D,&P}){b->coeff.resize(size_t(b->n)*b->nt);
  if(fread(b->coeff.data(),4,b->coeff.size(),stdin)!=b->coeff.size())return 2;}
 auto t=std::chrono::steady_clock::now();int limit=atoi(argv[1]);
 L total[3]={};
 for(int g=0;g<dims[2];g++){
  int a[2];if(fread(a,4,2,stdin)!=2)return 2;int h=a[0];
  Lut<2> dj(h,D);Lut<5> u(h,P);
  std::array<int,10>pi;pi[0]=h;int j=1;for(int i=0;i<10;i++)if(i!=h)pi[j++]=i;
  int cnt[3]={};
  do{int k=dj.passes(pi)?0:u.passes(pi)?1:2;cnt[k]++;}while(std::next_permutation(pi.begin()+1,pi.end()));
  for(int i=0;i<3;i++)total[i]+=L(a[1])*cnt[i];
  printf(" heaviest %d orbit %d D/J %d U %d left %d\n",h,a[1],cnt[0],cnt[1],cnt[2]);fflush(stdout);
  if(std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()>limit)break;
 }
 printf("labeled full-dimensional cones: D/J %lld, additional U %lld, unresolved tested %lld, unvisited %lld\n",
 (long long)total[0],(long long)total[1],(long long)total[2],3628800LL-total[0]-total[1]-total[2]);
}
'''
start=time.monotonic()
with tempfile.TemporaryDirectory() as td:
    p=Path(td);(p/"run.cpp").write_text(src)
    subprocess.run([shutil.which("c++"),"-std=c++20","-O3","-o",str(p/"run"),str(p/"run.cpp")],check=True)
    for g in (11,6,10,7,2,3,4,0,1,5,8,9,12,13,14,15,16,17,18,19,20):
        left=245-(time.monotonic()-start)
        if left<12:break
        D,P,C=banks(nx.from_graph6_bytes(codes[g].encode()))
        data=b"".join(np.asarray(v,dtype=np.int32).tobytes() for v in ([len(D),len(P),len(C)],D,P,C))
        print("core",g,codes[g],"generators",len(D),len(P),flush=True)
        run=subprocess.run([str(p/"run"),str(max(2,int(left)-5))],input=data,stdout=subprocess.PIPE,check=True)
        print(run.stdout.decode().strip(),"elapsed",round(time.monotonic()-start,1),flush=True)
```
