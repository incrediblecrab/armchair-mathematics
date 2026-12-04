```python
# Test a potential that also controls gates whose output is OFF the bias grid.
# Motivation: I(p)=phi(Phi^{-1}(p)) certifies every full-support gate at every
# bias. For independent Gaussian Z_i, set X_i=1{Z_i<=Phi^{-1}(p_i)}.
# Then E[-Z_i g(X)]=I(p_i) partial_i q, and the Gaussian centroid of any
# event of probability q has norm <= I(q) (project along its centroid and
# compare with the upper tail of the same probability).
#
# For deficient supports this is not automatic. Use an integer concave
# approximation to I, check all cubic cores on <=6 bits and ALL eighth-grid
# assignments, without requiring an eighth-grid output. Concavity lets an
# upper bound survive independent selector mixtures that return to the grid.
import subprocess, tempfile
from pathlib import Path
import numpy as np
from scipy.special import ndtri

p=np.arange(1,512)/512
v=np.r_[0,np.rint(10**6*np.exp(-ndtri(p)**2/2)).astype(np.int64),0]
assert np.all(v==v[::-1]) and np.all(np.diff(v,2)<=0) and v[256]==10**6

src=r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using I=int64_t;
using Big=__int128_t;
struct Group {
 int n,N; U full,c[6]{},sw[5]{};
 Group(int n):n(n),N(1<<n),full(N==64?~U(0):(U(1)<<N)-1) {
   for(int x=0;x<N;x++)for(int i=0;i<n;i++)if(x>>i&1)c[i]|=U(1)<<x;
   for(int i=0;i+1<n;i++)sw[i]=c[i]&~c[i+1];
 }
 vector<U> orbit(U g) const {
   vector<U> a{g}; unordered_set<U> seen{g};
   auto add=[&](U x){if(seen.insert(x).second)a.push_back(x);};
   for(size_t k=0;k<a.size();k++){
     U t=a[k],lo=full^c[0];
     add(t^full);add(((t&lo)<<1)|((t>>1)&lo));
     for(int i=0;i+1<n;i++){int j=1<<i;U z=(t^(t>>j))&sw[i];add(t^z^(z<<j));}
   }
   return a;
 }
 string key(U m) const {
   int a[64];
   for(int x=0;x<N;x++)a[x]=(m>>x)&1;
   for(int k=1;k<N;k*=2)for(int x=0;x<N;x++)if(!(x&k)){
     int u=a[x],v=a[x+k];a[x]=u+v;a[x+k]=u-v;
   }
   string s;for(int x=0;x<N;x++)if(__builtin_popcount(x)==3)s+=char(a[x]);
   return s;
 }
};
vector<U> catalog(){
 vector<U> G{0,1};
 for(int n=1;n<6;n++){
   Group A(n),B(n+1); unordered_map<string,vector<U>> bins;
   for(U g:G)for(U h:A.orbit(g))bins[A.key(h)].push_back(h);
   unordered_set<U> cand;
   for(U g:G)for(U h:bins[A.key(g)])cand.insert(g|(h<<(1<<n)));
   G.clear();
   while(!cand.empty()){
     auto a=B.orbit(*cand.begin());
     G.push_back(*min_element(a.begin(),a.end()));
     for(U h:a)cand.erase(h);
   }
 }
 return G;
}
struct Point{int t[6],base[6];};
vector<Point> geom[7];
int V[513];
struct Stats{I total=0,commonBad=0,uniform=0,selector=0,adaptive=0,lower=0,unknown=0;
 double worst=1;U mask=0;int n=0,r=0,q=0;array<int,6>d{},rr{};};
int main(){
 for(int &a:V)if(scanf("%d",&a)!=1)return 1;
 auto G=catalog();if(G.size()!=578)return 2;
 Stats stats[7];
 for(U f:G){
   vector<int> axes;
   for(int i=0;i<6;i++)for(int x=0;x<64;x++)
     if(((f>>x)^(f>>(x^(1<<i))))&1){axes.push_back(i);break;}
   int n=axes.size();if(!n)continue;
   int N=1,den=1,k=1;
   for(int i=0;i<n;i++){N*=7;if(i)den*=8;}
   vector<int>Q(max(N,1<<n)),H(Q.size());
   int wal[64];U m=0;
   for(int x=0;x<(1<<n);x++){
     int y=0;for(int i=0;i<n;i++)if(x>>i&1)y|=1<<axes[i];
     wal[x]=Q[x]=(f>>y)&1;m|=U(Q[x])<<x;
   }
   for(int h=1;h<(1<<n);h*=2)for(int x=0;x<(1<<n);x++)if(!(x&h)){
     int a=wal[x],b=wal[x+h];wal[x]=a+b;wal[x+h]=a-b;
   }
   int deg=0;vector<int>S;
   for(int s=1;s<(1<<n);s++)if(wal[s]){
     deg=max(deg,__builtin_popcount(s));bool mx=true;
     for(int z=s+1;z<(1<<n);z++)if((s&z)==s&&wal[z])mx=false;
     if(mx)S.push_back(s);
   }
   int ns=S.size(),inc[6]{};
   for(int s:S)for(int i=0;i<n;i++)inc[i]+=(s>>i)&1;
   if(geom[n].empty()){
     geom[n].resize(N);
     for(int r=0;r<N;r++)for(int i=0,l=1;i<n;i++,l*=7){
       int b=r/l%7;geom[n][r].t[i]=b+1;geom[n][r].base[i]=r-b*l;
     }
   }
   for(int i=0;i<n;i++){
     for(int b=0;b<(1<<(n-i-1));b++)for(int j=0;j<k;j++){
       int x=Q[2*b*k+j],y=Q[(2*b+1)*k+j];
       for(int a=1;a<8;a++)H[(b*7+a-1)*k+j]=8*x+a*(y-x);
     }
     Q.swap(H);k*=7;
   }
   auto &st=stats[n];
   for(int r=0;r<N;r++){
     auto &p=geom[n][r];int q=Q[r]*512/(8*den);
     if(Q[r]*512!=q*(8*den))return 3;
     I B=64LL*V[q],B2=B*B,sum=0;
     array<int,6>d{};I a[6],X[6];
     for(int i=0,l=1;i<n;i++,l*=7){
       int z=abs(Q[p.base[i]+l]-Q[p.base[i]])*64;
       if(z%den)return 4;
       d[i]=z/den;a[i]=I(d[i])*V[64*p.t[i]];X[i]=a[i]*a[i];sum+=a[i];
     }
     st.total++;st.commonBad+=(Big(sum)*sum>Big(deg)*B2);
     if(sum<=B){st.selector++;continue;}
     // An integer mixture with k copies and inclusion counts u_i suffices
     // if sum k X_i/u_i <= B2. Sum of ceilings is a safe upper bound.
     auto upper=[&](const int*u,int k){
       Big z=0;
       for(int i=0;i<n;i++)if(X[i]){
         if(!u[i])return false;
         z+=(Big(k)*X[i]+u[i]-1)/u[i];
       }
       return z<=B2;
     };
     if(upper(inc,ns)){st.uniform++;continue;}
     double y[64];for(int j=0;j<ns;j++)y[j]=1./ns;
     bool done=false;
     for(int it=0;it<=32&&!done;it++){
       double u[6]{},g[6]{},hi=0;
       for(int j=0;j<ns;j++)for(int z=S[j];z;z&=z-1)u[__builtin_ctz(z)]+=y[j];
       for(int i=0;i<n;i++){g[i]=a[i]/max(u[i],1e-40);hi=max(hi,g[i]);}
       if((it&(it-1))==0){
         array<int,6> rr{};I num=0,cost=0;
         for(int i=0;i<n;i++){rr[i]=lround(4096*g[i]/hi);num+=a[i]*rr[i];}
         for(int s:S){
           I h=0;for(int z=s;z;z&=z-1){int i=__builtin_ctz(z);h+=rr[i]*rr[i];}
           cost=max(cost,h);
         }
         if(Big(num)*num>Big(B2)*cost){
           st.lower++;done=true;double score=double(num)*num/(double(B2)*cost);
           if(score>st.worst){st.worst=score;st.mask=m;st.r=r;st.q=q;st.d=d;st.rr=rr;}
           break;
         }
         int Uc[6]{},tot=0;
         for(int j=0;j<ns;j++){
           int c=lround(y[j]*65536);tot+=c;
           for(int z=S[j];z;z&=z-1)Uc[__builtin_ctz(z)]+=c;
         }
         if(upper(Uc,tot)){st.adaptive++;done=true;break;}
       }
       double norm=0;
       for(int j=0;j<ns;j++){
         double h=0;
         for(int z=S[j];z;z&=z-1){double b=g[__builtin_ctz(z)];h+=b*b;}
         y[j]*=sqrt(h);norm+=y[j];
       }
       for(int j=0;j<ns;j++)y[j]/=norm;
     }
     if(!done)st.unknown++;
   }
 }
 for(int n=1;n<=6;n++){
   auto &s=stats[n];
   printf("n=%d total=%lld commonBad=%lld max-coordinate=%lld uniform=%lld adaptive=%lld strictLower=%lld unresolved=%lld\n",
    n,(long long)s.total,(long long)s.commonBad,(long long)s.selector,(long long)s.uniform,
    (long long)s.adaptive,(long long)s.lower,(long long)s.unknown);
   if(s.lower){
     printf("  squared ratio %.9f mask=%llx input numerators",s.worst,(unsigned long long)s.mask);
     for(int i=0;i<n;i++)printf(" %d",geom[n][s.r].t[i]);
     printf(" output=%d/512 |partials| on /64:",s.q);
     for(int i=0;i<n;i++)printf(" %d",s.d[i]);
     printf(" sqrt(weights):");for(int i=0;i<n;i++)printf(" %d",s.rr[i]);puts("");
   }
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"screen.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"screen.cpp"),"-o",str(path/"screen")],check=True)
    subprocess.run([str(path/"screen")],input=" ".join(map(str,v)),text=True,check=True)
```
