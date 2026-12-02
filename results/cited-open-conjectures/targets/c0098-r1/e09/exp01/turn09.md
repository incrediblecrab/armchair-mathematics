```python
from collections import Counter
import base64, zlib, subprocess, tempfile
from pathlib import Path

blob = 'c-oDT+j4_I3`66B@!DP>?G%##|I)4yVVY^l<Y|35vP5#JUElXINR_MH)JzhEX_Xm$ks@DmH+A{M6Wk`YfF?YnjB;0Vac+a#<hHhLyA%?wUojr>)MmM;WixC==lTd?dTqs@ET%KY*d~+xn`I(20|FahUnN8QN@Y?RRQhRZND|%Dwksq~Nr7blBCts|$U4s#vIZ9Cf{-&qA!LLGxph9s8!1kF4~x#NJ<mV-jvmZMsLJX86zr3I-L5U@w-azn_)Xh|m9bC#ev2_~?vlFMKWi?v$Jig^*m5jK4qz$Yu-nTYLG%{`'
s=zlib.decompress(base64.b85decode(blob)); rows=[]; prev=b''
while s:
    a,b=s[:2]; prev=prev[:a]+s[2:2+b]; s=s[2+b:]
    k,*d=prev[:4]; v=prev[4:]; hs=[]
    while v:
        hs.append(tuple(v[1:1+v[0]])); v=v[1+v[0]:]
    assert len(hs)==4 and all(len(h)==1 for h in hs[:3])
    rows.append((k,tuple(d),tuple(sorted(h[0] for h in hs[:3])),36-sum(d)))
assert Counter(r[0] for r in rows)=={3:85,4:5}
print("k=4 signatures",[(d,n,e) for k,d,n,e in rows if k==4],flush=True)

# For singleton fibers on the three rays, a missing external direction
# makes A, tB and -(1+t)C pairwise disjoint in F37*. For k=3 they
# omit exactly two elements. Their monic quadratic has sum L(t) and
# product Q(t) of degrees <=1,2 by Newton. If >=M directions are
# missing, each power sum through degree M-1 is a polynomial identity.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using P=array<int,37>;using T=array<int,3>;using U=uint64_t;
struct Sig { T n;int M; bool works=false; int good=0; };
vector<Sig> sig;
int invs[37],choose_[37][37],pw[37][37],squares[37],maxM;
int mod(int x){int a=x%37;return a<0?a+37:a;}
struct Moment{int a[3][37]{};};
long long all=0,split=0,span10=0,rootwork=0,rootpass=0;
map<int,set<array<int,5>>> polys;
vector<U> supports(int n,int J,const int *m){
 // n-J missing low coefficients: on the smallest ray this is at most 1.
 vector<U> out;
 if(n>J+1)abort();
 P c{}; c[0]=1;
 for(int d=1;d<=min(n,J);d++){
   int z=0;for(int j=1;j<=d;j++)z+=m[j]*c[d-j];
   c[d]=mod(-z*invs[d]);
 }
 U bins[37]{};
 for(int x=1;x<37;x++){
   int f=1;for(int i=1;i<=n;i++)f=(f*x+c[i])%37;
   bins[f]|=1ULL<<(x-1);
 }
 for(int z=0;z<(n<=J?1:37);z++){
   U H=bins[z];if(__builtin_popcountll(H)!=n)continue;
   bool ok=true;
   for(int j=1;j<=J&&ok;j++){
     int val=0;for(U u=H;u;u&=u-1)val+=pw[__builtin_ctzll(u)+1][j];
     ok=(val%37==m[j]);
   }
   if(ok)out.push_back(H);
 }
 return out;
}
void test(int u,int v,int a,int b,int c){
 all++;
 P L{},Q{},older{},last{},curr{};
 L[0]=u;L[1]=v;Q[0]=a;Q[1]=b;Q[2]=c;older[0]=2;last=L;
 Moment mm;
 // The condition on the cubic middle coefficients saves most of the work.
 int m1=mod(3*u*u*v-3*(u*b+v*a)),m2=mod(3*u*v*v-3*(u*c+v*b));
 if(m1!=m2)return;
 int avail=0;
 for(int t=1;t<=35;t++){
   int l=(u+t*v)%37,q=(a+t*(b+t*c))%37;
   avail+=q && squares[mod(l*l-4*q)];
 }
 if(avail<11)return;
 split++;
 int J=1;
 for(int j=2;j<maxM;j++){
   curr.fill(0);
   for(int i=0;i<=j;i++){
     int f=(u*last[i]-a*older[i]);
     if(i)f+=v*last[i-1]-b*older[i-1];
     if(i>=2)f-=c*older[i-2];curr[i]=mod(f);
   }
   int gamma=curr[1]*invs[j]%37;bool ok=true;
   for(int i=2;i<j;i++)if(curr[i]!=(gamma*choose_[j][i])%37){ok=false;break;}
   if(!ok)break;
   mm.a[0][j]=mod(gamma-curr[0]);mm.a[1][j]=mod(gamma-curr[j]);
   mm.a[2][j]=mod((j%2?1:-1)*gamma);
   older=last;last=curr;J=j;
 }
 if(J<10)return;
 span10++;
 for(auto&f:sig){
   if(J<f.M-1||avail<f.M)continue;
   polys[f.M].insert({u,v,a,b,c});
   bool admitted=false;
   for(int C1=0;C1<37;C1++){
     mm.a[0][1]=mod(C1-u);mm.a[1][1]=mod(C1-v);mm.a[2][1]=C1;
     bool ok=true;
     for(int i=0;i<3 && f.n[i]<=f.M;i++){
       rootwork++;
       if(supports(f.n[i],f.M-1,mm.a[i]).empty()){ok=false;break;}
     }
     if(ok){admitted=true;rootpass++;break;}
   }
   if(admitted){f.works=true;f.good++;}
 }
}
int main(){
 int a,b,c,M;
 while(cin>>a>>b>>c>>M){sig.push_back({{a,b,c},M});maxM=max(maxM,M);}
 for(int x=1;x<37;x++){
   pw[x][0]=1;for(int j=1;j<37;j++)pw[x][j]=pw[x][j-1]*x%37;
   invs[x]=pw[x][35];squares[x*x%37]=1;
 }
 choose_[0][0]=1;for(int n=1;n<37;n++)for(int j=0;j<=n;j++)
   choose_[n][j]=(choose_[n-1][j]+(j?choose_[n-1][j-1]:0))%37;
 // Common scaling of the actual heights scales L by lambda and Q by
 // lambda^2, so the first nonzero coefficient of L may be normalized to 1.
 for(int u=0;u<=1;u++)for(int v=0;v<(u?37:2);v++)
 for(int a=0;a<37;a++)for(int b=0;b<37;b++)for(int c=0;c<37;c++)test(u,v,a,b,c);
 cout<<"quadratics enumerated="<<all<<" passing cubic and split screen="<<split
     <<" with span through degree 10="<<span10<<" support tests="<<rootwork<<endl;
 for(auto&[M,S]:polys)cout<<"M="<<M<<" eligible normalized quadratics="<<S.size()<<endl;
 for(auto&f:sig)cout<<"sig "<<f.n[0]<<" "<<f.n[1]<<" "<<f.n[2]<<" "<<f.M<<" "<<f.good<<"\n";
}
'''
keys=sorted({(*n,35-e) for k,d,n,e in rows if k==3})
assert min(q[-1] for q in keys)>=11 and all(q[0]<=q[-1] for q in keys)
with tempfile.TemporaryDirectory() as w:
    src=Path(w)/'m.cpp';exe=Path(w)/'m';src.write_text(cpp)
    subprocess.run(['g++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
    ans=subprocess.check_output([str(exe)],input=''.join(' '.join(map(str,q))+'\n' for q in keys),text=True)
good=set()
for line in ans.splitlines():
    if not line.startswith('sig '): print(line);continue
    *key,n=map(int,line.split()[1:])
    if n: good.add(tuple(key))
print("k=3 allowed signatures",sorted(good),"of",len(keys))
print("k=3 surviving profile records",sum((*n,35-e) in good for k,d,n,e in rows if k==3))
```
