```python
import itertools, subprocess, tempfile
from pathlib import Path
import numpy as np

def hive(n):
    V=[(i,j) for i in range(n+1) for j in range(n+1-i)]
    I=[p for p in V if min(p)>0 and sum(p)<n]
    D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    E,B,H={},[],[]
    for p in V:
        for t,(a,b) in enumerate(D[:3]):
            q=p[0]+a,p[1]+b
            x,y=[(p[0]+D[j%6][0],p[1]+D[j%6][1]) for j in (t-1,t+1)]
            if not all(z in V for z in (q,x,y)): continue
            E[frozenset((p,q))]=len(B)
            row=[0]*len(V)
            for z,c in [(p,1),(q,1),(x,-1),(y,-1)]: row[V.index(z)]=c
            B.append(row)
    B=np.array(B)
    A=B[:,[V.index(p) for p in I]]
    for p in I:
        e=[E[frozenset((p,(p[0]+a,p[1]+b)))] for a,b in D]
        h=[(e[0],e[3]),(e[2],e[5]),(e[4],e[1])]
        assert all(np.array_equal(B[a]-B[b],B[h[0][0]]-B[h[0][1]]) for a,b in h)
        H.append(sum((list(pair) for pair in h),[]))
    G=[[I.index(tuple((i,j,n-i-j)[a] for a in perm[:2])) for i,j in I]
       for perm in itertools.permutations(range(3))]
    return A,H,G

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using V=array<int,10>;
using L=array<uint8_t,45>;
using U=uint64_t;
struct Hash {
 template<class T> size_t operator()(T const& a) const {
   U h=1469598103934665603ULL;
   for(auto x:a) h=(h^(unsigned)(x+1024))*1099511628211ULL;
   return h;
 }
};
int d,m,hh,A[45][10],H[10][6],G[6][10],pii[11]; V eqn[11];
set<V> rays;
long long visits=0,raw=0;
void normalize(V& v,int k){
 int g=0,sg=0;
 for(int i=0;i<k;i++){g=gcd(g,abs(v[i])); if(!sg && v[i])sg=v[i]>0?1:-1;}
 if(g)for(int i=0;i<k;i++)v[i]=v[i]/g*sg;
}
void gen(vector<V> const& src,int k,int parity){
 ++visits;
 if(k==1){
   assert(parity==1); V x{}; x[0]=1;
   for(int f=2;f<=d;f++){
     int p=pii[f],j=0; V y{};
     for(int i=0;i<f;i++)if(i!=p){
        y[i]=eqn[f][p]*x[j]; y[p]-=eqn[f][i]*x[j]; j++;
     }
     normalize(y,f); x=y;
   }
   V best=x;
   for(auto& perm:G){
     V y{}; for(int j=0;j<d;j++)y[j]=x[perm[j]];
     normalize(y,d); best=min(best,y);
   }
   ++raw; rays.insert(best); return;
 }
 vector<V> rows; rows.reserve(src.size());
 for(auto v:src){
   normalize(v,k);
   int par=0; bool nz=false;
   for(int j=0;j<k;j++){nz|=v[j]!=0;par^=(v[j]&1)&(parity>>j);}
   if(nz && !(par&1))rows.push_back(v);
 }
 sort(rows.begin(),rows.end());rows.erase(unique(rows.begin(),rows.end()),rows.end());
 int n=rows.size();
 for(int t=0;t<=n-(k-1);t++){
   auto v=rows[t]; int p=-1;
   for(int j=0;j<k;j++)if(v[j]%2 && (p<0||abs(v[j])<abs(v[p])))p=j;
   assert(p>=0);
   int pp=(parity&((1<<p)-1))|((parity>>(p+1))<<p);
   vector<V> next; next.reserve(n-t-1);
   for(int s=t+1;s<n;s++){
     V w{};int h=0;
     for(int j=0;j<k;j++)if(j!=p)w[h++]=v[p]*rows[s][j]-v[j]*rows[s][p];
     next.push_back(w);
   }
   pii[k]=p;eqn[k]=v;gen(next,k-1,pp);
 }
}
U lowmask(V const& v,int lim){
 U z=0;
 for(int i=0;i<m;i++){
   int a=inner_product(A[i],A[i]+d,v.begin(),0);
   if(a< -lim)z|=1ULL<<i;
 }
 return z;
}
vector<V> moves;
vector<array<U,4>> req;
vector<int> cheap;
void addmove(V x){
 if(all_of(x.begin(),x.end(),[](int a){return a==0;}))return;
 array<U,4> t{};
 for(int i=0;i<m;i++){
    int c=-inner_product(A[i],A[i]+d,x.begin(),0);
    for(int j=0;j<c;j++){assert(j<4);t[j]|=1ULL<<i;}
 }
 int id=moves.size();moves.push_back(x); req.push_back(t);if(!t[1])cheap.push_back(id);
}
vector<array<U,256>> tab;
int wc;
bool rootfour(U need){
 U ban=((1ULL<<m)-1)^need;
 int cnt=0,blocks=(m+7)/8;
 for(int w=0;w<wc;w++){
   U avail=~0ULL;
   for(int j=0;j<blocks && avail;j++)avail &= tab[w*blocks+j][(ban>>(8*j))&255];
   cnt+=__builtin_popcountll(avail);if(cnt>=3)return true;
 }
 return false;
}
bool spanned(V const& r, vector<V> const& vs){
 if(vs.empty())return false;
 auto v=vs[0]; int p=0;while(!v[p])p++;
 V b{},w{};
 for(int i=0;i<d;i++)w[i]=r[i]*v[p]-r[p]*v[i];
 if(all_of(w.begin(),w.end(),[](int a){return !a;}))return true;
 if(vs.size()==1)return false;
 auto u=vs[1];
 for(int i=0;i<d;i++)b[i]=u[i]*v[p]-u[p]*v[i];
 int q=0;while(q<d&&!b[q])q++;
 if(q==d)return false;
 for(int i=0;i<d;i++)if(w[i]*b[q]!=w[q]*b[i])return false;
 return true;
}
long long tests=0,four=0,spanct=0,opens=0,splits=0,done=0,roots4=0;
vector<V> left;
chrono::steady_clock::time_point deadline;
void explore(V const& r,L const& l,unordered_set<L,Hash>& seen){
 if(!seen.insert(l).second)return;
 ++tests;
 array<U,4> ban{};
 for(int i=0;i<m;i++)for(int j=l[i];j<4;j++)ban[j]|=1ULL<<i;
 if(rootfour(((1ULL<<m)-1)^ban[0])){four++;return;}
 vector<V> vs;
 for(int i=0;i<(int)moves.size();i++){
    auto &t=req[i];
    if(!((t[0]&ban[0])|(t[1]&ban[1])|(t[2]&ban[2])|(t[3]&ban[3]))){
      vs.push_back(moves[i]);if(vs.size()==3){four++;return;}
    }
 }
 if(spanned(r,vs)){spanct++;return;}
 vector<L> best;int score=-1;
 for(int k=0;k<hh;k++){
   auto h=H[k];int lo=5,hi=-5;
   for(int j=0;j<6;j+=2){int df=l[h[j]]-l[h[j+1]];lo=min(lo,df);hi=max(hi,df);}
   if(lo==hi)continue;
   vector<L> ch;int sc=999;
   for(int delta=lo;delta<=hi;delta++){
     L z=l;int inc=0;
     for(int j=0;j<6;j+=2){
       int a=h[j],b=h[j+1];
       z[a]=min(4,max((int)l[a],l[b]+delta));z[b]=min(4,max((int)l[b],l[a]-delta));
       inc+=z[a]-l[a]+z[b]-l[b];
     }
     if(!inc){ch.clear();break;}sc=min(sc,inc);
     if(find(ch.begin(),ch.end(),z)==ch.end())ch.push_back(z);
   }
   if(!ch.empty() && (best.empty()||ch.size()<best.size()||(ch.size()==best.size()&&sc>score))){
     best=ch;score=sc;
   }
 }
 if(best.empty()){
   if(opens<3){cout<<"open r:";for(int j=0;j<d;j++)cout<<" "<<r[j];cout<<" l:";for(int j=0;j<m;j++)cout<<(int)l[j];cout<<" moves "<<vs.size()<<endl;}
   opens++;return;
 }
 splits++;for(auto &z:best)explore(r,z,seen);
}
int main(){
 cin>>m>>d>>hh;
 vector<V> normals;
 for(int i=0;i<m;i++){V v{};for(int j=0;j<d;j++){cin>>A[i][j];v[j]=A[i][j];}normals.push_back(v);}
 for(int i=0;i<hh;i++)for(auto& x:H[i])cin>>x;
 for(auto& p:G)for(int j=0;j<d;j++)cin>>p[j];
 for(int p=1;p<(1<<d);p++)gen(normals,d,p);
 cout<<"rank "<<(d==6?5:6)<<" parity recursion visits "<<visits<<" raw rays "<<raw<<" unoriented D3 representatives "<<rays.size()<<endl;
 set<V> ori;map<int,int> heights;
 long long all=0;
 for(auto r:rays){
   set<V> orbit;for(auto& perm:G){
     V x{};for(int j=0;j<d;j++)x[j]=r[perm[j]];orbit.insert(x);
     for(auto& a:x)a=-a;orbit.insert(x);
   }
   all+=orbit.size();
   for(int sign:{1,-1}){
     V best;best.fill(2000);
     for(auto& perm:G){V x{};for(int j=0;j<d;j++)x[j]=sign*r[perm[j]];best=min(best,x);}
     ori.insert(best);
   }
 }
 cout<<"total oriented rays "<<all<<" oriented D3 representatives "<<ori.size()<<endl;
 for(auto r:ori){int h=0;for(int a:r)h=max(h,abs(a));heights[h]++;}
 cout<<"height histogram:";for(auto[n,c]:heights)cout<<" "<<n<<":"<<c;cout<<endl;
 int pow3=1;for(int i=0;i<d;i++)pow3*=3;
 for(int k=0;k<pow3;k++){V x{};int z=k;for(int i=0;i<d;i++){x[i]=z%3-1;z/=3;}addmove(x);}
 wc=(cheap.size()+63)/64;int blocks=(m+7)/8;tab.resize(wc*blocks);
 for(int w=0;w<wc;w++)for(int j=0;j<blocks;j++)for(int s=0;s<256;s++)
   for(int i=w*64;i<min((int)cheap.size(),(w+1)*64);i++)
     if(!((req[cheap[i]][0]>>(j*8))&s))tab[w*blocks+j][s]|=1ULL<<(i%64);
 for(auto r:ori){
   U mask=lowmask(r,0);if(rootfour(mask))roots4++;else left.push_back(r);
 }
 cout<<"root cheap-four "<<roots4<<" remaining "<<left.size()<<endl;
 deadline=chrono::steady_clock::now()+chrono::seconds(d==6?8:150);
 for(auto r:left){
   L l{};U mask=lowmask(r,0);for(int i=0;i<m;i++)l[i]=(mask>>i)&1;
   unordered_set<L,Hash> seen;explore(r,l,seen);done++;
   if(chrono::steady_clock::now()>deadline)break;
 }
 cout<<"propagation roots completed "<<done<<"/"<<left.size()<<" nodes "<<tests<<" four "<<four<<" spanned "<<spanct<<" split "<<splits<<" open "<<opens<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"fan.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"fan.cpp"),"-o",str(p/"fan")],check=True)
    for n in (5,6):
        A,H,G=hive(n)
        flat=[len(A),A.shape[1],len(H),*A.ravel(),*itertools.chain.from_iterable(H),*itertools.chain.from_iterable(G)]
        subprocess.run([str(p/"fan")],input=" ".join(map(str,flat)),text=True,check=True)
```
