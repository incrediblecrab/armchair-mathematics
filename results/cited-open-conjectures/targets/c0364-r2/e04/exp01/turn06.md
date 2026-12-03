```python
import itertools, subprocess, tempfile
from pathlib import Path

def data(n):
    V = [(i,j) for i in range(n+1) for j in range(n+1-i)]
    I = [p for p in V if min(p)>0 and sum(p)<n]
    D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    E, B, H = {}, [], []
    for p in V:
        for t,(a,b) in enumerate(D[:3]):
            q = p[0]+a,p[1]+b
            x,y = [(p[0]+D[j%6][0],p[1]+D[j%6][1]) for j in (t-1,t+1)]
            if not all(z in V for z in (q,x,y)): continue
            E[frozenset((p,q))] = len(B)
            B.append([int(z==p)+int(z==q)-int(z==x)-int(z==y) for z in V])
    for p in I:
        e = [E[frozenset((p,(p[0]+a,p[1]+b)))] for a,b in D]
        h = [e[j] for j in (0,3,2,5,4,1)]
        assert all(B[h[0]][i]-B[h[1]][i]==B[h[k]][i]-B[h[k+1]][i]
                   for k in (2,4) for i in range(len(V)))
        H.extend(h)
    G = [I.index(tuple((i,j,n-i-j)[a] for a in perm[:2]))
         for perm in itertools.permutations(range(3)) for i,j in I]
    return " ".join(map(str,[len(B),len(I),*(b[V.index(p)] for b in B for p in I),*H,*G]))

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using V=array<int,10>; using L=array<unsigned char,45>; using U=uint64_t;
struct Hash{template<class T> size_t operator()(T const& a)const{
 U h=1469598103934665603ULL;for(auto x:a)h=(h^(unsigned)(x+1024))*1099511628211ULL;return h;}};
int m,d,H[10][6],G[6][10],pv[11];V A[45],eq[11];
vector<pair<int,int>> terms[45];
void norm(V& v,int k){
 int g=0,s=0;for(int i=0;i<k;i++){g=gcd(g,abs(v[i]));if(!s&&v[i])s=v[i]>0?1:-1;}
 if(g)for(int i=0;i<k;i++)v[i]=v[i]/g*s;
}
unordered_set<V,Hash> rays;
long long visits=0;
void fan(vector<V> a,int k){
 visits++;
 if(k==1){
   V x{};x[0]=1;
   for(int f=2;f<=d;f++){
     V y{};int p=pv[f],j=0;
     for(int i=0;i<f;i++)if(i!=p){y[i]=eq[f][p]*x[j];y[p]-=eq[f][i]*x[j];j++;}
     norm(y,f);x=y;
   }
   rays.insert(x);return;
 }
 for(auto& v:a)norm(v,k);
 sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());
 if(!a.empty()&&a.front()==V{})a.erase(a.begin());
 for(int t=0;t+(k-1)<=(int)a.size();t++){
   const V& v=a[t];int p=-1;
   for(int j=0;j<k;j++)if(v[j]&&(p<0||abs(v[j])<abs(v[p])))p=j;
   assert(p>=0);pv[k]=p;eq[k]=v;
   vector<V> b;b.reserve(a.size()-t-1);
   for(int s=t+1;s<(int)a.size();s++){
     V w{};int h=0;
     for(int j=0;j<k;j++)if(j!=p)w[h++]=v[p]*a[s][j]-v[j]*a[s][p];
     b.push_back(w);
   }
   fan(move(b),k-1);
 }
}
U need(V const& x){
 U z=0;for(int j=0;j<m;j++)if(inner_product(A[j].begin(),A[j].end(),x.begin(),0)<0)z|=1ULL<<j;
 return z;
}
void points(L const& l,V lo,V hi,vector<V>& out,int limit){
 if((int)out.size()>=limit)return;
 bool changed=true;
 while(changed){
   changed=false;
   for(int j=0;j<m;j++){
     int best=l[j];for(auto [i,c]:terms[j])best+=c>0?hi[i]:-lo[i];
     if(best<0)return;
     for(auto [i,c]:terms[j]){
       if(c>0&&hi[i]-best>lo[i]){lo[i]=hi[i]-best;changed=true;}
       if(c<0&&lo[i]+best<hi[i]){hi[i]=lo[i]+best;changed=true;}
     }
   }
 }
 int p=-1;
 for(int i=0;i<d;i++)if(lo[i]<hi[i]&&(p<0||hi[i]-lo[i]<hi[p]-lo[p]))p=i;
 if(p<0){if(lo!=V{})out.push_back(lo);return;}
 int top=hi[p];
 for(int a=lo[p];a<=top&&(int)out.size()<limit;a++){lo[p]=hi[p]=a;points(l,lo,hi,out,limit);}
}
vector<V> enumerate(L const& l,int limit){
 // At a vertex, Cramer's numerator is bounded by d*max(l)*2^(d-1):
 // each cofactor is bounded by Hadamard, each row having norm <=2.
 int b=d*(*max_element(l.begin(),l.end()))*(1<<(d-1));
 V lo{},hi{};for(int i=0;i<d;i++){lo[i]=-b;hi[i]=b;}
 vector<V> out;points(l,lo,hi,out,limit);return out;
}
vector<V> cheap;vector<array<U,256>> tab;int words,blocks;
struct Found{int n=0,id[2]={0,0};};
unordered_map<U,Found> cache;
Found query(U z){
 auto it=cache.find(z);if(it!=cache.end())return it->second;
 U ban=((1ULL<<m)-1)^z;Found a;
 for(int w=0;w<words;w++){
   U avail=~0ULL;
   for(int j=0;j<blocks&&avail;j++)avail&=tab[w*blocks+j][(ban>>(8*j))&255];
   while(avail){
     if(a.n==2){a.n=3;break;}
     a.id[a.n++]=64*w+__builtin_ctzll(avail);avail&=avail-1;
   }
   if(a.n==3)break;
 }
 if(cache.size()<900000)cache.emplace(z,a);return a;
}
bool spanned(V const& r,vector<V> const& vs){
 if(vs.empty())return false;
 auto v=vs[0];int p=0;while(!v[p])p++;
 V w{},b{};
 for(int i=0;i<d;i++)w[i]=r[i]*v[p]-r[p]*v[i];
 if(w==V{})return true;
 if(vs.size()==1)return false;
 auto u=vs[1];for(int i=0;i<d;i++)b[i]=u[i]*v[p]-u[p]*v[i];
 if(b==V{})return false;
 int q=0;while(!b[q])q++;
 for(int i=0;i<d;i++)if((long long)w[i]*b[q]!=(long long)w[q]*b[i])return false;
 return true;
}
long long nodes=0,fc=0,sc=0,bc=0,oc=0,ec=0,done=0;
chrono::steady_clock::time_point deadline;
bool explore(V const& r,L const& l,unordered_set<L,Hash>& seen){
 if(!seen.insert(l).second)return true;
 if((++nodes%4096)==0&&chrono::steady_clock::now()>deadline)return false;
 U z=0;bool nonbinary=false;for(int j=0;j<m;j++){if(l[j])z|=1ULL<<j;if(l[j]>1)nonbinary=true;}
 auto f=query(z);
 if(f.n==3){fc++;return true;}
 vector<V> vs;for(int i=0;i<f.n;i++)vs.push_back(cheap[f.id[i]]);
 if(spanned(r,vs)){sc++;return true;}
 if(nonbinary){
   ec++;vs=enumerate(l,3);
   if(vs.size()==3){fc++;return true;}
   if(spanned(r,vs)){sc++;return true;}
 }
 vector<L> best;int score=-1;
 for(int k=0;k<d;k++){
   auto h=H[k];int low=5,high=-5;
   for(int j=0;j<6;j+=2){int df=l[h[j]]-l[h[j+1]];low=min(low,df);high=max(high,df);}
   if(low==high)continue;
   vector<L> ch;int s=999;
   for(int delta=low;delta<=high;delta++){
     L q=l;int inc=0;
     for(int j=0;j<6;j+=2){
       int a=h[j],b=h[j+1];
       q[a]=min(4,max((int)l[a],l[b]+delta));q[b]=min(4,max((int)l[b],l[a]-delta));
       inc+=q[a]-l[a]+q[b]-l[b];
     }
     if(!inc){ch.clear();break;}s=min(s,inc);
     if(find(ch.begin(),ch.end(),q)==ch.end())ch.push_back(q);
   }
   if(!ch.empty()&&(best.empty()||ch.size()<best.size()||(ch.size()==best.size()&&s>score))){best=move(ch);score=s;}
 }
 if(best.empty()){
   if(oc<3){cout<<"open r:";for(int j=0;j<d;j++)cout<<" "<<r[j];cout<<" l:";for(int j=0;j<m;j++)cout<<(int)l[j];cout<<endl;}
   oc++;return true;
 }
 bc++;for(auto& q:best)if(!explore(r,q,seen))return false;
 return true;
}
int main(){
 cin>>m>>d;
 for(int i=0;i<m;i++)for(int j=0;j<d;j++){cin>>A[i][j];if(A[i][j])terms[i].push_back({j,A[i][j]});}
 for(int i=0;i<d;i++)for(auto& v:H[i])cin>>v;
 for(auto& p:G)for(int j=0;j<d;j++)cin>>p[j];
 fan(vector<V>(A,A+m),d);
 cout<<"d "<<d<<" fan calls "<<visits<<" oriented rays "<<2*rays.size()<<endl;
 if(d==6)assert(2*rays.size()==1114);
 set<V> ori;
 for(auto r:rays)for(int sg:{1,-1}){
   V best;best.fill(100000);
   for(auto& p:G){V x{};for(int j=0;j<d;j++)x[j]=sg*r[p[j]];best=min(best,x);}
   ori.insert(best);
 }
 L ones{};for(int i=0;i<m;i++)ones[i]=1;
 cheap=enumerate(ones,2000000);assert(cheap.size()<2000000);
 cout<<"oriented orbit representatives "<<ori.size()<<" all nonzero unit-slack moves "<<cheap.size()<<endl;
 words=(cheap.size()+63)/64;blocks=(m+7)/8;tab.resize(words*blocks);
 for(int i=0;i<(int)cheap.size();i++){
   U req=need(cheap[i]);for(int j=0;j<blocks;j++)for(int s=0;s<256;s++)
     if(!((req>>(8*j))&s))tab[(i/64)*blocks+j][s]|=1ULL<<(i%64);
 }
 vector<V> todo;long long rf=0,rs=0;
 for(auto r:ori){
   U z=need(r);auto f=query(z);if(f.n==3){rf++;continue;}
   vector<V> vs;for(int i=0;i<f.n;i++)vs.push_back(cheap[f.id[i]]);
   if(spanned(r,vs)){rs++;continue;}todo.push_back(r);
 }
 cout<<"root four "<<rf<<" root spanned "<<rs<<" remaining "<<todo.size()<<endl;
 deadline=chrono::steady_clock::now()+chrono::seconds(d==6?10:194);
 for(auto r:todo){
   L l{};U z=need(r);for(int i=0;i<m;i++)l[i]=(z>>i)&1;
   unordered_set<L,Hash> seen;if(!explore(r,l,seen))break;
   done++;
 }
 cout<<"completed residual roots "<<done<<"/"<<todo.size()<<" nodes "<<nodes<<" four "<<fc
     <<" spanned "<<sc<<" split "<<bc<<" open "<<oc<<" nonbinary enumerations "<<ec<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p/"fan.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"fan.cpp"),"-o",str(p/"fan")],check=True)
    for n in (5,6):
        try:
            subprocess.run([str(p/"fan")], input=data(n),text=True,check=True,timeout=245 if n==6 else 20)
        except subprocess.TimeoutExpired:
            print("rank",n,"outer time limit; only printed stages completed",flush=True)
```
