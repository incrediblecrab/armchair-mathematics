```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Eliminate the mixed-pair terms from each labeled j=2 cut. At y=e*f
# its 120 transposition neighbors are 2 transpositions, 4 four-cycles,
# 48 (3,2)'s and the 66 triples through {e,f}. Once the nontriples are
# covered, residual parity at {e,f} is exactly (C_3 x)[y]=0 mod 2,
# since T^2 = 120 I + 3 C_3 + 2 C_22. The same test at an oriented
# triangle gives the layer parity. Coincident middle vertices at the
# two roots are ONE equation, not two independent ones.
src = r'''
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std; using P=uint64_t;
const P I=0xfedcba9876543210ULL;
int im(P x,int i){return (x>>(4*i))&15;}
P sw(P x,int i,int j){P a=im(x,i)^im(x,j);return x^(a<<(4*i))^(a<<(4*j));}
P rot(P x,int i,int j,int k){return sw(sw(x,i,j),j,k);}
P mul(P x,P y){P z=0;for(int i=0;i<16;i++)z|=P(im(y,im(x,i)))<<(4*i);return z;}
P iv(P x){P z=0;for(int i=0;i<16;i++)z|=P(i)<<(4*im(x,i));return z;}
P cy(vector<int>a){P z=I;for(unsigned i=0;i<a.size();i++)z^=P(a[i]^a[(i+1)%a.size()])<<(4*a[i]);return z;}
int ty(P x){int vis=0,k=0;for(int i=0;i<16;i++)if(!(vis>>i&1)){int j=i,l=0;
do{vis|=1<<j;j=im(x,j);l++;}while(j!=i);if(l>5)return -1;if(l>1)k+=1<<(3*(l-2));}return k;}
enum{F5=512,F42=65,F33=16,F322=10};
vector<pair<int,int>> E;int em[120],eid[16][16];
struct Tr{int i,j,k,m;P a;};vector<Tr>A;
int outer(P z){for(int i=0;i<16;i++){int j=im(z,i);if(j>i&&im(z,j)==i)return eid[i][j];}return -1;}
struct Hits{
 static const int N=1<<22;vector<P>K=vector<P>(N),V=vector<P>(N);int size=0;
 int home(P z){z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;return (z*0x94d049bb133111ebULL)>>42;}
 int pos(P x){int i=home(x);while(K[i]&&K[i]!=x)i=(i+1)&(N-1);return i;}
 P get(P x){return V[pos(x)];}
 void put(P x,P y){int i=pos(x);assert(!K[i]);K[i]=x;V[i]=y;size++;assert(size<N*0.83);}
 void erase(P x){int i=pos(x);assert(K[i]);int j=i;
 for(;;){j=(j+1)&(N-1);if(!K[j])break;int h=home(K[j]);if(((i-h)&(N-1))<((j-h)&(N-1))){K[i]=K[j];V[i]=V[j];i=j;}}
 K[i]=V[i]=0;size--;}
};
struct Row{P x;int r,m;};
struct DS{vector<int> p;DS(int n):p(n){iota(p.begin(),p.end(),0);}int get(int x){return p[x]==x?x:p[x]=get(p[x]);}void join(int a,int b){p[get(a)]=get(b);}};
struct Link{int a,b;vector<P> c;};
struct Run{
 int b;mt19937 g;P q,qi;set<P>C,F;Hits H;vector<Row>rows;
 unordered_map<P,int> ids;vector<P> Y;vector<Row> mids;vector<int> mt[2];
 Run(int b,P p,int seed):b(b),g(seed),q(p),qi(iv(p)){}
 P act(P x,int r){return r?mul(x,q):x;}P rel(P x,int r){return r?mul(x,qi):x;}
 bool legal(P x,P ignore=0){for(auto [i,j]:E){P y=H.get(sw(x,i,j));if(y&&y!=ignore)return false;}return true;}
 void add(P x){assert(C.insert(x).second);for(auto [i,j]:E)H.put(sw(x,i,j),x);}
 void del(P x){assert(C.erase(x));for(auto [i,j]:E)H.erase(sw(x,i,j));}
 bool base(){
 add(I);add(q);int n[2]={ty(q)==F5,ty(qi)==F5};vector<int>v(16);iota(v.begin(),v.end(),0);
 for(int k=0;n[0]<910||n[1]<910;k++){assert(k<300000);
 int r=n[0]==910?1:n[1]==910?0:k%2;shuffle(v.begin(),v.end(),g);
 P x=act(cy({v[0],v[1],v[2],v[3],v[4]}),r);int t=ty(rel(x,1-r))==F5;
 if(n[1-r]+t>910||!legal(x))continue;add(x);n[r]++;n[1-r]+=t;}
 F=C;
 for(int r:{0,1})for(int a=0;a<16;a++)for(int b=a+1;b<16;b++)
 for(int c=b+1;c<16;c++)for(int d=c+1;d<16;d++){vector<int>u={b,c,d};
 do{rows.push_back({act(cy({a,u[0],u[1],u[2]}),r),r,(1<<a)|(1<<b)|(1<<c)|(1<<d)});}while(next_permutation(u.begin(),u.end()));}
 vector<int>ord(120);iota(ord.begin(),ord.end(),0);
 for(int pass=0;pass<40;pass++){
 shuffle(rows.begin(),rows.end(),g);int miss=0,stuck=0;
 for(auto s:rows){if(H.get(s.x))continue;miss++;shuffle(ord.begin(),ord.end(),g);
 P best=0;vector<P> bb;int cost=4;
 for(int k:ord){if(em[k]&s.m)continue;auto [i,j]=E[k];P x=sw(s.x,i,j);if(ty(rel(x,1-s.r))==F5)continue;
 vector<P> bad;bool ok=1;
 for(auto [u,v]:E){P y=H.get(sw(x,u,v));if(!y)continue;if(F.count(y)){ok=0;break;}
 if(find(bad.begin(),bad.end(),y)==bad.end())bad.push_back(y);if((int)bad.size()>=cost){ok=0;break;}}
 if(ok){bb=bad;best=x;cost=bad.size();if(!cost)break;}}
 if(best){for(P y:bb)del(y);add(best);}else stuck++;}
 if(!miss)return true;if(stuck==miss)return false;}return false;}
 vector<int> loads(int r){vector<int>h(120);for(P x:C){P z=rel(x,r);int t=ty(z);
 if(t==F42)h[outer(z)]++;if(t==F5)for(int i=0;i<16;i++)if(im(z,i)!=i)h[eid[i][im(z,i)]]++;}return h;}
 bool tune(int r){auto h=loads(r);vector<int>ord(120);iota(ord.begin(),ord.end(),0);
 for(int pass=0;pass<45;pass++){
 vector<P>v(C.begin(),C.end());shuffle(v.begin(),v.end(),g);
 for(P x:v){if(F.count(x)||!C.count(x))continue;P z=rel(x,r);if(ty(z)!=F42)continue;
 int t=ty(rel(x,1-r));if(t==F5||t==F42)continue;int e=outer(z);if(h[e]%3==1)continue;
 auto [i,j]=E[e];P s=sw(x,i,j),sr=sw(z,i,j);shuffle(ord.begin(),ord.end(),g);
 for(int f:ord){if(e==f||h[f]%3==1)continue;auto [a,b]=E[f];if(im(sr,a)!=a||im(sr,b)!=b)continue;
 P y=sw(s,a,b);int t=ty(rel(y,1-r));if(t==F5||t==F42||!legal(y,x))continue;
 del(x);add(y);h[e]--;h[f]++;break;}}
 if(all_of(h.begin(),h.end(),[](int h){return h%3==1;}))return true;}return false;}
 void middle(){
 ids.reserve(18000);
 auto ins=[&](P z,int m,int r){P y=act(z,r);auto [it,newkey]=ids.emplace(y,Y.size());
 if(newkey)Y.push_back(y);mt[r].push_back(it->second);mids.push_back({y,r,m});};
 for(int r:{0,1}){for(auto a:A)ins(a.a,a.m,r);
 for(int e=0;e<120;e++)for(int f=0;f<e;f++)if(!(em[e]&em[f])){
 auto [i,j]=E[e];auto [k,l]=E[f];ins(sw(sw(I,i,j),k,l),em[e]|em[f],r);}}
 assert(mt[0].size()==6580&&mt[1].size()==6580);}
 vector<int> syndrome(){vector<int> odd(Y.size());
 for(P x:C)for(auto a:A){auto it=ids.find(rot(x,a.i,a.j,a.k));if(it!=ids.end())odd[it->second]^=1;}
 return odd;}
 void solve(){
 const int N=Y.size(),ground=N;auto d=syndrome();
 vector<pair<P,int>> rec;rec.reserve(2200000);
 for(auto s:mids){int k=ids.at(s.x);
 for(auto a:A)if(!(s.m&a.m)){P x=rot(s.x,a.i,a.j,a.k);if(legal(x))rec.emplace_back(x,k);}}
 sort(rec.begin(),rec.end());rec.erase(unique(rec.begin(),rec.end()),rec.end());
 map<vector<int>,vector<P>> sig;
 for(size_t i=0;i<rec.size();){size_t j=i;vector<int> v;
 while(j<rec.size()&&rec[j].first==rec[i].first)v.push_back(rec[j++].second);
 sig[v].push_back(rec[i].first);i=j;}
 vector<pair<P,int>>().swap(rec);
 DS ds(N+1);vector<Link> links;vector<vector<int>> adj(N);
 vector<pair<vector<int>,vector<P>>> high;
 int stat[6]={};
 for(auto &[v,c]:sig){assert(v.size()<=4);stat[v.size()]+=c.size();shuffle(c.begin(),c.end(),g);
 if(v.size()>2){high.emplace_back(v,move(c));continue;}
 int a=v[0],b=v.size()==2?v[1]:ground;ds.join(a,b);int k=links.size();
 adj[a].push_back(k);if(b<N)adj[b].push_back(k);links.push_back({a,b,move(c)});}
 printf("middle equations %d (%d shared); available repair columns of weights 1..4: %d %d %d %d; initial defects %d\n",
 N,13160-N,stat[1],stat[2],stat[3],stat[4],accumulate(d.begin(),d.end(),0));
 // Solve the component quotient, resampling shared representatives if
 // necessary. A nonzero remainder is only an obstruction for this seed.
 map<int,int> ci;for(int a=0;a<N;a++){int z=ds.get(a);if(z!=ds.get(ground)&&!ci.count(z)){int i=ci.size();ci[z]=i;}}
 using B=bitset<1536>;assert(ci.size()<1536);
 auto flip=[&](B &v,int a){auto it=ci.find(ds.get(a));if(it!=ci.end())v.flip(it->second);};
 B rhs;for(int a=0;a<N;a++)if(d[a])flip(rhs,a);
 int rem=rhs.count();bool solved=rhs.none();
 for(int attempt=0;attempt<24&&!solved;attempt++){
 shuffle(high.begin(),high.end(),g);map<int,pair<B,B>>basis;vector<int>source;B w,t=rhs;
 auto reduce=[&](B &v,B &w){for(auto it=basis.rbegin();it!=basis.rend();it++)if(v[it->first]){v^=it->second.first;w^=it->second.second;}};
 for(int j=0;j<(int)high.size()&&t.any();j++){B v,u;for(int k:high[j].first)flip(v,k);reduce(v,u);if(v.none())continue;
 int h=ci.size()-1;while(!v[h])h--;u.set(source.size());source.push_back(j);basis[h]={v,u};reduce(t,w);}
 rem=t.count();vector<P> keep;
 for(int h=0;h<(int)source.size();h++)if(w[h]){
 auto &[v,c]=high[source[h]];P x=0;for(P z:c)if(legal(z)){x=z;break;}if(!x)break;
 add(x);keep.push_back(x);}
 if(keep.size()==w.count()){for(int h=0;h<(int)source.size();h++)if(w[h])for(int j:high[source[h]].first)d[j]^=1;
 solved=true;}else for(P x:keep)del(x);}
 printf("non-ground components %zu quotient remainder %d\n",ci.size(),rem);
 for(auto &v:adj)shuffle(v.begin(),v.end(),g);
 vector<int>order(N);iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),g);
 stable_sort(order.begin(),order.end(),[&](int a,int b){return adj[a].size()<adj[b].size();});
 for(int pass=0;pass<2;pass++)for(int a:order)if(d[a]){
 vector<int>p(N+1,-1),que{a};p[a]=a;int end=-1;
 for(size_t t=0;t<que.size()&&end<0;t++){int u=que[t];for(int li:adj[u]){auto &l=links[li];
 int v=l.a^l.b^u;if(p[v]>=0)continue;
 if(none_of(l.c.begin(),l.c.end(),[&](P x){return legal(x);}))continue;
 p[v]=li;if(v==ground||d[v]){end=v;break;}que.push_back(v);}}
 if(end<0)continue;vector<P> keep;bool ok=true;
 for(int v=end;v!=a;){auto &l=links[p[v]];P x=0;for(P z:l.c)if(legal(z)){x=z;break;}
 if(!x){ok=false;break;}add(x);keep.push_back(x);v^=l.a^l.b;}
 if(ok){d[a]^=1;if(end<N)d[end]^=1;}else for(P x:keep)del(x);}
 assert(d==syndrome());
 for(int r:{0,1}){
 int bad3=0,bad22=0;for(int i=0;i<6580;i++)(i<1120?bad3:bad22)+=d[mt[r][i]];
 printf("root %d remaining C3-syndrome defects triangle %d double-edge %d\n",r,bad3,bad22);}
 }
 void audit(int r){
 int n5=0,n42=0,n33=0,n322=0;for(P x:C){int t=ty(rel(x,r));n5+=t==F5;n42+=t==F42;n33+=t==F33;n322+=t==F322;}
 int odd=0,missing=0;
 for(auto a:A){int n=0;for(int e=0;e<120;e++)if(!(em[e]&a.m)){auto [i,j]=E[e];n+=!H.get(act(sw(a.a,i,j),r));}odd+=n%2;missing+=n;}
 int f=2*n42+3*n322;auto h=loads(r);
 printf("root %d selected (5,42,33,322) %d %d %d %d; remaining (3,2) %d odd layers %d; projected j0 numerator/2 %d/2, bad j1 %td\n",
 r,n5,n42,n33,n322,missing,odd,2*(120120-f)-3*missing,count_if(h.begin(),h.end(),[](int k){return k%3!=1;}));
 assert(n5==910&&n42==6370&&missing==87360-5*n5-4*n42-6*n33-2*n322);
 // Directly verify the j=2 change of basis at every double matching.
 int literal=0,synd=0;for(int yidx=1120;yidx<6580;yidx++){P y=Y[mt[r][yidx]],z=rel(y,r);
 int missTriple=0,missOther=0;for(auto [i,j]:E){P s=sw(y,i,j);if(!H.get(s)){
 if(im(z,i)==i&&im(z,j)==j)missTriple++;else missOther++;}}
 int nb=0;for(auto a:A)nb+=C.count(rot(y,a.i,a.j,a.k));assert(((missTriple+missOther)&1)==(nb&1));
 literal+=missTriple%2;synd+=nb%2;}
 printf("root %d current odd triple residuals %d; after including still-uncovered nontriple rows, odd residuals %d\n",r,literal,synd);}
 void run(){if(!base()||!tune(0)||!tune(1)){puts("base incomplete");return;}
 middle();solve();for(auto s:rows)assert(H.get(s.x));for(int r:{0,1})audit(r);
 assert(H.size==120*(int)C.size());printf("common centers %zu distinct te %d\n",C.size(),H.size);}
};
int main(){setbuf(stdout,nullptr);for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){
 int k=E.size();em[k]=(1<<i)|(1<<j);eid[i][j]=eid[j][i]=k;E.emplace_back(i,j);}
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int k=j+1;k<16;k++)for(int rev:{0,1}){
 int a=rev?k:j,b=rev?j:k;A.push_back({i,a,b,(1<<i)|(1<<j)|(1<<k),rot(I,i,a,b)});}
 for(int b:{0,1}){printf("BRANCH %d\n",b);Run s(b,b?sw(cy({0,1,2,3}),4,5):cy({0,1,2,3,4}),17200+b);s.run();}}
'''
with TemporaryDirectory() as d:
    p=Path(d)/"middle.cpp"
    p.write_text(src)
    exe=str(p.with_suffix(""))
    subprocess.run(["g++","-std=c++17","-O3",str(p),"-o",exe],check=True)
    subprocess.run([exe],check=True,timeout=275)
```
