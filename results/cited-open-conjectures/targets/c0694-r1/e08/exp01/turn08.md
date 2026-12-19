```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <vector>
using namespace std;
using P=uint64_t;
const P I=0xfedcba9876543210ULL;
int im(P x,int i){return (x>>(4*i))&15;}
P sw(P x,int i,int j){P a=im(x,i)^im(x,j);return x^(a<<(4*i))^(a<<(4*j));}
P mul(P x,P y){P z=0;for(int i=0;i<16;i++)z|=P(im(y,im(x,i)))<<(4*i);return z;}
P inv(P x){P z=0;for(int i=0;i<16;i++)z|=P(i)<<(4*im(x,i));return z;}
P cycle(vector<int> a){P z=I;for(unsigned i=0;i<a.size();i++)z^=P(a[i]^a[(i+1)%a.size()])<<(4*a[i]);return z;}
int type(P x){
 int vis=0,k=0;for(int i=0;i<16;i++)if(!(vis>>i&1)){
 int j=i,l=0;do{vis|=1<<j;j=im(x,j);l++;}while(j!=i);
 if(l>1){if(l>5)return -1;k+=1<<(3*(l-2));}}
 return k;
}
enum{FIVE=512, FOURTWO=65, THREETHREE=16, THREE22=10, FOURMATCH=4};
vector<pair<int,int>> E;int em[120],eid[16][16];
struct Tr{P x;int mask;vector<int> ed;};
vector<Tr>A;
int outer(P z){for(int i=0;i<16;i++){int j=im(z,i);if(j>i&&im(z,j)==i)return eid[i][j];}return -1;}
// Nonzero keys and owners are packed permutations. Backward-shift deletion
// preserves lookup termination without accumulating tombstones during repairs.
struct Hits{
 static const int N=1<<22;
 vector<P> keys=vector<P>(N),owners=vector<P>(N);int size=0;
 int home(P z){z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;return (z*0x94d049bb133111ebULL)>>(64-22);}
 int pos(P x){int i=home(x);while(keys[i]&&keys[i]!=x)i=(i+1)&(N-1);return i;}
 P get(P x){return owners[pos(x)];}
 void put(P x,P y){int i=pos(x);assert(!keys[i]);keys[i]=x;owners[i]=y;size++;assert(size<N*0.85);}
 void erase(P x){int i=pos(x);assert(keys[i]);int j=i;
 for(;;){j=(j+1)&(N-1);if(!keys[j])break;int h=home(keys[j]);
 if(((i-h)&(N-1))<((j-h)&(N-1))){keys[i]=keys[j];owners[i]=owners[j];i=j;}}
 keys[i]=owners[i]=0;size--;}
};
struct Row{P x;int r,m;};
// Edmonds augmentations for a general undirected graph.
struct Blossom{
 int n;vector<vector<int>> g;vector<int> m,p,base,q;vector<char> used,bl;
 Blossom(int s):n(s),g(s),m(s,-1),p(s),base(s),q(s),used(s),bl(s){}
 int lca(int a,int b){vector<char> h(n);for(;;){a=base[a];h[a]=1;if(m[a]<0)break;a=p[m[a]];}
 for(;;){b=base[b];if(h[b])return b;b=p[m[b]];}}
 void path(int a,int b,int c){while(base[a]!=b){bl[base[a]]=bl[base[m[a]]]=1;p[a]=c;c=m[a];a=p[m[a]];}}
 bool augment(int root){
 fill(used.begin(),used.end(),0);fill(p.begin(),p.end(),-1);iota(base.begin(),base.end(),0);
 int head=0,tail=1;q[0]=root;used[root]=1;
 while(head<tail){int v=q[head++];for(int u:g[v]){
 if(base[v]==base[u]||m[v]==u)continue;
 if(u==root||(m[u]>=0&&p[m[u]]>=0)){
 int b=lca(v,u);fill(bl.begin(),bl.end(),0);path(v,b,u);path(u,b,v);
 for(int j=0;j<n;j++)if(bl[base[j]]){base[j]=b;if(!used[j]){used[j]=1;q[tail++]=j;}}}
 else if(p[u]<0){p[u]=v;if(m[u]<0){for(int j=u;j>=0;){int a=p[j],k=a<0?-1:m[a];m[j]=a;if(a>=0)m[a]=j;j=k;}return true;}
 int w=m[u];used[w]=1;q[tail++]=w;}
 }}return false;}
 void solve(mt19937 &rng){
 for(auto &v:g)shuffle(v.begin(),v.end(),rng);
 for(int i=0;i<n;i++)if(m[i]<0)for(int j:g[i])if(m[j]<0){m[i]=j;m[j]=i;break;}
 for(int i=0;i<n;i++)if(m[i]<0)augment(i);
 }
};
struct Run{
 mt19937 rng;P q,qi;set<P>C,F;Hits H;vector<Row>rows;
 Run(int b,P p):rng(16800+b),q(p),qi(inv(p)){}
 P act(P x,int r){return r?mul(x,q):x;}P rel(P x,int r){return r?mul(x,qi):x;}
 P join(int a,int b,int r){return act(A[a].x^A[b].x^I,r);}
 bool legal(P x,P except=0){for(auto [i,j]:E){P y=H.get(sw(x,i,j));if(y&&y!=except)return false;}return true;}
 void add(P x){assert(C.insert(x).second);for(auto [i,j]:E)H.put(sw(x,i,j),x);}
 void del(P x){assert(C.erase(x));for(auto [i,j]:E)H.erase(sw(x,i,j));}
 bool four(){
 add(I);add(q);F=C;int f[2]={type(q)==FIVE,type(qi)==FIVE};
 vector<int> v(16);iota(v.begin(),v.end(),0);
 for(int k=0;k<200000&&(f[0]<910||f[1]<910);k++){
 int r=f[0]==910?1:f[1]==910?0:k%2;shuffle(v.begin(),v.end(),rng);
 P x=act(cycle({v[0],v[1],v[2],v[3],v[4]}),r);int t=type(rel(x,1-r))==FIVE;
 if(f[1-r]+t>910||!legal(x))continue;add(x);F.insert(x);f[r]++;f[1-r]+=t;}
 assert(f[0]==910&&f[1]==910);
 for(int r:{0,1})for(int a=0;a<16;a++)for(int b=a+1;b<16;b++)
 for(int c=b+1;c<16;c++)for(int d=c+1;d<16;d++){
 vector<int> u={b,c,d};do{rows.push_back({act(cycle({a,u[0],u[1],u[2]}),r),(int)r,(1<<a)|(1<<b)|(1<<c)|(1<<d)});}while(next_permutation(u.begin(),u.end()));}
 vector<int> ord(120);iota(ord.begin(),ord.end(),0);
 for(int pass=0;pass<40;pass++){
 shuffle(rows.begin(),rows.end(),rng);int miss=0;
 for(auto s:rows){if(H.get(s.x))continue;miss++;shuffle(ord.begin(),ord.end(),rng);
 P best=0;vector<P> bb;int cost=4;
 for(int k:ord){if(em[k]&s.m)continue;auto [i,j]=E[k];P x=sw(s.x,i,j);
 if(type(rel(x,1-s.r))==FIVE)continue;
 vector<P> bad;bool ok=1;
 for(auto [u,v]:E){P y=H.get(sw(x,u,v));if(!y)continue;if(F.count(y)){ok=0;break;}
 if(find(bad.begin(),bad.end(),y)==bad.end())bad.push_back(y);
 if((int)bad.size()>=cost){ok=0;break;}}
 if(ok){bb=bad;best=x;cost=bad.size();if(!cost)break;}}
 if(best){for(P y:bb)del(y);add(best);}}
 if(!miss)return true;}return false;
 }
 vector<int> loads(int r){
 vector<int> h(120);for(P x:C){P z=rel(x,r);int t=type(z);if(t==FOURTWO)h[outer(z)]++;
 if(t==FIVE)for(int i=0;i<16;i++)if(im(z,i)!=i)h[eid[i][im(z,i)]]++;}return h;
 }
 void tune(int r){
 auto h=loads(r);vector<int> ord(120);iota(ord.begin(),ord.end(),0);
 for(int pass=0;pass<30;pass++){
 vector<P> cols(C.begin(),C.end());shuffle(cols.begin(),cols.end(),rng);
 for(P x:cols){if(F.count(x)||!C.count(x))continue;P z=rel(x,r);if(type(z)!=FOURTWO)continue;
 int t=type(rel(x,1-r));if(t==FIVE||t==FOURTWO)continue;int e=outer(z);if(h[e]%3==1)continue;
 auto [i,j]=E[e];P s=sw(x,i,j),sr=sw(z,i,j);shuffle(ord.begin(),ord.end(),rng);
 for(int f:ord){if(e==f||h[f]%3==1)continue;auto [a,b]=E[f];if(im(sr,a)!=a||im(sr,b)!=b)continue;
 P y=sw(s,a,b);int v=type(rel(y,1-r));if(v==FIVE||v==FOURTWO||!legal(y,x))continue;
 del(x);add(y);h[e]--;h[f]++;break;}}
 if(all_of(h.begin(),h.end(),[](int k){return k%3==1;}))break;}
 assert(h==loads(r));printf("root %d j1 bad after tune %td\n",r,count_if(h.begin(),h.end(),[](int k){return k%3!=1;}));
 }
 vector<int> parity(int r){
 vector<int> z(1120);for(int a=0;a<1120;a++)for(int e:A[a].ed){auto [i,j]=E[e];z[a]^=!!H.get(act(sw(A[a].x,i,j),r));}return z;}
 void fill33(int r){
 vector<vector<int>> g(1120);vector<pair<int,int>> all;
 int n=0;for(P x:C)n+=type(rel(x,r))==THREETHREE;
 for(int a=0;a<1120;a++)for(int b=0;b<a;b++)if(!(A[a].mask&A[b].mask)){
 P x=join(a,b,r);if(type(rel(x,1-r))==THREETHREE||!legal(x))continue;
 all.emplace_back(a,b);g[a].push_back(b);g[b].push_back(a);}
 printf("root %d private-33 graph %zu edges, initial 33s %d\n",r,all.size(),n);
 shuffle(all.begin(),all.end(),rng);for(auto [a,b]:all){
 if(n>=2180)break;P x=join(a,b,r);if(legal(x)){add(x);n++;}}
 auto odd=parity(r);
 vector<int> order(1120);iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),rng);
 stable_sort(order.begin(),order.end(),[&](int a,int b){return g[a].size()<g[b].size();});
 for(auto &v:g)shuffle(v.begin(),v.end(),rng);
 for(int pass=0;pass<2;pass++)for(int a:order)if(odd[a]){
 bool done=false;for(int b:g[a])if(odd[b]){P x=join(a,b,r);if(!legal(x))continue;
 add(x);n++;odd[a]=odd[b]=0;done=true;break;}
 if(done)continue;
 for(int u:g[a]){P x=join(a,u,r);if(!legal(x))continue;add(x);
 for(int b:g[u])if(a!=b&&odd[b]){P y=join(u,b,r);if(!legal(y))continue;
 add(y);n+=2;odd[a]=odd[b]=0;done=true;break;}
 if(done)break;del(x);}
 }
 assert(odd==parity(r));printf("root %d after odd repairs count %d defects %d\n",r,n,accumulate(odd.begin(),odd.end(),0));
 // Add 3- and 4-cycles in the graph of oriented triangles. These
 // preserve all layer parities, unlike unconstrained cardinality padding.
 for(int attempt=0;attempt<50000&&2667-n>=3;attempt++){
 int k=(2667-n)%3==0?3:4;if(2667-n<k)break;
 int a=rng()%1120,u=a;vector<int> vs{a};vector<P> tmp;
 for(int j=1;j<=k;j++){
 int v=-1;
 if(j==k){if(find(g[u].begin(),g[u].end(),a)!=g[u].end())v=a;}
 else if(!g[u].empty()){for(int z=0;z<20;z++){int b=g[u][rng()%g[u].size()];if(find(vs.begin(),vs.end(),b)==vs.end()){v=b;break;}}}
 if(v<0)break;P x=join(u,v,r);if(!legal(x))break;add(x);tmp.push_back(x);vs.push_back(v);u=v;}
 if((int)tmp.size()==k)n+=k;else for(P x:tmp)del(x);}
 assert(odd==parity(r));printf("root %d after parity-preserving padding %d/2667\n",r,n);
 }
 void match(int r,vector<P>&witness){
 int bad=0,unmatched=0,mindeg=120,edges=0,total=0,cross=0,n42=0,n33=0,n5=0,n322=0;
 int count1[120]={},count2[120][120]={},faces=0;
 auto hit=[&](int a,int b,int c){int v[3]={a,b,c};sort(v,v+3);faces++;for(int i=0;i<3;i++){count1[v[i]]++;for(int j=i+1;j<3;j++)count2[v[i]][v[j]]++;}};
 for(P x:C){P z=rel(x,r);int t=type(z);n5+=t==FIVE;n42+=t==FOURTWO;n33+=t==THREETHREE;n322+=t==THREE22;
 if(t!=FOURTWO&&t!=THREE22)continue;
 for(auto [i,j]:E){P s=sw(z,i,j);if(type(s)!=3)continue;
 vector<int>b;for(int k=0;k<16;k++)if(im(s,k)>k&&im(s,im(s,k))==k)b.push_back(eid[k][im(s,k)]);
 assert(b.size()==3);hit(b[0],b[1],b[2]);}}
 int initialfaces=faces;
 for(int a=0;a<1120;a++){
 vector<int> v;for(int e:A[a].ed){auto [i,j]=E[e];if(!H.get(act(sw(A[a].x,i,j),r)))v.push_back(e);}
 total+=v.size();Blossom g(v.size());P p=act(A[a].x,r);
 for(int i=0;i<(int)v.size();i++)for(int j=0;j<i;j++){
 int e=v[i],f=v[j];if(em[e]&em[f])continue;auto [u,w]=E[e];auto [h,k]=E[f];P x=sw(sw(p,u,w),h,k);
 if(!legal(x))continue;g.g[i].push_back(j);g.g[j].push_back(i);edges++;}
 for(auto &l:g.g)mindeg=min(mindeg,(int)l.size());
 g.solve(rng);int lost=count(g.m.begin(),g.m.end(),-1);bad+=lost>0;unmatched+=lost;
 for(int i=0;i<(int)v.size();i++)if(g.m[i]>i){
 int e=v[i],f=v[g.m[i]];auto [u,w]=E[e];auto [h,k]=E[f];P x=sw(sw(p,u,w),h,k);
 witness.push_back(x);int t=type(rel(x,1-r));cross+=t==THREETHREE||t==THREE22||t==FOURMATCH;
 for(int d=0;d<120;d++)if((em[d]&A[a].mask)==em[d])hit(d,e,f);}
 }
 int b1=0,b2=0;for(int i=0;i<120;i++){b1+=(3003-count1[i])%3!=0;
 for(int j=0;j<i;j++)if(!(em[i]&em[j]))b2+=(66-count2[j][i])%2!=0;}
 printf("root %d fixed types (5,42,33,322) %d %d %d %d; fixed pre-faces %d\n",r,n5,n42,n33,n322,initialfaces);
 printf("root %d remaining rows %d graph edges %d min degree %d; imperfect layers %d/1120 unmatched vertices %d; other-shell columns in matching %d\n",r,total,edges,mindeg,bad,unmatched,cross);
 printf("root %d independent-choice hit multiplicities: residual %d mod4=%d, j1 and j2 defects %d %d%s\n",r,120120-faces,(120120-faces)%4,b1,b2,unmatched?" (partial)":"");
 }
 void run(){
 if(!four()){puts("four-cycle cover incomplete");return;}tune(0);tune(1);fill33(0);fill33(1);
 for(auto s:rows)assert(H.get(s.x));assert(H.size==120*(int)C.size());
 printf("fixed centers %zu distinct te %d\n",C.size(),H.size);
 vector<P>w;match(0,w);match(1,w);sort(w.begin(),w.end());w.erase(unique(w.begin(),w.end()),w.end());
 vector<P> hits;hits.reserve(120*w.size());for(P x:w)for(auto [i,j]:E){P s=sw(x,i,j);assert(!H.get(s));hits.push_back(s);}
 sort(hits.begin(),hits.end());size_t repeat=hits.end()-unique(hits.begin(),hits.end());
 printf("combined new unique columns %zu, repeated transposition products beyond first %zu (not a shell certificate)\n",w.size(),repeat);
 }
};
int main(){
 setbuf(stdout,nullptr);for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){int k=E.size();em[k]=(1<<i)|(1<<j);eid[i][j]=eid[j][i]=k;E.emplace_back(i,j);}
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int k=j+1;k<16;k++)for(int rev:{0,1}){
 Tr t{rev?cycle({i,k,j}):cycle({i,j,k}),(1<<i)|(1<<j)|(1<<k),{}};
 for(int d=0;d<120;d++)if(!(em[d]&t.mask))t.ed.push_back(d);A.push_back(t);}
 for(int b:{0,1}){printf("BRANCH %d\n",b);Run s(b,b?sw(cycle({0,1,2,3}),4,5):cycle({0,1,2,3,4}));s.run();}
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/"layers.cpp"
    p.write_text(src)
    exe=str(p.with_suffix(""))
    subprocess.run(["g++","-O3","-std=c++17",str(p),"-o",exe],check=True)
    subprocess.run([exe],check=True,timeout=277)
```
