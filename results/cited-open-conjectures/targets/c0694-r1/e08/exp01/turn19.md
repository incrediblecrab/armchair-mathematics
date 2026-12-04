```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Certify a single packing, not a sum of matchings with multiplicities:
# finish whole layers first, repair the literal cuts without disturbing them,
# then test the remaining layer graphs against the entire resulting packing.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;using P=uint64_t;
const P I=0xfedcba9876543210ULL;
int im(P x,int i){return (x>>(4*i))&15;}
P sw(P x,int i,int j){P a=im(x,i)^im(x,j);return x^(a<<(4*i))^(a<<(4*j));}
P mul(P x,P y){P z=0;for(int i=0;i<16;i++)z|=P(im(y,im(x,i)))<<(4*i);return z;}
P iv(P x){P z=0;for(int i=0;i<16;i++)z|=P(i)<<(4*im(x,i));return z;}
P cy(vector<int>a){P z=I;for(unsigned i=0;i<a.size();i++)z^=P(a[i]^a[(i+1)%a.size()])<<(4*a[i]);return z;}
int ty(P x){int vis=0,t=0;for(int i=0;i<16;i++)if(!(vis>>i&1)){int j=i,k=0;do{vis|=1<<j;j=im(x,j);k++;}while(j!=i);
 if(k>5)return -1;if(k>1)t+=1<<(3*(k-2));}return t;}
int hd(P x,P y){P d=x^y;return __builtin_popcountll((d|(d>>1)|(d>>2)|(d>>3))&0x1111111111111111ULL);}
bool shell(int t){return t==512||t==65||t==16||t==10||t==4;}
vector<pair<int,int>> E;int em[120],eid[16][16],ix[120][120];
P ed(P x,int e){auto [i,j]=E[e];return sw(x,i,j);}
int outer(P x){for(int i=0;i<16;i++){int j=im(x,i);if(j>i&&im(x,j)==i)return eid[i][j];}return -1;}
struct Tr{P x;int mask;array<int,3>d;vector<int>ext;vector<pair<int,int>>opts;};
vector<Tr>A;vector<P>B;set<P>R;map<P,int> ai;
struct Hits{
 static const int N=1<<23;vector<P>K=vector<P>(N),V=vector<P>(N);int size=0;
 int home(P z){z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;return (z*0x94d049bb133111ebULL)>>41;}
 int pos(P x){int i=home(x);while(K[i]&&K[i]!=x)i=(i+1)&(N-1);return i;}
 P get(P x){return V[pos(x)];}
 void put(P x,P y){int i=pos(x);assert(!K[i]);K[i]=x;V[i]=y;size++;assert(size<N*0.84);}
 void erase(P x){int i=pos(x);assert(K[i]);int j=i;for(;;){j=(j+1)&(N-1);if(!K[j])break;int h=home(K[j]);
 if(((i-h)&(N-1))<((j-h)&(N-1))){K[i]=K[j];V[i]=V[j];i=j;}}K[i]=V[i]=0;size--;}
};
struct Bits{array<P,86>w{};void flip(int i){w[i/64]^=P(1)<<(i%64);}
 bool at(int i)const{return w[i/64]>>(i%64)&1;}int top()const{for(int j=85;j>=0;j--)if(w[j])return 64*j+63-__builtin_clzll(w[j]);return -1;}
 void add(const Bits&v,int hi=85){for(int j=0;j<=hi;j++)w[j]^=v.w[j];}
 int weight()const{int n=0;for(P x:w)n+=__builtin_popcountll(x);return n;}};
struct Cut{int faces=0;array<int,120>h{};Bits v;};
struct Row{P x;vector<int>nb;int w=1;bool must;unsigned mask[2]={};};
struct Col{P x;vector<int>h;unsigned mask=0;bool pure=false;int tag=-1;};
struct Run{
 int b;P q,qi;mt19937 g;set<P>C,coreC;Hits H;vector<Row>S;
 Run(int b,int seed):b(b),q(b?sw(cy({0,1,2,3}),4,5):cy({0,1,2,3,4})),qi(iv(q)),g(seed){}
 P rel(P x,int r){return r?mul(x,qi):x;}P act(P x,int r){return r?mul(x,q):x;}
 P join(int a,int v,int r){return act(A[a].x^A[v].x^I,r);}
 void add(P x){assert(C.insert(x).second);for(auto [i,j]:E)H.put(sw(x,i,j),x);}
 void del(P x){assert(C.erase(x));for(auto [i,j]:E)H.erase(sw(x,i,j));}
 bool legal(P x,P except=0){for(auto [i,j]:E){P y=H.get(sw(x,i,j));if(y&&y!=except)return false;}return true;}
 bool core(){
 unordered_map<P,int> rid,cid;vector<Col>Z;vector<vector<int>> cut;
 for(P x:R)if(R.count(mul(x,qi))){rid[x]=S.size();S.push_back({x,{},1,ty(x)!=3||ty(mul(x,qi))!=3});}
 for(int r:{0,1})for(P z:B){P y=act(z,r);int t=ty(rel(y,1-r));if(t!=8&&t!=2)continue;
 int k=cut.size();cut.emplace_back();for(auto [i,j]:E)if(im(z,i)==i&&im(z,j)==j)S[rid.at(sw(y,i,j))].mask[r]|=1u<<k;}
 for(int j=0;j<(int)S.size();j++)for(auto [u,v]:E){P x=sw(S[j].x,u,v);
 if(x!=I&&x!=q&&(hd(x,I)<5||hd(x,q)<5))continue;auto [it,f]=cid.emplace(x,Z.size());if(f)Z.push_back({x,{}});
 int k=it->second;Z[k].h.push_back(j);S[j].nb.push_back(k);}
 for(int k=0;k<(int)Z.size();k++){auto &c=Z[k];int t[]={ty(c.x),ty(mul(c.x,qi))};c.pure=t[0]==4&&t[1]==4;
 for(int j:c.h)for(int r:{0,1})if(t[r]==10||t[r]==65)c.mask^=S[j].mask[r];
 for(unsigned m=c.mask;m;m&=m-1)cut[__builtin_ctz(m)].push_back(k);}
 add(I);add(q);unsigned syn=Z[cid[I]].mask^Z[cid[q]].mask;int tick=0;
 for(int stage:{0,1}){bool solved=false;
 for(int it=0;it<80000;it++){vector<int>holes;
 for(int j=0;j<(int)S.size();j++)if((stage||S[j].must)&&!H.get(S[j].x))holes.push_back(j);
 if(holes.empty()&&!syn){solved=true;break;}int row=-1,k=-1;
 if(!holes.empty()&&(!syn||g()%10)){row=holes[g()%holes.size()];if(g()%8==0&&S[row].w<40)S[row].w++;}
 else {vector<int>v;for(unsigned m=syn;m;m&=m-1)v.push_back(__builtin_ctz(m));k=v[g()%v.size()];}
 auto &vv=row>=0?S[row].nb:cut[k];int off=g()%vv.size(),winner=-1,bs=-1000000;vector<int>ev;
 for(int j=0;j<min(150,(int)vv.size());j++){int v=vv[(off+j)%vv.size()];auto &c=Z[v];if(C.count(c.x)||(!stage&&c.pure))continue;
 int score=0;unsigned m=syn^c.mask;vector<int>bad;++tick;
 for(int i:c.h)if(stage||S[i].must)score+=S[i].w;
 for(auto [u,h]:E){P y=H.get(sw(c.x,u,h));if(!y)continue;int w=cid.at(y);if(Z[w].tag==tick)continue;Z[w].tag=tick;
 assert(y!=I&&y!=q);bad.push_back(w);m^=Z[w].mask;for(int i:Z[w].h)if(stage||S[i].must)score-=S[i].w;}
 score+=3*(__builtin_popcount(syn)-__builtin_popcount(m));int s=32*score+int(g()%70)-(int)bad.size();
 if(s>bs){bs=s;winner=v;ev=move(bad);}}
 if(winner>=0){for(int w:ev){del(Z[w].x);syn^=Z[w].mask;}add(Z[winner].x);syn^=Z[winner].mask;}}
 if(!solved)return false;}coreC=C;return true;}
 void fives(){
 int n[2]={};for(P x:C)for(int r:{0,1})n[r]+=ty(rel(x,r))==512;
 vector<int>v(16);iota(v.begin(),v.end(),0);
 while(n[0]<910||n[1]<910){int r=n[0]==910?1:n[1]==910?0:g()%2;shuffle(v.begin(),v.end(),g);
 P x=act(cy({v[0],v[1],v[2],v[3],v[4]}),r);int t=ty(rel(x,1-r))==512;
 if(n[1-r]+t>910||!legal(x))continue;add(x);n[r]++;n[1-r]+=t;}}
 vector<int>demand(int r){vector<int>d(1120,1);for(P x:C){P z=rel(x,r);int t=ty(z);
 if(t==512)for(auto [i,j]:E){P y=sw(z,i,j);if(ty(y)==9)d[ai.at(ed(y,outer(y)))]^=1;}
 if(t==16)for(int i=0;i<16;i++){int j=im(z,i),k=im(z,j);if(j>i&&k>i&&im(z,k)==i)d[ai.at(cy({i,j,k}))]^=1;}}return d;}
 bool route(int r){
 for(int epoch=0;epoch<14;epoch++){
 auto d=demand(r);vector<vector<int>>G(1120);vector<int>order(1120);
 for(int a=0;a<1120;a++)for(int v=0;v<a;v++)if(!(A[a].mask&A[v].mask)){
 P x=join(a,v,r);int t=ty(rel(x,1-r));if(t==512||t==16||!legal(x))continue;G[a].push_back(v);G[v].push_back(a);}
 iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),g);
 stable_sort(order.begin(),order.end(),[&](int a,int v){return G[a].size()<G[v].size();});for(auto &u:G)shuffle(u.begin(),u.end(),g);
 for(int a:order)if(d[a]){vector<int>p(1120,-1),que{a};p[a]=a;int end=-1;
 for(unsigned i=0;i<que.size()&&end<0;i++){int u=que[i];for(int w:G[u])if(p[w]<0&&legal(join(u,w,r))){
 p[w]=u;if(d[w]){end=w;break;}que.push_back(w);}}
 if(end<0)continue;vector<P>tmp;bool ok=true;for(int u=end;u!=a;u=p[u]){P x=join(u,p[u],r);if(!legal(x)){ok=false;break;}add(x);tmp.push_back(x);}
 if(ok)d[a]=d[end]=0;else for(P x:tmp)del(x);}
 assert(d==demand(r));if(!accumulate(d.begin(),d.end(),0)){
 int n=0;for(P x:C)n+=ty(rel(x,r))==16;
 for(int phase:{0,1})for(int it=0;it<100000&&(phase?n%4!=3:n<631);it++){
 int a=g()%1120;if(G[a].size()<2)continue;int u=G[a][g()%G[a].size()],v=G[a][g()%G[a].size()];
 if(u==v||A[u].mask&A[v].mask)continue;P z=join(u,v,r);int t=ty(rel(z,1-r));if(t==16||t==512)continue;
 vector<P>tmp;for(P x:{join(a,u,r),z,join(a,v,r)}){if(!legal(x))break;add(x);tmp.push_back(x);}
 if(tmp.size()==3)n+=3;else for(P x:tmp)del(x);}return n%4==3;}
 int a=*find_if(order.begin(),order.end(),[&](int i){return d[i];});
 vector<P>old,inside,neu;for(P x:C)if(!coreC.count(x)&&ty(rel(x,r))==512&&!shell(ty(rel(x,1-r))))old.push_back(x);
 for(int e:A[a].ext){P s=ed(act(A[a].x,r),e);for(auto [i,j]:E){P x=sw(s,i,j);if(ty(rel(x,r))!=512||shell(ty(rel(x,1-r))))continue;
 if(C.count(x)&&!coreC.count(x))inside.push_back(x);else if(legal(x))neu.push_back(x);}}
 if(!neu.empty()&&!old.empty()){del(old[g()%old.size()]);add(neu[g()%neu.size()]);continue;}if(inside.empty())return false;
 del(inside[g()%inside.size()]);vector<int>v(16);iota(v.begin(),v.end(),0);for(;;){shuffle(v.begin(),v.end(),g);
 P x=act(cy({v[0],v[1],v[2],v[3],v[4]}),r);if(!shell(ty(rel(x,1-r)))&&legal(x)){add(x);break;}}}return false;}
 bool fours(){
 set<P>F=C;struct FR{P x;int r,m;};vector<FR>rs;vector<int>ord(120);iota(ord.begin(),ord.end(),0);
 for(P z:R)if(ty(z)==64){int m=0;for(int i=0;i<16;i++)if(im(z,i)!=i)m|=1<<i;for(int r:{0,1})rs.push_back({act(z,r),r,m});}
 for(int pass=0;pass<45;pass++){shuffle(rs.begin(),rs.end(),g);int miss=0,stuck=0;
 for(auto s:rs){if(H.get(s.x))continue;miss++;shuffle(ord.begin(),ord.end(),g);P best=0;int cost=4;vector<P>ev;
 for(int e:ord){if(em[e]&s.m)continue;P x=ed(s.x,e);int t=ty(rel(x,1-s.r));if(t==512||t==16)continue;
 vector<P>bad;bool ok=true;for(auto [i,j]:E){P y=H.get(sw(x,i,j));if(!y)continue;if(F.count(y)){ok=false;break;}
 if(find(bad.begin(),bad.end(),y)==bad.end())bad.push_back(y);if((int)bad.size()>=cost){ok=false;break;}}
 if(ok){best=x;cost=bad.size();ev=bad;if(!cost)break;}}
 if(best){for(P y:ev)del(y);add(best);}else stuck++;}
 if(!miss)break;if(stuck==miss)return false;}
 for(auto s:rs)if(!H.get(s.x))return false;
 // Tune the one-edge cuts projected to a full system of layer matchings.
 for(int r:{0,1}){vector<int>h(120);for(P x:C){P z=rel(x,r);int t=ty(z);if(t==65)h[outer(z)]++;
 if(t==512)for(int i=0;i<16;i++)if(im(z,i)!=i)h[eid[i][im(z,i)]]++;}
 for(int pass=0;pass<200;pass++){vector<P>v(C.begin(),C.end());shuffle(v.begin(),v.end(),g);bool walked=false;
 for(P x:v){if(!C.count(x)||F.count(x))continue;P z=rel(x,r);if(ty(z)!=65||shell(ty(rel(x,1-r))))continue;
 int e=outer(z);if(h[e]%3==1)continue;P s=ed(x,e),sr=ed(z,e);shuffle(ord.begin(),ord.end(),g);
 for(int f:ord){if(f==e)continue;auto [u,v]=E[f];if(im(sr,u)!=u||im(sr,v)!=v)continue;
 int gain=(h[e]%3==2)+(h[f]%3==0)-(h[f]%3==1);if(gain<1&&(gain<0||pass<2||walked||g()%50))continue;
 P y=ed(s,f);if(shell(ty(rel(y,1-r)))||!legal(y,x))continue;del(x);add(y);h[e]--;h[f]++;if(!gain)walked=true;break;}}
 if(all_of(h.begin(),h.end(),[](int h){return h%3==1;}))break;}
 if(any_of(h.begin(),h.end(),[](int h){return h%3!=1;}))return false;}return true;}
 void pad(int r){
 int n=0;for(P x:C)n+=ty(rel(x,r))==16;
 while(n+4<=2667){vector<vector<int>>G(1120);vector<vector<char>>adj(1120,vector<char>(1120));
 for(int a=0;a<1120;a++)for(int v=0;v<a;v++)if(!(A[a].mask&A[v].mask)){P x=join(a,v,r);
 if(!shell(ty(rel(x,1-r)))&&legal(x)){G[a].push_back(v);G[v].push_back(a);adj[a][v]=adj[v][a]=1;}}
 int start=n;for(int it=0;it<60000&&n-start<300&&n+4<=2667;it++){int a=g()%1120;if(G[a].size()<2)continue;
 int u=G[a][g()%G[a].size()],v=G[a][g()%G[a].size()];if(u==v)continue;int w=-1,off=g()%G[u].size();
 for(unsigned j=0;j<G[u].size();j++){int z=G[u][(off+j)%G[u].size()];if(z!=a&&adj[v][z]){w=z;break;}}if(w<0)continue;
 vector<P>tmp;for(P x:{join(a,u,r),join(u,w,r),join(w,v,r),join(v,a,r)}){if(!legal(x))break;add(x);tmp.push_back(x);}
 if(tmp.size()==4)n+=4;else for(P x:tmp)del(x);}
 if(n==start)break;}printf("root %d (3,3) columns %d/2667\n",r,n);}
 vector<int> freev(int a,int r){vector<int>v;P z=act(A[a].x,r);for(int e:A[a].ext)if(!H.get(ed(z,e)))v.push_back(e);return v;}
 // A distinct four-label support for every matched pair forbids the
 // within-layer double-transposition collision between different pairings
 // of the same four labels. Recheck all actual products before counting.
 bool matching(int a,int r,bool put,int &iso){
 vector<int>v=freev(a,r);if(v.empty())return true;assert(v.size()%2==0);
 P z=act(A[a].x,r);char adj[120][120]={};int deg[120]={};
 for(int e:v)for(int f:v)if(e<f&&!(em[e]&em[f])){P x=ed(ed(z,e),f);
 if(!shell(ty(rel(x,1-r)))&&legal(x)){adj[e][f]=adj[f][e]=1;deg[e]++;deg[f]++;}}
 for(int e:v)if(!deg[e]){iso++;return false;}
 for(int it=0;it<30;it++){vector<int>u=v;vector<P>M;set<int>supp;
 while(!u.empty()){int best=1000,e=-1;shuffle(u.begin(),u.end(),g);
 for(int h:u){int k=0;for(int f:u)if(adj[h][f]&&!supp.count(em[h]|em[f]))k++;if(k<best){best=k;e=h;}}
 if(!best)break;int f=-1;for(int t:u)if(adj[e][t]&&!supp.count(em[e]|em[t])){f=t;break;}
 supp.insert(em[e]|em[f]);M.push_back(ed(ed(z,e),f));u.erase(remove(u.begin(),u.end(),e),u.end());u.erase(remove(u.begin(),u.end(),f),u.end());}
 if(u.empty()){for(P x:M){assert(legal(x));add(x);}if(!put)for(P x:M)del(x);return true;}}return false;}
 Cut audit(int r){
 Cut h;for(P x:C){P z=rel(x,r);int t=ty(z);if(t!=65&&t!=10)continue;for(auto [i,j]:E){P s=sw(z,i,j);if(ty(s)!=3)continue;
 int M[3],n=0;for(int k=0;k<16;k++)if(im(s,k)>k&&im(s,im(s,k))==k)M[n++]=eid[k][im(s,k)];
 assert(n==3);h.faces++;for(int i=0;i<3;i++){h.h[M[i]]++;for(int j=0;j<i;j++)h.v.flip(ix[M[i]][M[j]]);}}}return h;}
 struct Cand{P x=0;int e=0,f=0;};
 Cand pick(int a,int r,int tries){
 P z=act(A[a].x,r);auto &opts=A[a].opts;
 for(int k=0;k<tries;k++){auto [e,f]=opts[g()%opts.size()];P x=ed(ed(z,e),f);
 if(!shell(ty(rel(x,1-r)))&&legal(x))return {x,e,f};}return {};}
 Bits sig(int a,Cand p){Bits v;v.flip(ix[p.e][p.f]);for(int d:A[a].d){v.flip(ix[d][p.e]);v.flip(ix[d][p.f]);}return v;}
 void cuts(int r){
 Cut init=audit(r);int faces=init.faces;using V=array<unsigned char,120>;array<V,120>bs{},bt{};vector<int>ids;
 vector<int>ord(1120);iota(ord.begin(),ord.end(),0);shuffle(ord.begin(),ord.end(),g);
 auto elim=[&](V&v,V&t){for(int j=0;j<120;j++)if(v[j]&&bs[j][j]){int m=3-v[j];
 for(int k=0;k<120;k++){v[k]=(v[k]+m*bs[j][k])%3;t[k]=(t[k]+m*bt[j][k])%3;}}};
 for(int a:ord){if(!pick(a,r,100).x)continue;V v{},t{};for(int d:A[a].d)v[d]=1;
 t[ids.size()]=1;elim(v,t);int j=0;while(j<120&&!v[j])j++;if(j==120)continue;
 if(v[j]==2)for(int k=0;k<120;k++){v[k]=2*v[k]%3;t[k]=2*t[k]%3;}bs[j]=v;bt[j]=t;ids.push_back(a);if(ids.size()==119)break;}
 V v{},t{};for(int j=0;j<120;j++)v[j]=init.h[j]%3;elim(v,t);
 if(any_of(v.begin(),v.end(),[](int k){return k!=0;})){puts("ternary span incomplete");return;}
 for(unsigned i=0;i<ids.size();i++)for(int k=0;k<t[i];k++){
 auto x=pick(ids[i],r,8000);if(!x.x){puts("ternary realization incomplete");return;}add(x.x);faces+=3;}
 while(faces%4){int a=g()%1120;vector<P>tmp;for(int k=0;k<3;k++){auto x=pick(a,r,100);if(!x.x)break;add(x.x);tmp.push_back(x.x);}
 if(tmp.size()==3)faces+=9;else for(P x:tmp)del(x);}
 auto seed=audit(r);assert(faces==seed.faces&&all_of(seed.h.begin(),seed.h.end(),[](int n){return n%3==0;}));
 Bits rhs=seed.v;vector<Bits>base(5460),proof(5460);vector<pair<P,P>>opts;vector<int>ind;
 auto red=[&](Bits &v,Bits &p){int j;while((j=v.top())>=0&&base[j].at(j)){v.add(base[j],j/64);p.add(proof[j]);}};
 bool solved=false;Bits ans;
 for(int it=0;it<43000&&opts.size()<7200;it++){
 int a=g()%1120;vector<Cand>L;
 for(int k=0;k<6;k++){auto x=pick(a,r,75);if(!x.x)break;add(x.x);L.push_back(x);}
 if(L.size()!=6){for(auto p:L)del(p.x);continue;}
 for(int k=0;k<6;k+=2){auto x=sig(a,L[k]),y=sig(a,L[k+1]);rhs.add(x);x.add(y);
 Bits w;red(x,w);int j=x.top();if(j>=0){w.flip(ind.size());base[j]=x;proof[j]=w;ind.push_back(opts.size());}
 opts.emplace_back(L[k].x,L[k+1].x);}
 if(opts.size()%12==0&&ind.size()>5000){Bits x=rhs,w;red(x,w);if(x.top()<0){ans=w;solved=true;break;}}}
 Bits rem=rhs;if(!solved)for(int j=5459;j>=0;j--)if(rem.at(j)&&base[j].at(j)){rem.add(base[j],j/64);ans.add(proof[j]);}
 vector<char>take(opts.size());for(unsigned k=0;k<ind.size();k++)if(ans.at(k))take[ind[k]]=1;
 for(unsigned k=0;k<opts.size();k++)del(take[k]?opts[k].first:opts[k].second);
 printf("root %d switches %zu rank %zu all j2 reached %d\n",r,opts.size(),ind.size(),solved);}
 bool run(){
 if(!core())return false;fives();if(!route(0)||!route(1)||!fours())return false;
 for(int r:{0,1})pad(r);
 vector<int>order(1120);iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),g);int taken[2]={},iso=0;
 for(int a:order){for(int r:{0,1})if(taken[r]<220&&!freev(a,r).empty())taken[r]+=matching(a,r,true,iso);
 if(taken[0]==220&&taken[1]==220)break;}
 printf("additional full layers fixed %d %d; seed centers %zu\n",taken[0],taken[1],C.size());
 for(int r:{0,1})cuts(r);
 for(int r:{0,1}){auto h=audit(r);int full=0,odd=0,total=0,nmatch=0,isolated=0,missing4=0;
 for(int a=0;a<1120;a++){int n=freev(a,r).size();full+=n==0;odd+=n%2;total+=n;nmatch+=matching(a,r,false,isolated);}
 for(P z:R)if(ty(z)==64)missing4+=!H.get(act(z,r));
 int proj[120]={};for(int a=0;a<1120;a++){int n=freev(a,r).size();for(int e:A[a].d)proj[e]+=n/2;}
 int p1=0;for(int i=0;i<120;i++)p1+=(h.h[i]+proj[i])%3!=0;
 printf("root %d full layers %d, certified individually matchable incl full %d/1120, isolated-vertex failures in private domains %d; odd %d uncovered32 %d missing4 %d\n",r,full,nmatch,isolated,odd,total,missing4);
 printf("root %d literal residual triples %d, all j0/j1/j2 defect counts %d/%td/%d; if all pairings completed projected residual %d and j1 defects %d\n",
 r,120120-h.faces,h.faces%4!=0,count_if(h.h.begin(),h.h.end(),[](int n){return n%3!=0;}),h.v.weight(),120120-h.faces-3*(total/2),p1);}
 for(auto &s:S)assert(H.get(s.x));for(P x:C)for(auto [i,j]:E)assert(H.get(sw(x,i,j))==x);
 assert(H.size==120*(int)C.size());printf("shared overlap %zu/%zu; verified %zu centers and %d distinct products\n",S.size(),S.size(),C.size(),H.size);return true;}
};
int main(){
 setbuf(stdout,nullptr);for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){int k=E.size();em[k]=(1<<i)|(1<<j);eid[i][j]=eid[j][i]=k;E.emplace_back(i,j);}
 int n=0;for(int e=0;e<120;e++)for(int f=0;f<e;f++)if(!(em[e]&em[f])){ix[e][f]=ix[f][e]=n++;B.push_back(ed(ed(I,e),f));}
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int k=j+1;k<16;k++)for(int rev:{0,1}){
 Tr t{rev?cy({i,k,j}):cy({i,j,k}),(1<<i)|(1<<j)|(1<<k),{eid[i][j],eid[i][k],eid[j][k]},{},{}};
 for(int e=0;e<120;e++)if(!(em[e]&t.mask)){t.ext.push_back(e);for(int f:t.ext)if(!(em[e]&em[f]))t.opts.emplace_back(e,f);}
 ai[t.x]=A.size();A.push_back(t);}
 for(auto &a:A)for(auto [i,j]:E)R.insert(sw(a.x,i,j));for(P x:B)for(auto [i,j]:E)R.insert(sw(x,i,j));
 for(int b:{0,1})for(int rep=0;rep<2;rep++){printf("BRANCH %d TRIAL %d\n",b,rep);Run s(b,17700+2*rep+b);if(s.run())break;}}
'''
with TemporaryDirectory() as d:
    p=Path(d)/"certificate.cpp"; p.write_text(src)
    exe=str(p.with_suffix(""))
    subprocess.run(["g++","-std=c++17","-O3",str(p),"-o",exe],check=True)
    subprocess.run([exe],cwd=d,timeout=277,check=True)
```
