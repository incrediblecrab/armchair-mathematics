```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# The switch witnesses below retain every matching edge and every GF(2)
# back-substitution coefficient. Distances are enforced within batches of
# layers spanning both roots. Audit collisions between batches separately.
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
#include <unordered_set>
#include <vector>
using namespace std;using P=uint64_t;
const P I=0xfedcba9876543210ULL;
int im(P x,int i){return (x>>(4*i))&15;}
P sw(P x,int i,int j){P a=im(x,i)^im(x,j);return x^(a<<(4*i))^(a<<(4*j));}
P mul(P x,P y){P z=0;for(int i=0;i<16;i++)z|=P(im(y,im(x,i)))<<(4*i);return z;}
P iv(P x){P z=0;for(int i=0;i<16;i++)z|=P(i)<<(4*im(x,i));return z;}
P cy(vector<int>a){P z=I;for(unsigned i=0;i<a.size();i++)z^=P(a[i]^a[(i+1)%a.size()])<<(4*a[i]);return z;}
int ty(P x){int vis=0,k=0;for(int i=0;i<16;i++)if(!(vis>>i&1)){int j=i,l=0;
do{vis|=1<<j;j=im(x,j);l++;}while(j!=i);if(l>5)return -1;if(l>1)k+=1<<(3*(l-2));}return k;}
int hd(P x,P y){P d=x^y;return __builtin_popcountll((d|(d>>1)|(d>>2)|(d>>3))&0x1111111111111111ULL);}
bool shell(int t){return t==512||t==65||t==16||t==10||t==4;}
vector<pair<int,int>> E;int em[120],eid[16][16],ix[120][120];
P ed(P x,int e){auto [i,j]=E[e];return sw(x,i,j);}
int outer(P x){for(int i=0;i<16;i++){int j=im(x,i);if(j>i&&im(x,j)==i)return eid[i][j];}return -1;}
struct Tr{P x;int mask;array<int,3>d;vector<int>ext;};
vector<Tr>A;vector<P>B;set<P>R;map<P,int> ai;
struct Hits{
 static const int N=1<<22;vector<P>K=vector<P>(N),V=vector<P>(N);int size=0;
 int home(P z){z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;return (z*0x94d049bb133111ebULL)>>42;}
 int pos(P x){int i=home(x);while(K[i]&&K[i]!=x)i=(i+1)&(N-1);return i;}
 P get(P x){return V[pos(x)];}
 void put(P x,P y){int i=pos(x);assert(!K[i]);K[i]=x;V[i]=y;size++;assert(size<N*0.84);}
 void erase(P x){int i=pos(x);assert(K[i]);int j=i;
 for(;;){j=(j+1)&(N-1);if(!K[j])break;int h=home(K[j]);if(((i-h)&(N-1))<((j-h)&(N-1))){K[i]=K[j];V[i]=V[j];i=j;}}
 K[i]=V[i]=0;size--;}
};
struct Bits{array<P,86>w{};void flip(int i){w[i/64]^=P(1)<<(i%64);}
 bool at(int i)const{return w[i/64]>>(i%64)&1;}int top()const{for(int j=85;j>=0;j--)if(w[j])return 64*j+63-__builtin_clzll(w[j]);return -1;}
 void add(const Bits&v,int hi=85){for(int j=0;j<=hi;j++)w[j]^=v.w[j];}
 int weight()const{int n=0;for(P x:w)n+=__builtin_popcountll(x);return n;}};
struct Basis{vector<Bits>bs=vector<Bits>(5460),proof=vector<Bits>(5460);int n=0;Bits rhs;
 void red(Bits&x,Bits&w){int i;while((i=x.top())>=0&&bs[i].at(i)){x.add(bs[i],i/64);w.add(proof[i]);}}
 bool insert(Bits x){Bits w;red(x,w);int i=x.top();if(i<0)return false;w.flip(n++);bs[i]=x;proof[i]=w;return true;}};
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
 if(holes.empty()&&!syn){solved=true;break;}
 int row=-1,k=-1;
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
 vector<int> demand(int r){
 vector<int>d(1120,1);for(P x:C){P z=rel(x,r);int t=ty(z);
 if(t==512)for(auto [i,j]:E){P y=sw(z,i,j);if(ty(y)==9)d[ai.at(ed(y,outer(y)))]^=1;}
 if(t==16)for(int i=0;i<16;i++){int j=im(z,i),k=im(z,j);if(j>i&&k>i&&im(z,k)==i)d[ai.at(cy({i,j,k}))]^=1;}}
 return d;}
 bool route(int r){
 for(int epoch=0;epoch<14;epoch++){
 auto d=demand(r);vector<vector<int>>G(1120);vector<int>order(1120);
 for(int a=0;a<1120;a++)for(int v=0;v<a;v++)if(!(A[a].mask&A[v].mask)){
 P x=join(a,v,r);int t=ty(rel(x,1-r));if(t==512||t==16||!legal(x))continue;
 G[a].push_back(v);G[v].push_back(a);}
 iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),g);
 stable_sort(order.begin(),order.end(),[&](int a,int v){return G[a].size()<G[v].size();});for(auto &u:G)shuffle(u.begin(),u.end(),g);
 for(int a:order)if(d[a]){
 vector<int>p(1120,-1),que{a};p[a]=a;int end=-1;
 for(unsigned i=0;i<que.size()&&end<0;i++){int u=que[i];for(int w:G[u])if(p[w]<0&&legal(join(u,w,r))){
 p[w]=u;if(d[w]){end=w;break;}que.push_back(w);}}
 if(end<0)continue;vector<P>tmp;bool ok=true;
 for(int u=end;u!=a;u=p[u]){P x=join(u,p[u],r);if(!legal(x)){ok=false;break;}add(x);tmp.push_back(x);}
 if(ok)d[a]=d[end]=0;else for(P x:tmp)del(x);}
 assert(d==demand(r));int bad=accumulate(d.begin(),d.end(),0);
 if(!bad){
 int n=0;for(P x:C)n+=ty(rel(x,r))==16;
 for(int it=0;it<100000&&n<630+(3-630%4+4)%4;it++){
 int a=g()%1120;if(G[a].size()<2)continue;int u=G[a][g()%G[a].size()],v=G[a][g()%G[a].size()];
 if(u==v||A[u].mask&A[v].mask)continue;P z=join(u,v,r);int t=ty(rel(z,1-r));if(t==16||t==512)continue;
 vector<P>tmp;for(P x:{join(a,u,r),z,join(a,v,r)}){if(!legal(x))break;add(x);tmp.push_back(x);}
 if(tmp.size()==3)n+=3;else for(P x:tmp)del(x);}
 for(int it=0;it<100000&&n%4!=3;it++){
 int a=g()%1120;if(G[a].size()<2)continue;int u=G[a][g()%G[a].size()],v=G[a][g()%G[a].size()];
 if(u==v||A[u].mask&A[v].mask)continue;P z=join(u,v,r);int t=ty(rel(z,1-r));if(t==16||t==512)continue;
 vector<P>tmp;for(P x:{join(a,u,r),z,join(a,v,r)}){if(!legal(x))break;add(x);tmp.push_back(x);}
 if(tmp.size()==3)n+=3;else for(P x:tmp)del(x);}
 printf("root %d routed after %d five exchanges; 33 count %d\n",r,epoch,n);return n%4==3;}
 int a=*find_if(order.begin(),order.end(),[&](int i){return d[i];});
 vector<P>old,inside,neu;for(P x:C)if(!coreC.count(x)&&ty(rel(x,r))==512&&!shell(ty(rel(x,1-r))))old.push_back(x);
 for(int e:A[a].ext){P s=ed(act(A[a].x,r),e);for(auto [i,j]:E){P x=sw(s,i,j);if(ty(rel(x,r))!=512||shell(ty(rel(x,1-r))))continue;
 if(C.count(x)&&!coreC.count(x))inside.push_back(x);else if(legal(x))neu.push_back(x);}}
 if(!neu.empty()&&!old.empty()){P y=old[g()%old.size()];del(y);add(neu[g()%neu.size()]);continue;}
 if(inside.empty())return false;
 P y=inside[g()%inside.size()];del(y);vector<int>v(16);iota(v.begin(),v.end(),0);
 for(;;){shuffle(v.begin(),v.end(),g);P x=act(cy({v[0],v[1],v[2],v[3],v[4]}),r);if(shell(ty(rel(x,1-r)))||!legal(x))continue;add(x);break;}}
 return false;}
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
 for(int r:{0,1}){vector<int>h(120);for(P x:C){P z=rel(x,r);int t=ty(z);if(t==65)h[outer(z)]++;
 if(t==512)for(int i=0;i<16;i++)if(im(z,i)!=i)h[eid[i][im(z,i)]]++;}
 for(int pass=0;pass<200;pass++){vector<P>v(C.begin(),C.end());shuffle(v.begin(),v.end(),g);bool walked=false;
 for(P x:v){if(!C.count(x)||F.count(x))continue;P z=rel(x,r);if(ty(z)!=65||shell(ty(rel(x,1-r))))continue;
 int e=outer(z);if(h[e]%3==1)continue;P s=ed(x,e),sr=ed(z,e);shuffle(ord.begin(),ord.end(),g);
 for(int f:ord){if(f==e)continue;auto [u,v]=E[f];if(im(sr,u)!=u||im(sr,v)!=v)continue;
 int gain=(h[e]%3==2)+(h[f]%3==0)-(h[f]%3==1);
 if(gain<1&&(gain<0||pass<2||walked||g()%50))continue;
 P y=ed(s,f);if(shell(ty(rel(y,1-r)))||!legal(y,x))continue;del(x);add(y);h[e]--;h[f]++;if(!gain)walked=true;break;}}
 if(all_of(h.begin(),h.end(),[](int h){return h%3==1;}))break;}
 if(any_of(h.begin(),h.end(),[](int h){return h%3!=1;}))return false;}
 for(auto s:rs)assert(H.get(s.x));for(auto &s:S)assert(H.get(s.x));return true;}
 struct Entry{P x;int batch;};
 struct Alt{int i,j;P u,v;};
 void test(){
 Basis lin[2];vector<Entry>newc;vector<Alt>alts[2];unordered_set<P>reserved;
 reserved.reserve(800000);int batch=0,inbatch=0,rest[2]={},pdegree[2]={},resid[2]={};
 for(int r:{0,1}){
 int h1[120]={},faces=0;
 for(P x:C){P z=rel(x,r);int t=ty(z);if(t!=65&&t!=10)continue;
 for(auto [i,j]:E){P s=sw(z,i,j);if(ty(s)!=3)continue;
 vector<int>m;for(int k=0;k<16;k++)if(im(s,k)>k&&im(s,im(s,k))==k)m.push_back(eid[k][im(s,k)]);
 faces++;for(int e:m){h1[e]++;for(int f:m)if(e<f)lin[r].rhs.flip(ix[e][f]);}}}
 for(auto &a:A){vector<int>v;for(int e:a.ext)if(!H.get(ed(act(a.x,r),e)))v.push_back(e);
 assert(v.size()%2==0);rest[r]+=v.size();
 for(int d:a.d){h1[d]+=v.size()/2;for(int e:v)lin[r].rhs.flip(ix[d][e]);}}
 resid[r]=120120-faces-3*(rest[r]/2);assert(resid[r]%4==0);
 for(int h:h1)assert(h%3==0);}
 vector<int>order(1120);iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),g);
 for(int a:order)for(int r:{0,1}){
 P z=act(A[a].x,r);vector<int>v;for(int e:A[a].ext)if(!H.get(ed(z,e)))v.push_back(e);
 if(v.empty())continue;
 vector<pair<int,int>>opt;for(int e:v)for(int f:v)if(e<f&&!(em[e]&em[f])){
 P x=ed(ed(z,e),f);if(!shell(ty(rel(x,1-r)))&&legal(x))opt.emplace_back(e,f);}
 vector<pair<int,int>>M;bool ok=false;
 for(int reset=0;reset<2&&!ok;reset++){
 if(reset||inbatch==96){reserved.clear();batch++;inbatch=0;}
 bool adj[120][120]={};vector<int>G[120];
 for(auto [e,f]:opt){P x=ed(ed(z,e),f);bool free=true;
 if(!reserved.empty())for(auto [i,j]:E)if(reserved.count(sw(x,i,j))){free=false;break;}
 if(free){G[e].push_back(f);G[f].push_back(e);adj[e][f]=adj[f][e]=1;}}
 for(int it=0;it<120&&!ok;it++){
 M.clear();vector<int>free=v;set<int>supp;
 while(!free.empty()){
 int n=1000,e=-1;shuffle(free.begin(),free.end(),g);
 for(int h:free){int k=0;for(int f:free)k+=adj[h][f]&&!supp.count(em[h]|em[f]);if(k<n){n=k;e=h;}}
 if(!n)break;int f=-1;for(int t:free)if(adj[e][t]&&!supp.count(em[e]|em[t])){f=t;break;}
 M.emplace_back(e,f);supp.insert(em[e]|em[f]);free.erase(remove(free.begin(),free.end(),e),free.end());free.erase(remove(free.begin(),free.end(),f),free.end());}
 ok=2*M.size()==v.size();}
 if(!ok)continue;
 vector<char>used(M.size());set<int>supp;int offset=newc.size();
 for(auto [e,f]:M){lin[r].rhs.flip(ix[e][f]);supp.insert(em[e]|em[f]);newc.push_back({ed(ed(z,e),f),batch});}
 vector<array<int,4>>opts;
 for(int i=0;i<(int)M.size();i++)for(int j=0;j<i;j++){
 auto [a,b]=M[i];auto [c,d]=M[j];for(int h=0;h<2;h++){if(adj[a][c]&&adj[b][d])opts.push_back({i,j,c,d});swap(c,d);}}
 shuffle(opts.begin(),opts.end(),g);vector<P>extra;
 for(auto [i,j,c,d]:opts){if(used[i]||used[j])continue;auto [a,b]=M[i];auto [e,f]=M[j];
 int su=em[a]|em[c],sv=em[b]|em[d];if(su==sv||supp.count(su)||supp.count(sv))continue;
 Bits col;for(int k:{ix[a][b],ix[e][f],ix[a][c],ix[b][d]})col.flip(k);
 if(!lin[r].insert(col))continue;P u=ed(ed(z,a),c),v=ed(ed(z,b),d);
 alts[r].push_back({offset+i,offset+j,u,v});extra.push_back(u);extra.push_back(v);
 used[i]=used[j]=1;supp.insert(su);supp.insert(sv);}
 for(int i=offset;i<(int)newc.size();i++)extra.push_back(newc[i].x);
 for(P x:extra)for(auto [i,j]:E)reserved.insert(sw(x,i,j));inbatch++;}
 if(!ok){printf("no rainbow matching found at root %d layer %d size %zu\n",r,a,v.size());return;}}
 for(int r:{0,1}){Bits z=lin[r].rhs,w;lin[r].red(z,w);
 printf("root %d matched rows %d projected residual %d independent switches %d remainder %d used %d\n",
 r,rest[r],resid[r],lin[r].n,z.weight(),w.weight());
 for(int i=0;i<lin[r].n;i++)if(w.at(i)){auto s=alts[r][i];newc[s.i].x=s.u;newc[s.j].x=s.v;}}
 sort(newc.begin(),newc.end(),[](auto a,auto b){return a.batch<b.batch;});
 vector<P>hits;int last=-1;reserved.clear();set<P>cc=C;
 for(auto c:newc){if(last!=c.batch){reserved.clear();last=c.batch;}assert(cc.insert(c.x).second);
 for(auto [i,j]:E){P s=sw(c.x,i,j);assert(!H.get(s)&&reserved.insert(s).second);hits.push_back(s);}}
 int bad[2][4]={};long dup=0;sort(hits.begin(),hits.end());
 for(size_t i=0;i<hits.size();){size_t j=i+1;while(j<hits.size()&&hits[j]==hits[i])j++;
 if(j>i){dup+=j-i-1;for(int r:{0,1}){int t=ty(rel(hits[i],r));bad[r][t==3?0:t==9?1:t==64?2:3]++;}}i=j;}
 for(int r:{0,1}){int h1[120]={},h2[5460]={},nf=0;
 for(P x:cc){P z=rel(x,r);int t=ty(z);if(t!=65&&t!=10)continue;
 for(auto [i,j]:E){P s=sw(z,i,j);if(ty(s)!=3)continue;vector<int>m;
 for(int k=0;k<16;k++)if(im(s,k)>k&&im(s,im(s,k))==k)m.push_back(eid[k][im(s,k)]);
 nf++;for(int e:m){h1[e]++;for(int f:m)if(e<f)h2[ix[e][f]]++;}}}
 printf("root %d directly audited cut defects with multiplicity %d %td %td; repeated rows (222,32,4,other) %d %d %d %d\n",
 r,nf%4!=0,count_if(h1,h1+120,[](int k){return k%3!=0;}),count_if(h2,h2+5460,[](int k){return k%2!=0;}),
 bad[r][0],bad[r][1],bad[r][2],bad[r][3]);}
 printf("seed %zu centers with %d distinct te, %zu further centers in %d internally compatible batches; global excess product multiplicity %ld\n",
 C.size(),H.size,newc.size(),batch+1,dup);}
 bool run(){if(!core())return false;fives();if(!route(0)||!route(1)||!fours())return false;
 assert(H.size==120*(int)C.size());test();return true;}
};
int main(){
 setbuf(stdout,nullptr);for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){int k=E.size();em[k]=(1<<i)|(1<<j);eid[i][j]=eid[j][i]=k;E.emplace_back(i,j);}
 int n=0;for(int e=0;e<120;e++)for(int f=0;f<e;f++)if(!(em[e]&em[f])){ix[e][f]=ix[f][e]=n++;B.push_back(ed(ed(I,e),f));}
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int k=j+1;k<16;k++)for(int rev:{0,1}){
 Tr t{rev?cy({i,k,j}):cy({i,j,k}),(1<<i)|(1<<j)|(1<<k),{eid[i][j],eid[i][k],eid[j][k]},{}};
 for(int e=0;e<120;e++)if(!(em[e]&t.mask))t.ext.push_back(e);ai[t.x]=A.size();A.push_back(t);}
 for(auto &a:A)for(auto [i,j]:E)R.insert(sw(a.x,i,j));for(P x:B)for(auto [i,j]:E)R.insert(sw(x,i,j));
 for(int b:{0,1})for(int rep=0;rep<4;rep++){printf("BRANCH %d trial %d\n",b,rep);Run s(b,17700+2*rep+b);if(s.run())break;}}
'''
with TemporaryDirectory() as d:
    p=Path(d)/"batch.cpp"; p.write_text(src)
    exe=str(p.with_suffix(""))
    subprocess.run(["g++","-std=c++17","-O3",str(p),"-o",exe],check=True)
    subprocess.run([exe],cwd=d,timeout=277,check=True)
```
