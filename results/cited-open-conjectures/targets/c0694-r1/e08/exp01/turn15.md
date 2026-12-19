```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Each Boolean switch chooses between two (3,2,2) centers in the SAME
# oriented triangle layer. The two choices have identical j=0 and j=1
# residues. Reserve both entire transposition balls, so any subset of the
# switches recovered by GF(2) elimination is a genuine distance-five packing.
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
vector<pair<int,int>> E;int em[120],eid[16][16],pix[120][120];
P edge(P x,int e){auto [i,j]=E[e];return sw(x,i,j);}
struct Tr{P x;int mask;array<int,3>d;vector<pair<int,int>> opts;};
vector<Tr>A;vector<P>B;unordered_set<P>R;
struct Hits{
 static const int N=1<<23;vector<P>K=vector<P>(N);vector<int>V=vector<int>(N);int size=0;
 int home(P z){z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;return (z*0x94d049bb133111ebULL)>>(64-23);}
 int pos(P x){int i=home(x);while(K[i]&&K[i]!=x)i=(i+1)&(N-1);return i;}
 int get(P x){return V[pos(x)];}
 void put(P x,int y){int i=pos(x);assert(!K[i]);K[i]=x;V[i]=y;size++;assert(size<N*0.84);}
 void erase(P x){int i=pos(x);assert(K[i]);int j=i;
 for(;;){j=(j+1)&(N-1);if(!K[j])break;int h=home(K[j]);if(((i-h)&(N-1))<((j-h)&(N-1))){K[i]=K[j];V[i]=V[j];i=j;}}
 K[i]=0;V[i]=0;size--;}
};
struct Bits{
 array<P,86>w{};
 void flip(int i){w[i/64]^=P(1)<<(i%64);}
 bool test(int i)const{return (w[i/64]>>(i%64))&1;}
 int top()const{for(int j=85;j>=0;j--)if(w[j])return 64*j+63-__builtin_clzll(w[j]);return -1;}
 int weight()const{int n=0;for(P x:w)n+=__builtin_popcountll(x);return n;}
 void add(const Bits&v,int end=85){for(int j=0;j<=end;j++)w[j]^=v.w[j];}
};
struct Cut{int faces=0;array<int,120>h{};Bits v;};
struct Candidate{P x=0;int e=0,f=0;};
struct Col{P x;vector<int>rows;unsigned mask=0;bool sel=false,pure=false;};
struct Row{P x;vector<int>nb;int own=0,w=1;bool must=false;unsigned mask[2]={};};
struct Run{
 int b;P q,qi;mt19937 g;vector<Row>S;vector<Col>C{{0,{}}};Hits H;unordered_map<P,int>rid,cid;unsigned syn=0;
 vector<vector<int>> cutcols;vector<int>stamp;int tick=0;
 Run(int b,P p):b(b),q(p),qi(iv(p)),g(17500+b){}
 P rel(P x,int r){return r?mul(x,qi):x;}P act(P x,int r){return r?mul(x,q):x;}
 int reg(P x){auto [it,f]=cid.emplace(x,C.size());if(f)C.push_back({x,{}});return it->second;}
 void add(int v){auto &c=C[v];assert(!c.sel);c.sel=true;syn^=c.mask;for(int i:c.rows){assert(!S[i].own);S[i].own=v;}
 for(auto [i,j]:E)H.put(sw(c.x,i,j),v);}
 void del(int v){auto &c=C[v];assert(c.sel&&c.x!=I&&c.x!=q);c.sel=false;syn^=c.mask;
 for(int i:c.rows){assert(S[i].own==v);S[i].own=0;}for(auto [i,j]:E)H.erase(sw(c.x,i,j));}
 bool legal(P x){for(auto [i,j]:E)if(H.get(sw(x,i,j)))return false;return true;}
 vector<int> selected(){vector<int>v;for(int i=1;i<(int)C.size();i++)if(C[i].sel)v.push_back(i);return v;}
 bool core(){
 vector<P> rr;for(P s:R)if(R.count(mul(s,qi)))rr.push_back(s);sort(rr.begin(),rr.end());
 for(P s:rr){rid[s]=S.size();S.push_back({s,{},0,1,ty(s)!=3||ty(mul(s,qi))!=3});}
 for(int r:{0,1})for(P z:B){P y=act(z,r);int t=ty(rel(y,1-r));if(t!=8&&t!=2)continue;
 int k=cutcols.size();cutcols.emplace_back();for(auto [i,j]:E)if(im(z,i)==i&&im(z,j)==j)S[rid.at(sw(y,i,j))].mask[r]|=1u<<k;}
 for(int i=0;i<(int)S.size();i++)for(auto [u,v]:E){P x=sw(S[i].x,u,v);
 if(x!=I&&x!=q&&(hd(x,I)<5||hd(x,q)<5))continue;int j=reg(x);C[j].rows.push_back(i);S[i].nb.push_back(j);}
 for(int j=1;j<(int)C.size();j++){auto &c=C[j];int t[]={ty(c.x),ty(mul(c.x,qi))};c.pure=t[0]==4&&t[1]==4;
 for(int i:c.rows)for(int r:{0,1})if(t[r]==65||t[r]==10)c.mask^=S[i].mask[r];
 for(unsigned m=c.mask;m;m&=m-1)cutcols[__builtin_ctz(m)].push_back(j);}
 stamp.resize(C.size());add(cid.at(I));add(cid.at(q));
 for(int stage:{0,1}){bool solved=false;
 for(int it=0;it<90000;it++){vector<int>holes;
 for(int i=0;i<(int)S.size();i++)if(!S[i].own&&(stage||S[i].must))holes.push_back(i);
 if(holes.empty()&&!syn){solved=true;printf("core stage %d completed at %d\n",stage,it);break;}
 int row=-1,cut=-1;if(!holes.empty()&&(!syn||g()%10)){row=holes[g()%holes.size()];if(g()%8==0&&S[row].w<40)S[row].w++;}
 else {vector<int>ks;for(unsigned m=syn;m;m&=m-1)ks.push_back(__builtin_ctz(m));cut=ks[g()%ks.size()];}
 auto &vv=row>=0?S[row].nb:cutcols[cut];int off=g()%vv.size(),winner=0;long bs=-1000000;vector<int>ev;
 for(int k=0;k<min((int)vv.size(),150);k++){int v=vv[(off+k)%vv.size()];auto &c=C[v];if(c.sel||(!stage&&c.pure))continue;
 int score=0;unsigned m=syn^c.mask;vector<int>bad;++tick;
 for(int i:c.rows)if(stage||S[i].must)score+=S[i].w;
 for(auto [i,j]:E){int w=H.get(sw(c.x,i,j));if(!w||stamp[w]==tick)continue;bad.push_back(w);stamp[w]=tick;m^=C[w].mask;
 for(int i:C[w].rows)if(stage||S[i].must)score-=S[i].w;}
 score+=3*(__builtin_popcount(syn)-__builtin_popcount(m));
 long z=32L*score+int(g()%70)-int(bad.size());if(z>bs){bs=z;winner=v;ev=move(bad);}}
 if(winner){for(int w:ev)del(w);add(winner);}}
 if(!solved)return false;}return true;}
 bool four(){
 int n[2]={};for(int v:selected())for(int r:{0,1})n[r]+=ty(rel(C[v].x,r))==512;
 vector<int>L(16);iota(L.begin(),L.end(),0);
 for(int k=0;k<300000&&(n[0]<910||n[1]<910);k++){
 int r=n[0]>=910?1:n[1]>=910?0:k%2;shuffle(L.begin(),L.end(),g);P x=act(cy({L[0],L[1],L[2],L[3],L[4]}),r);
 int t=ty(rel(x,1-r))==512;if(n[1-r]+t>910||!legal(x))continue;add(reg(x));n[r]++;n[1-r]+=t;}
 assert(n[0]==910&&n[1]==910);auto base=selected();set<int> frozen(base.begin(),base.end());
 struct F{P x;int r,m;};vector<F> rows;
 for(P x:R)if(ty(x)==64){int m=0;for(int i=0;i<16;i++)if(im(x,i)!=i)m|=1<<i;
 for(int r:{0,1})rows.push_back({act(x,r),r,m});}
 vector<int>ord(120);iota(ord.begin(),ord.end(),0);
 for(int pass=0;pass<70;pass++){shuffle(rows.begin(),rows.end(),g);int miss=0,stuck=0;
 for(auto s:rows){if(H.get(s.x))continue;miss++;shuffle(ord.begin(),ord.end(),g);P best=0;int cost=4;vector<int>ev;
 for(int e:ord){if(em[e]&s.m)continue;P x=edge(s.x,e);if(ty(rel(x,1-s.r))==512)continue;vector<int>bad;bool ok=true;
 for(auto [u,v]:E){int y=H.get(sw(x,u,v));if(!y)continue;if(frozen.count(y)){ok=false;break;}
 if(find(bad.begin(),bad.end(),y)==bad.end())bad.push_back(y);if((int)bad.size()>=cost){ok=false;break;}}
 if(ok){best=x;cost=bad.size();ev=bad;if(!cost)break;}}
 if(best){for(int y:ev)del(y);add(reg(best));}else stuck++;}
 if(!miss)return true;if(stuck==miss)break;}return false;}
 Cut audit(int r){
 Cut h;for(int v:selected()){P z=rel(C[v].x,r);int t=ty(z);if(t!=65&&t!=10)continue;
 for(auto [i,j]:E){P s=sw(z,i,j);if(ty(s)!=3)continue;
 int M[3],n=0;for(int u=0;u<16;u++){int v=im(s,u);if(v>u&&im(s,v)==u)M[n++]=eid[u][v];}
 assert(n==3);h.faces++;for(int i=0;i<3;i++){h.h[M[i]]++;for(int j=0;j<i;j++)h.v.flip(pix[M[i]][M[j]]);}}}
 return h;}
 bool privateOK(P x,int r){int t=ty(rel(x,1-r));return t!=65&&t!=10&&t!=512&&t!=16&&t!=4;}
 Candidate pick(int a,int r,int tries=160){
 auto &T=A[a];P z=act(T.x,r);
 for(int k=0;k<tries;k++){auto [e,f]=T.opts[g()%T.opts.size()];P x=edge(edge(z,e),f);
 if(privateOK(x,r)&&legal(x))return {x,e,f};}return {};}
 Bits sig(int a,Candidate x){Bits v;v.flip(pix[x.e][x.f]);for(int d:A[a].d){v.flip(pix[d][x.e]);v.flip(pix[d][x.f]);}return v;}
 void repair(int r){
 Cut init=audit(r);int faces=init.faces;
 // Exact ternary solve for triangle loads. Retain the combinations so
 // solutions become actual columns, rather than fractional adjustments.
 using V=array<unsigned char,120>;array<V,120>bs{},bt{};vector<int>ids;
 vector<int> ord(1120);iota(ord.begin(),ord.end(),0);shuffle(ord.begin(),ord.end(),g);
 auto elim=[&](V&v,V&t){for(int j=0;j<120;j++)if(v[j]&&bs[j][j]){
 int m=3-v[j];for(int k=0;k<120;k++){v[k]=(v[k]+m*bs[j][k])%3;t[k]=(t[k]+m*bt[j][k])%3;}}};
 for(int a:ord){if(!pick(a,r,100).x)continue;V v{},t{};for(int d:A[a].d)v[d]=1;
 t[ids.size()]=1;elim(v,t);int j=0;while(j<120&&!v[j])j++;if(j==120)continue;
 if(v[j]==2)for(int k=0;k<120;k++){v[k]=2*v[k]%3;t[k]=2*t[k]%3;}
 bs[j]=v;bt[j]=t;ids.push_back(a);if(ids.size()==119)break;}
 V v{},t{};for(int j=0;j<120;j++)v[j]=init.h[j]%3;elim(v,t);
 if(any_of(v.begin(),v.end(),[](int k){return k!=0;})){puts("ternary span incomplete");return;}
 for(unsigned i=0;i<ids.size();i++)for(int k=0;k<t[i];k++){
 auto x=pick(ids[i],r,3000);if(!x.x){puts("ternary realization incomplete");return;}add(reg(x.x));faces+=3;}
 while(faces%4){int a=g()%1120;vector<int>tmp;
 for(int k=0;k<3;k++){auto x=pick(a,r);if(!x.x)break;int v=reg(x.x);add(v);tmp.push_back(v);}
 if(tmp.size()==3)faces+=9;else for(int v:tmp)del(v);}
 auto seed=audit(r);assert(seed.faces==faces&&all_of(seed.h.begin(),seed.h.end(),[](int n){return n%3==0;}));
 Bits rhs=seed.v;vector<Bits>base(5460),proof(5460);vector<int>ind;
 vector<pair<int,int>> opts;int n=0,rank=0;Bits answer;bool solved=false;
 auto reduce=[&](Bits &v,Bits &p){int j;while((j=v.top())>=0&&base[j].test(j)){v.add(base[j],j/64);p.add(proof[j]);}};
 for(int attempt=0;attempt<400000&&n<8400;attempt++){
 int a=g()%1120;vector<Candidate> group;vector<int> pool;
 for(int k=0;k<6;k++){auto x=pick(a,r,70);if(!x.x)break;int v=reg(x.x);add(v);pool.push_back(v);group.push_back(x);}
 if(group.size()<6){for(int v:pool)del(v);continue;}
 for(int k=0;k<6;k+=2){auto x=sig(a,group[k]),y=sig(a,group[k+1]);rhs.add(x);x.add(y);
 opts.emplace_back(pool[k],pool[k+1]);Bits w;reduce(x,w);int j=x.top();
 if(j>=0){w.flip(rank);base[j]=x;proof[j]=w;ind.push_back(n);rank++;}n++;}
 if(n%12==0&&(rank>=5200||n==8400)){
 Bits z=rhs,w;reduce(z,w);if(z.top()<0){solved=true;answer=w;break;}}
 }
 vector<char> use(n);if(solved)for(int k=0;k<rank;k++)if(answer.test(k))use[ind[k]]=1;
 for(int k=0;k<n;k++)del(use[k]?opts[k].first:opts[k].second);
 auto chk=audit(r);printf("root %d actual binary switches %d rank %d span contains target %d; selected alternates %d; faces %d, literal cut defects %d,%td,%d\n",
 r,n,rank,solved,count(use.begin(),use.end(),1),chk.faces,chk.faces%4!=0,count_if(chk.h.begin(),chk.h.end(),[](int n){return n%3!=0;}),chk.v.weight());
 if(solved)assert(chk.faces%4==0&&chk.v.weight()==0&&all_of(chk.h.begin(),chk.h.end(),[](int n){return n%3==0;}));}
 void run(){if(!core()){puts("overlap search incomplete");return;}
 bool complete=four();printf("full four-cycle covers before repair %d, seed centers %zu\n",complete,selected().size());
 for(int r:{0,1})repair(r);
 for(int r:{0,1}){int full=0,odd=0,missing=0,four=0;
 for(auto a:A){int m=0;for(int e=0;e<120;e++)if(!(a.mask&em[e]))m+=!H.get(edge(act(a.x,r),e));full+=!m;odd+=m%2;missing+=m;}
 for(P z:R)if(ty(z)==64)four+=!!H.get(act(z,r));
 auto h=audit(r);printf("final root %d four rows %d/10920 full layers %d odd layers %d uncovered (3,2) rows %d; residual triples %d, bad edge/pair cuts %td/%d\n",
 r,four,full,odd,missing,120120-h.faces,count_if(h.h.begin(),h.h.end(),[](int n){return n%3!=0;}),h.v.weight());}
 for(auto s:S)assert(H.get(s.x));auto z=selected();for(int k:z)for(auto [i,j]:E)assert(H.get(sw(C[k].x,i,j))==k);
 assert(H.size==120*(int)z.size());printf("shared rows %zu/%zu, actual centers %zu distinct te %d\n",S.size(),S.size(),z.size(),H.size);}
};
int main(){setbuf(stdout,nullptr);for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){
 int k=E.size();em[k]=(1<<i)|(1<<j);eid[i][j]=eid[j][i]=k;E.emplace_back(i,j);}
 int n=0;for(int e=0;e<120;e++)for(int f=0;f<e;f++)if(!(em[e]&em[f])){pix[e][f]=pix[f][e]=n++;B.push_back(edge(edge(I,e),f));}assert(n==5460);
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int k=j+1;k<16;k++)for(int rev:{0,1}){
 Tr t{rev?cy({i,k,j}):cy({i,j,k}),(1<<i)|(1<<j)|(1<<k),{eid[i][j],eid[i][k],eid[j][k]},{}};
 for(int e=0;e<120;e++)for(int f=0;f<e;f++)if(!((em[e]|em[f])&t.mask)&&!(em[e]&em[f]))t.opts.emplace_back(e,f);
 A.push_back(move(t));}
 for(auto t:A)for(auto [i,j]:E)R.insert(sw(t.x,i,j));for(P x:B)for(auto [i,j]:E)R.insert(sw(x,i,j));assert(R.size()==218520);
 for(int b:{0,1}){printf("BRANCH %d\n",b);Run s(b,b?sw(cy({0,1,2,3}),4,5):cy({0,1,2,3,4}));s.run();}}
'''
with TemporaryDirectory() as d:
    p=Path(d)/"switch.cpp"
    p.write_text(src)
    exe=str(p.with_suffix(""))
    subprocess.run(["g++","-std=c++17","-O3",str(p),"-o",exe],check=True)
    subprocess.run([exe],check=True,timeout=277)
```
