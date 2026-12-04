```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <random>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std; using P=uint64_t;
const P I=0xfedcba9876543210ULL;
int im(P x,int i){return (x>>(4*i))&15;}
P sw(P x,int i,int j){P a=im(x,i)^im(x,j);return x^(a<<(4*i))^(a<<(4*j));}
P mul(P x,P y){P z=0;for(int i=0;i<16;i++)z|=P(im(y,im(x,i)))<<(4*i);return z;}
P iv(P x){P z=0;for(int i=0;i<16;i++)z|=P(i)<<(4*im(x,i));return z;}
P cy(vector<int>a){P z=I;for(unsigned i=0;i<a.size();i++)z^=P(a[i]^a[(i+1)%a.size()])<<(4*a[i]);return z;}
int ty(P x){int vis=0,k=0;for(int i=0;i<16;i++)if(!(vis>>i&1)){int j=i,l=0;
do{vis|=1<<j;j=im(x,j);l++;}while(j!=i);if(l>5)return -1;if(l>1)k+=1<<(3*(l-2));}return k;}
int hd(P x,P y){P d=x^y;return __builtin_popcountll((d|(d>>1)|(d>>2)|(d>>3))&0x1111111111111111ULL);}
vector<pair<int,int>> E;vector<P>A,B;unordered_set<P>R;
struct Hits{
 static const int N=1<<19;vector<P>K=vector<P>(N);vector<int>V=vector<int>(N);
 int home(P z){z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;return (z*0x94d049bb133111ebULL)>>(64-19);}
 int pos(P x){int i=home(x);while(K[i]&&K[i]!=x)i=(i+1)&(N-1);return i;}
 int get(P x){return V[pos(x)];}
 void put(P x,int y){int i=pos(x);assert(!K[i]);K[i]=x;V[i]=y;}
 void erase(P x){int i=pos(x);assert(K[i]);int j=i;
 for(;;){j=(j+1)&(N-1);if(!K[j])break;int h=home(K[j]);if(((i-h)&(N-1))<((j-h)&(N-1))){K[i]=K[j];V[i]=V[j];i=j;}}
 K[i]=0;V[i]=0;}
};
struct Col{P x;int t[2];vector<int>h;unsigned mask=0;bool sel=false;};
struct Row{P x;int t[2];vector<int>nb;unsigned mask[2]={};bool must=false;int w=1;};
using Clock=chrono::steady_clock;
struct Run{
 int b;P q,qi;mt19937 g;vector<Row>rows;vector<Col>cols;Hits H;unordered_map<P,int>rid,cid;
 vector<vector<int>> cutrows,cutcols;vector<int>own,stamp;int tick=0,nsel=0;unsigned syndrome=0;
 Run(int b,P p):b(b),q(p),qi(iv(p)),g(17400+b){cols.push_back({});}
 P rel(P x,int r){return r?mul(x,qi):x;}P act(P x,int r){return r?mul(x,q):x;}
 void init(){
 vector<P> rr;for(P s:R)if(R.count(mul(s,qi)))rr.push_back(s);sort(rr.begin(),rr.end());
 for(P s:rr){int a=ty(s),c=ty(mul(s,qi));rid[s]=rows.size();rows.push_back({s,{a,c},{},{0,0},a!=3||c!=3,1});}
 for(int r:{0,1})for(P z:B){P y=act(z,r);int t=ty(rel(y,1-r));if(t!=8&&t!=2)continue;
 int k=cutrows.size();cutrows.emplace_back();
 for(auto [i,j]:E)if(im(z,i)==i&&im(z,j)==j){int a=rid.at(sw(y,i,j));assert(rows[a].t[r]==3);
 cutrows.back().push_back(a);rows[a].mask[r]|=1u<<k;}assert(cutrows.back().size()==66);}
 assert(cutrows.size()<32);cutcols.resize(cutrows.size());
 for(int i=0;i<(int)rows.size();i++)for(auto [a,b]:E){
 P x=sw(rows[i].x,a,b);
 if(x!=I&&x!=q&&(hd(x,I)<5||hd(x,q)<5))continue;
 auto [it,ins]=cid.emplace(x,cols.size());if(ins)cols.push_back({x,{ty(x),ty(mul(x,qi))},{}});
 int v=it->second;cols[v].h.push_back(i);rows[i].nb.push_back(v);}
 for(int v=1;v<(int)cols.size();v++){auto &c=cols[v];
 for(int i:c.h)for(int r:{0,1})if(c.t[r]==65||c.t[r]==10)c.mask^=rows[i].mask[r];
 for(unsigned m=c.mask;m;m&=m-1)cutcols[__builtin_ctz(m)].push_back(v);}
 own.resize(rows.size());stamp.resize(cols.size());add(cid.at(I));add(cid.at(q));
 printf("rows %zu columns %zu closed pair cuts %zu\n",rows.size(),cols.size()-1,cutrows.size());}
 void add(int v){auto &c=cols[v];assert(!c.sel);c.sel=true;nsel++;syndrome^=c.mask;
 for(int i:c.h){assert(!own[i]);own[i]=v;}for(auto [i,j]:E)H.put(sw(c.x,i,j),v);}
 void del(int v){auto &c=cols[v];assert(c.sel&&c.x!=I&&c.x!=q);c.sel=false;nsel--;syndrome^=c.mask;
 for(int i:c.h){assert(own[i]==v);own[i]=0;}for(auto [i,j]:E)H.erase(sw(c.x,i,j));}
 bool pure(int v){return cols[v].t[0]==4&&cols[v].t[1]==4;}
 vector<int>snapshot(){vector<int>z;for(int v=1;v<(int)cols.size();v++)if(cols[v].sel)z.push_back(v);return z;}
 void restore(const vector<int>&z){for(int v:snapshot())if(cols[v].x!=I&&cols[v].x!=q)del(v);
 for(int v:z)if(!cols[v].sel)add(v);}
 int search(int stage,double budget){
 auto start=Clock::now();int best=1000000,stale=0;vector<int>bestC=snapshot(),holes;
 for(int it=0;;it++){
 holes.clear();for(int i=0;i<(int)rows.size();i++)if(!own[i]&&(stage||rows[i].must))holes.push_back(i);
 int err=holes.size()+(stage?0:__builtin_popcount(syndrome));
 if(err<best){best=err;bestC=snapshot();stale=0;
 if(best==0||best==1||it==0)printf("stage %d iter %d missing %zu parity %d selected %d\n",stage,it,holes.size(),__builtin_popcount(syndrome),nsel);}
 if(!err||chrono::duration<double>(Clock::now()-start).count()>budget)break;
 if(++stale%1600==0){restore(bestC);
 for(int k=0;k<8;k++){int v=bestC[g()%bestC.size()];if(cols[v].sel&&cols[v].x!=I&&cols[v].x!=q)del(v);}continue;}
 int row=-1,cut=-1;
 if(!holes.empty()&&(stage||!syndrome||g()%10!=0)){
 row=holes[g()%holes.size()];if(stale>20&&g()%8==0&&rows[row].w<40)rows[row].w++;
 }else{vector<int>c;for(unsigned m=syndrome;m;m&=m-1)c.push_back(__builtin_ctz(m));cut=c[g()%c.size()];}
 auto &vv=row>=0?rows[row].nb:cutcols[cut];if(vv.empty())continue;
 int off=g()%vv.size(),winner=0;vector<int>evict;long bestscore=-1000000000;
 int limit=min((int)vv.size(),row<0?150:120);
 for(int k=0;k<limit;k++){
 int v=vv[(off+k)%vv.size()];auto &c=cols[v];if(c.sel||(!stage&&pure(v)))continue;
 vector<int>bad;++tick;int score=0;unsigned m=syndrome^c.mask;
 for(int i:c.h)if(stage||rows[i].must)score+=rows[i].w;
 for(auto [i,j]:E){int w=H.get(sw(c.x,i,j));if(!w||stamp[w]==tick)continue;stamp[w]=tick;bad.push_back(w);
 assert(cols[w].x!=I&&cols[w].x!=q);m^=cols[w].mask;
 for(int i:cols[w].h)if(stage||rows[i].must)score-=rows[i].w;}
 if(!stage)score+=3*(__builtin_popcount(syndrome)-__builtin_popcount(m));
 long z=32L*score+int(g()%(stale>100?100:32))-int(bad.size());
 if(z>bestscore){winner=v;bestscore=z;evict=move(bad);}}
 if(winner){for(int w:evict)del(w);add(winner);}
 }
 restore(bestC);printf("stage %d best %d deficits; elapsed %.1f\n",stage,best,chrono::duration<double>(Clock::now()-start).count());return best;}
 void audit(){
 set<P> seen;auto S=snapshot();for(int v:S)for(auto [i,j]:E)assert(seen.insert(sw(cols[v].x,i,j)).second);
 int miss=0;for(auto &s:rows)miss+=!seen.count(s.x);
 unsigned direct=0;
 for(int k=0;k<(int)cutrows.size();k++){int r=k>=int(cutrows.size())/2,n=0;
 for(int i:cutrows[k])if(own[i]){int t=cols[own[i]].t[r];n+=t==65||t==10;}
 direct|=unsigned(n%2)<<k;}assert(direct==syndrome);
 printf("joint core %zu centers %zu distinct te, %d/%zu rows, closed pair-cut violations %d\n",
 S.size(),seen.size(),(int)rows.size()-miss,rows.size(),__builtin_popcount(direct));
 for(int r:{0,1}){
 int full=0,partial=0,paired=0;vector<int>hist(79);
 for(P a:A){int n=0,p=0;for(auto [i,j]:E)if(im(a,i)==i&&im(a,j)==j){
 P s=act(sw(a,i,j),r);if(!seen.count(s))continue;n++;p+=cols[H.get(s)].t[r]==10;}
 hist[n]++;if(n==78){full++;paired+=p;}else partial+=n>0;}
 int fa=0;vector<int> h1(120),h2(14400);
 for(int v:S)if(cols[v].t[r]==10||cols[v].t[r]==65){
 P z=rel(cols[v].x,r);for(auto [i,j]:E){P s=sw(z,i,j);if(ty(s)!=3)continue;
 fa++;vector<int> ee;for(int e=0;e<120;e++){auto [u,w]=E[e];if(im(s,u)==w&&im(s,w)==u)ee.push_back(e);}
 assert(ee.size()==3);for(int e:ee){h1[e]++;for(int f:ee)if(f>e)h2[120*e+f]++;}}}
 printf("root %d full layers %d (paired hits %d) partial layers %d; all literal cut defects j0,j1,j2 = %d,%td,%td; pre-faces %d\n",
 r,full,paired,partial,(120120-fa)%4!=0,count_if(h1.begin(),h1.end(),[](int n){return n%3!=0;}),count_if(h2.begin(),h2.end(),[](int n){return n%2!=0;}),fa);}
 }
 void run(){init();search(0,32);search(1,73);audit();}
};
int main(){
 setbuf(stdout,nullptr);for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)E.emplace_back(i,j);
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int k=j+1;k<16;k++){A.push_back(cy({i,j,k}));A.push_back(cy({i,k,j}));}
 for(int e=0;e<120;e++)for(int f=0;f<e;f++){auto [i,j]=E[e];auto [u,v]=E[f];if(i==u||i==v||j==u||j==v)continue;B.push_back(sw(sw(I,i,j),u,v));}
 for(auto *L:{&A,&B})for(P x:*L)for(auto [i,j]:E)R.insert(sw(x,i,j));assert(R.size()==218520);
 for(int b:{0,1}){printf("BRANCH %d\n",b);Run s(b,b?sw(cy({0,1,2,3}),4,5):cy({0,1,2,3,4}));s.run();}
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/"core.cpp"
    p.write_text(src)
    exe=str(p.with_suffix(""))
    subprocess.run(["g++","-std=c++17","-O3",str(p),"-o",exe],check=True)
    subprocess.run([exe],check=True,timeout=269)
```
