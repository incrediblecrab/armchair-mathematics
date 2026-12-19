```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Joint search in the uncontracted shell. Keep every Te disjoint at every
# move, and allow four-cycle owners and both ends of a pairing to be evicted.
# No private four-edge matching is branched on. Maintain the literal cuts,
# not the syndrome corrected by the number of unfilled (3,2) rows.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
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
P mul(P x,P y){P z=0;for(int i=0;i<16;i++)z|=P(im(y,im(x,i)))<<(4*i);return z;}
P iv(P x){P z=0;for(int i=0;i<16;i++)z|=P(i)<<(4*im(x,i));return z;}
P cy(vector<int>a){P z=I;for(unsigned i=0;i<a.size();i++)z^=P(a[i]^a[(i+1)%a.size()])<<(4*a[i]);return z;}
int hd(P x,P y){P d=x^y;return __builtin_popcountll((d|(d>>1)|(d>>2)|(d>>3))&0x1111111111111111ULL);}
vector<pair<int,int>> E;int em[120],eid[16][16],ix[120][120];
vector<pair<int,int>> pairs2;
P ed(P x,int e){auto [i,j]=E[e];return sw(x,i,j);}
struct Tr{P x;int mask;};vector<Tr>A;
struct Dec{int k=0,t=0,n[8]{},u[8][16]{};};
Dec dec(P x){
 Dec d;int mask=65535;
 while(mask){int i=__builtin_ctz(mask),j=i,n=0;
 do{mask^=1<<j;d.u[d.k][n++]=j;j=im(x,j);}while(j!=i);
 if(n>1){d.n[d.k++]=n;if(n>5){d.t=-1;return d;}d.t+=1<<(3*(n-2));}}
 return d;
}
int cls(int t){return t==512?0:t==65?1:t==16?2:t==10?3:t==4?4:-1;}
struct HMap{
 static const int N=1<<24;vector<P>K=vector<P>(N);vector<int>V=vector<int>(N);int size=0;
 int home(P z){z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;return (z*0x94d049bb133111ebULL)>>40;}
 int pos(P x){int i=home(x);while(K[i]&&K[i]!=x)i=(i+1)&(N-1);return i;}
 int get(P x){return V[pos(x)];}
 void put(P x,int v){int i=pos(x);assert(!K[i]);K[i]=x;V[i]=v;size++;}
 void erase(P x){int i=pos(x);assert(K[i]);int j=i;
 for(;;){j=(j+1)&(N-1);if(!K[j])break;int h=home(K[j]);if(((i-h)&(N-1))<((j-h)&(N-1))){K[i]=K[j];V[i]=V[j];i=j;}}
 K[i]=0;V[i]=0;size--;}
};
struct Row{P x;int mask=0,w=1,owner=0;};
struct Column{
 P x=0;array<int,2>t{-1,-1};vector<int> rows,cut;bool alive=false;
};
const int PER=5581;
struct Run{
 int b;mt19937 g;P q,qi;HMap H;vector<Row>rows;unordered_map<P,int>rid;
 vector<Column>C{{}};vector<int>spare;vector<int>counts=vector<int>(2*PER);int nc[2][5]={};
 vector<int>mod=vector<int>(2*PER);vector<int>stamp{0};int epoch=1;
 Run(int b):b(b),g(17800+b),q(b?sw(cy({0,1,2,3}),4,5):cy({0,1,2,3,4})),qi(iv(q)){}
 P act(P x,int r){return r?mul(x,q):x;}P rel(P x,int r){return r?mul(x,qi):x;}
 void init(){
 rid.reserve(230000);for(int r:{0,1}){
 auto ins=[&](P z,int k){P x=act(z,r);auto [it,f]=rid.emplace(x,rows.size());if(f)rows.push_back({x});
 rows[it->second].mask|=1<<(2*r+k);};
 for(auto a:A)for(int e=0;e<120;e++)if(!(em[e]&a.mask))ins(ed(a.x,e),1);
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int k=j+1;k<16;k++)for(int h=k+1;h<16;h++){
 vector<int>v{j,k,h};do{ins(cy({i,v[0],v[1],v[2]}),0);}while(next_permutation(v.begin(),v.end()));}
 for(int k=0;k<PER;k++)mod[r*PER+k]=k==0?4:k<=120?3:2;}
 }
 Column data(P x){
 Column c;c.x=x;
 for(int r:{0,1}){P z=rel(x,r);auto d=dec(z);int t=c.t[r]=cls(d.t);if(t<0)continue;
 for(int h=0;h<d.k;h++)for(int i=0;i<d.n[h];i++)for(int j=0;j<i;j++){
 int u=d.u[h][i],v=d.u[h][j];P s=sw(x,u,v);auto it=rid.find(s);if(it!=rid.end())c.rows.push_back(it->second);
 if((t!=1&&t!=3)||dec(sw(z,u,v)).t!=3)continue;
 int M[3],n=0;P zz=sw(z,u,v);for(int k=0;k<16;k++)if(im(zz,k)>k&&im(zz,im(zz,k))==k)M[n++]=eid[k][im(zz,k)];
 assert(n==3);int o=r*PER;c.cut.push_back(o);
 for(int i=0;i<3;i++){c.cut.push_back(o+1+M[i]);for(int j=0;j<i;j++)c.cut.push_back(o+121+ix[M[i]][M[j]]);}}}
 sort(c.rows.begin(),c.rows.end());c.rows.erase(unique(c.rows.begin(),c.rows.end()),c.rows.end());
 sort(c.cut.begin(),c.cut.end());return c;
 }
 int add(Column c){
 int v;if(spare.empty()){v=C.size();C.emplace_back();stamp.push_back(0);}else{v=spare.back();spare.pop_back();}
 c.alive=true;C[v]=move(c);auto &d=C[v];
 for(auto [i,j]:E)H.put(sw(d.x,i,j),v);
 for(int j:d.rows){assert(!rows[j].owner);rows[j].owner=v;}
 for(int j:d.cut)counts[j]++;for(int r:{0,1})if(d.t[r]>=0)nc[r][d.t[r]]++;return v;
 }
 void del(int v){
 assert(v>2&&C[v].alive);auto &d=C[v];for(auto [i,j]:E)H.erase(sw(d.x,i,j));
 for(int j:d.rows){assert(rows[j].owner==v);rows[j].owner=0;}
 for(int j:d.cut)counts[j]--;for(int r:{0,1})if(d.t[r]>=0)nc[r][d.t[r]]--;
 d.alive=false;spare.push_back(v);}
 bool legal(P x){for(auto [i,j]:E)if(H.get(sw(x,i,j)))return false;return true;}
 bool cap(Column &c,const vector<int>&bad){for(int r:{0,1}){int t=c.t[r];if(t!=0&&t!=2)continue;
 int n=nc[r][t]+1;for(int k:bad)n-=C[k].t[r]==t;if(n>(t==0?910:2667))return false;}return true;}
 void seed(){
 add(data(I));add(data(q));vector<int>v(16);iota(v.begin(),v.end(),0);
 for(int it=0;it<140000;it++){
 bool done=true;for(int r:{0,1})if(nc[r][0]<910||nc[r][2]<2667)done=false;if(done)break;
 int r=g()%2;bool five=(g()%3==0);
 if(nc[r][five?0:2]>=(five?910:2667))continue;
 shuffle(v.begin(),v.end(),g);P z=five?cy({v[0],v[1],v[2],v[3],v[4]}):cy({v[0],v[1],v[2]})^cy({v[3],v[4],v[5]})^I;
 P x=act(z,r);if(!legal(x))continue;auto d=data(x);if(cap(d,{}))add(move(d));}
 }
 int rowweight(int j){return rows[j].w+((rows[j].mask&5)?6:0);}
 void change(int row,int cut,int phase){
 vector<P>v;
 if(row>=0){P s=rows[row].x;int start=g()%120,step=(g()%2)?1:119;
 for(int k=0;k<120;k++)v.push_back(ed(s,(start+k*step)%120));}
 else{
 int r=cut/PER,j=cut%PER;int tries=120;
 for(int k=0;k<tries;k++){auto &a=A[g()%1120];int e,f;
 if(j>120){auto p=pairs2[j-121];e=p.first;f=p.second;}
 else if(j){e=j-1;f=g()%120;}else{e=g()%120;f=g()%120;}
 if((a.mask&(em[e]|em[f]))||(em[e]&em[f]))continue;
 v.push_back(ed(ed(act(a.x,r),e),f));}}
 int best=-1000000;Column win;vector<int>ev;
 for(P x:v){
 if(hd(x,I)<5||hd(x,q)<5)continue;
 vector<int>bad;++epoch;bool ok=true;
 for(auto [i,j]:E){int v=H.get(sw(x,i,j));if(!v||stamp[v]==epoch)continue;stamp[v]=epoch;
 if(v<=2||bad.size()>=(phase==0?0:phase==1?3:5)){ok=false;break;}bad.push_back(v);}
 if(!ok)continue;auto d=data(x);if(!cap(d,bad))continue;
 int delta=0;for(int j:d.rows)delta+=rowweight(j);for(int k:bad)for(int j:C[k].rows)delta-=rowweight(j);
 int cutGain=0;
 if(phase==2||phase==3){
 vector<pair<int,int>>ds;for(int c:d.cut)ds.emplace_back(c,1);
 for(int k:bad)for(int c:C[k].cut)ds.emplace_back(c,-1);
 sort(ds.begin(),ds.end());for(unsigned i=0;i<ds.size();){unsigned j=i;int k=ds[i].first,n=0;
 while(j<ds.size()&&ds[j].first==k)n+=ds[j++].second;int h=counts[k],m=mod[k];
 cutGain+=((h%m!=0)-((h+n)%m!=0))*(m==2?1:3);i=j;}}
 int score=32*delta+(phase==3?90:18)*cutGain+(int)(g()%45)-int(bad.size());
 if(score>best){best=score;ev=bad;win=move(d);}
 if(!phase&&best>=32*2)break;}
 if(win.x){for(int i:ev)del(i);add(move(win));}
 }
 void stats(const char*msg,bool exact=false){
 int miss[2][2]={},ce[2][3]={},sel=0;
 for(unsigned k=1;k<C.size();k++)if(C[k].alive)sel++;
 assert(H.size==120*sel);
 for(auto &s:rows){if(exact)assert(H.get(s.x)==s.owner);
 if(!s.owner)for(int r:{0,1})for(int t:{0,1})miss[r][t]+=(s.mask>>(r*2+t))&1;}
 for(int r:{0,1})for(int j=0;j<PER;j++)if(counts[r*PER+j]%mod[r*PER+j])ce[r][j==0?0:j<=120?1:2]++;
 printf("%s centers %d distinct te %d\n",msg,sel,H.size);
 for(int r:{0,1})printf(" r%d missing (4,32) %d %d; j0/j1/j2 defects %d/%d/%d; pre-faces %d; classes %d,%d,%d,%d,%d\n",r,miss[r][0],miss[r][1],ce[r][0],ce[r][1],ce[r][2],counts[r*PER],nc[r][0],nc[r][1],nc[r][2],nc[r][3],nc[r][4]);
 if(!exact)return;
 vector<int>audit(2*PER);int layer[2][1120]={};map<P,int>id;for(int a=0;a<1120;a++)id[A[a].x]=a;
 for(unsigned k=1;k<C.size();k++)if(C[k].alive){P x=C[k].x;
 for(auto [u,v]:E){P s=sw(x,u,v);assert(H.get(s)==(int)k);
 for(int r:{0,1}){P z=rel(s,r);auto d=dec(z);
 if(d.t==9){int h=d.n[0]==2?0:1;layer[r][id.at(sw(z,d.u[h][0],d.u[h][1]))]++;}
 if(d.t!=3||(C[k].t[r]!=1&&C[k].t[r]!=3))continue;
 int o=r*PER;int M[3];audit[o]++;
 for(int h=0;h<3;h++){M[h]=eid[d.u[h][0]][d.u[h][1]];audit[o+1+M[h]]++;for(int l=0;l<h;l++)audit[o+121+ix[M[l]][M[h]]]++;}}}}
 assert(audit==counts);
 for(int r:{0,1}){int full=0,odd=0;for(int h:layer[r]){assert(h<=78);full+=h==78;odd+=h%2;}printf(" r%d full layers %d odd residual layers %d\n",r,full,odd);}
 }
 void run(){
 init();seed();vector<int>order(rows.size());iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),g);
 stable_sort(order.begin(),order.end(),[&](int a,int b){auto pr=[&](int j){int m=rows[j].mask;return (bool(m&3)&&bool(m&12))*2+bool(m&5);};return pr(a)>pr(b);});
 for(int j:order)if(!rows[j].owner)change(j,-1,0);stats("greedy");
 using Clock=chrono::steady_clock;auto start=Clock::now();
 for(int phase=1;phase<=3;phase++){int it=0;double until=phase==1?25:phase==2?70:96;
 while(chrono::duration<double>(Clock::now()-start).count()<until){
 int j=-1,k=-1;if(phase>1&&g()%(phase==3?4:25)==0){
 for(int h=0;h<200;h++){int z=g()%(2*PER);if(counts[z]%mod[z]){k=z;break;}}}
 if(k<0){for(int h=0;h<2000;h++){int z=g()%rows.size();if(!rows[z].owner){j=z;break;}}}
 if(j<0&&k<0)continue;if(j>=0&&g()%5==0&&rows[j].w<14)rows[j].w++;
 change(j,k,phase);it++;}
 printf("phase %d moves %d\n",phase,it);stats("checkpoint",phase==3);}
 }
};
int main(){
 setbuf(stdout,nullptr);for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){int k=E.size();em[k]=(1<<i)|(1<<j);eid[i][j]=eid[j][i]=k;E.emplace_back(i,j);}
 for(int e=0;e<120;e++)for(int f=0;f<e;f++)if(!(em[e]&em[f])){ix[e][f]=ix[f][e]=pairs2.size();pairs2.emplace_back(e,f);}
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int k=j+1;k<16;k++)for(int rev:{0,1})A.push_back({rev?cy({i,k,j}):cy({i,j,k}),(1<<i)|(1<<j)|(1<<k)});
 for(int b:{0,1}){printf("BRANCH %d\n",b);Run s(b);s.run();}}
'''
with TemporaryDirectory() as d:
    p=Path(d)/"joint.cpp"
    # A full permutation can end in fixed points after eight nontrivial
    # cycles; allocate a spare scratch slot used by the cycle decoder.
    p.write_text(src.replace("n[8]{},u[8][16]", "n[9]{},u[9][16]"))
    exe=str(p.with_suffix(""))
    subprocess.run(["g++","-std=c++17","-O3",str(p),"-o",exe],check=True)
    subprocess.run([exe],cwd=d,timeout=277,check=True)
```
