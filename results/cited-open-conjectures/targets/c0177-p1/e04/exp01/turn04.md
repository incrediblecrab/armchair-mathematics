```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time

# Self-contained: regenerate the bases and consume them in the same process.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;
using U=unsigned;
using W=uint64_t;
using G=array<uint16_t,16>;
using A=array<int,16>;
constexpr int M=4913,L=77;
using S=array<W,L>;
int n;
int ix(U x){return __builtin_ctz(x);}
int pc(U x){return __builtin_popcount(x);}
void toggle(G& g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}

struct Canon{
 const G& g; bool orbits; G best{}; int aut=0;
 A rep{},inv{}; array<array<int,3>,16> nb;
 int find(int v){return rep[v]==v?v:rep[v]=find(rep[v]);}
 template<class T>int compress(const array<T,16>& key,A& c){
   A p{};iota(p.begin(),p.end(),0);
   sort(p.begin(),p.begin()+n,[&](int i,int j){return key[i]<key[j];});
   int k=0;
   for(int i=0;i<n;i++){if(i&&key[p[i]]!=key[p[i-1]])k++;c[p[i]]=k;}
   return k+1;
 }
 void rec(A c,int k){
   while(k<n){
     A key{};
     for(int i=0;i<n;i++){
       int a=c[nb[i][0]],b=c[nb[i][1]],d=c[nb[i][2]];
       if(a>b)swap(a,b);if(b>d)swap(b,d);if(a>b)swap(a,b);
       key[i]=(c[i]<<12)|(a<<8)|(b<<4)|d;
     }
     int z=compress(key,c);if(z==k)break;k=z;
   }
   if(k==n){
     G image{};
     for(int i=0;i<n;i++)for(int j:nb[i])image[c[i]]|=1u<<c[j];
     if(!aut||image<best){
       best=image;aut=1;
       if(orbits){iota(rep.begin(),rep.end(),0);for(int i=0;i<n;i++)inv[c[i]]=i;}
     }else if(image==best){
       aut++;
       if(orbits)for(int i=0;i<n;i++)rep[find(i)]=find(inv[c[i]]);
     }
     return;
   }
   A ct{};for(int i=0;i<n;i++)ct[c[i]]++;
   int pick=-1;
   for(int j=0;j<k;j++)if(ct[j]>1&&(pick<0||ct[j]<ct[pick]))pick=j;
   for(int i=0;i<n;i++)if(c[i]==pick){c[i]=k;rec(c,k+1);c[i]=pick;}
 }
 Canon(const G& h,bool orb=false):g(h),orbits(orb){
   array<W,16> key{};
   for(int i=0;i<n;i++){
     U x=g[i];for(int j=0;j<3;j++,x&=x-1)nb[i][j]=ix(x);
     U seen=1u<<i,layer=seen;
     while(layer){
       U next=0;int lateral=0;
       for(x=layer;x;x&=x-1){U a=g[ix(x)];next|=a;lateral+=pc(a&layer);}
       key[i]=key[i]*1009+pc(layer)*49+lateral;
       layer=next&~seen;seen|=layer;
     }
   }
   A c{};int k=compress(key,c);rec(c,k);
 }
};

int p[3], ok[8][8],deltaB[8],PM[6][3],ip[6],ap[6][8],digit[M][3],co[17],dc[17],dd[17];
uint16_t permcode[6][M];
U full,nb[16],ball[4][16];
int16_t memo[65536];
S adjallow[8],crossrow[M],dst[3][2];
const int stride[3]={1,17,289};
int pairbit(int i,int j){if(i>j)swap(i,j);return i==0?j-1:2;}
void setbit(S& s,int j){s[j/64]|=W(1)<<(j%64);}
bool bit(const S& s,int j){return (s[j/64]>>(j%64))&1;}
int code(int col,int c,int d){return col<2?6*col+3*(c-1)+d-1:col==2?12+d-1:15+c-1;}
void init(){
 for(int i=0;i<17;i++){
   co[i]=i<12?i/6:i<15?2:3;
   dc[i]=i<12?1+(i%6)/3:i<15?0:i-14;
   dd[i]=i<12?1+i%3:i<15?i-11:0;
   assert(code(co[i],dc[i],dd[i])==i);
 }
 int v[3]={0,1,2},k=0;
 do{copy(v,v+3,PM[k++]);}while(next_permutation(v,v+3));
 for(int q=0;q<6;q++){
   for(int r=0;r<6;r++)if(PM[r][PM[q][0]]==0&&PM[r][PM[q][1]]==1)ip[q]=r;
   for(int a=0;a<8;a++)for(int j=0;j<3;j++)for(int i=0;i<j;i++)
     if(a&(1<<pairbit(PM[q][i],PM[q][j])))ap[q][a]|=1<<pairbit(i,j);
 }
 for(int z=0;z<M;z++){
   for(int i=0;i<3;i++){
     int u=digit[z][i]=(z/stride[i])%17;
     if((co[u]!=3&&dd[u]<3)||(co[u]==3&&dc[u]==1))setbit(dst[i][0],z);
     if(co[u]<2&&dc[u]==1)setbit(dst[i][1],z);
   }
   for(int q=0;q<6;q++)for(int i=0;i<3;i++)permcode[q][z]+=stride[i]*digit[z][PM[q][i]];
   int ban=0;
   for(int j=0;j<3;j++)for(int i=0;i<j;i++)if(co[digit[z][i]]==3&&co[digit[z][j]]==3)ban|=1<<pairbit(i,j);
   for(int a=0;a<8;a++)if(!(ban&a))setbit(adjallow[a],z);
 }
 bool loc[17][17];
 for(int x=0;x<17;x++)for(int y=0;y<17;y++)
   loc[x][y]=co[x]!=co[y]&&dc[x]+dc[y]>=2&&dd[x]+dd[y]>=3;
 for(int x=0;x<M;x++)for(int y=0;y<M;y++)
   if(loc[digit[x][0]][digit[y][0]]&&loc[digit[x][1]][digit[y][1]]&&loc[digit[x][2]][digit[y][2]])
     setbit(crossrow[x],y);
 for(int e=0;e<8;e++)for(int o=0;o<8;o++)for(int b=0;b<8;b++)
   if((!(b&e)&&(b&o)==o)||((b&e)==e&&!(b&o)))ok[e][o]|=1<<b;
 for(int b=0;b<8;b++)deltaB[b]=6*((b&1)+17*((b>>1)&1)+289*((b>>2)&1));
}
int portbits(U x){return ((x>>p[0])&1)|(((x>>p[1])&1)<<1)|(((x>>p[2])&1)<<2);}
U neighbors(U x){U y=0;for(;x;x&=x-1)y|=nb[ix(x)];return y;}
int projections(U removed){
 int16_t& cached=memo[removed];
 if(cached>=0)return cached;
 U residual=full&~removed,unseen=residual;
 int allowed=0,high=portbits(removed);
 for(int b=0;b<8;b++)if(!(high&b))allowed|=1<<b;
 while(unseen){
   U front=unseen&-unseen,side[2]={front,0};unseen^=front;
   int t=0;
   while(front){
     U y=neighbors(front)&residual;
     if(y&side[t])return cached=0;
     front=y&unseen;unseen^=front;t^=1;side[t]|=front;
   }
   allowed&=ok[portbits(side[0])][portbits(side[1])];
 }
 return cached=allowed;
}
struct Packing{U mask;array<int,3> dist;};
void generate(int k,U avail,U used,vector<Packing>& out){
 Packing s{used,{}};
 for(int i=0;i<3;i++){int d=0;while(d<k&&!(used&ball[d][p[i]]))d++;s.dist[i]=d;}
 out.push_back(s);
 while(avail){U one=avail&-avail;avail^=one;generate(k,avail&~ball[k][ix(one)],used|one,out);}
}
S signatures(){
 for(int v=0;v<n;v++){
   ball[0][v]=1u<<v;
   for(int k=1;k<=3;k++)ball[k][v]=ball[k-1][v]|neighbors(ball[k-1][v]);
 }
 vector<Packing> cs,ds;generate(2,full,0,cs);generate(3,full,0,ds);
 fill(memo,memo+(1<<n),int16_t(-1));
 S ans{};
 for(auto& c:cs)for(auto& d:ds)if(!(c.mask&d.mask)){
   int allow=projections(c.mask|d.mask);
   if(!allow)continue;
   int base=0;
   for(int i=0;i<3;i++){
     int a=c.dist[i],b=d.dist[i];
     base+=stride[i]*code(!a?2:!b?3:0,a,b);
   }
   for(U x=allow;x;x&=x-1)setbit(ans,base+deltaB[ix(x)]);
 }
 return ans;
}
S permute(const S& s,int q){
 S t{};
 for(int i=0;i<L;i++)for(W x=s[i];x;x&=x-1)setbit(t,permcode[q][64*i+__builtin_ctzll(x)]);
 return t;
}
// A weaker positive clearance of the same colour is a valid lower bound.
// Existence of a compatible signature is unchanged on taking this closure.
S down(S s){
 for(int i=0;i<3;i++)for(int h:{0,0,1}){
   int d=(h?3:1)*stride[i],q=d/64,r=d%64;
   for(int j=0;j+q<L;j++){
     W v=s[j+q]>>r;
     if(r&&j+q+1<L)v|=s[j+q+1]<<(64-r);
     s[j]|=v&dst[i][h][j];
   }
 }
 return s;
}
using Key=pair<int,S>;
map<Key,int> exact;
struct Type{S s;int a;W coarse;G g;int root;array<int,3> ports;int order;};
vector<Type> types;
void record(const G& g,int root,int a,const S& s){
 Key key={a,s};int orient=0;
 for(int q=1;q<6;q++){
   int aa=ap[q][a];if(aa>key.first)continue;
   Key cand={aa,permute(s,q)};
   if(cand<key){key=cand;orient=q;}
 }
 if(!exact.emplace(key,types.size()).second)return;
 auto ds=down(key.second);W coarse=0;
 for(int z=0;z<64;z++){
   int u=0;
   for(int i=0;i<3;i++){int c=(z>>(2*i))&3;u+=stride[i]*code(c,c==2?0:1,c==3?0:1);}
   if(bit(ds,u))coarse|=W(1)<<z;
 }
 types.push_back({ds,key.first,coarse,g,root,{p[PM[orient][0]],p[PM[orient][1]],p[PM[orient][2]]},n});
}

struct Node{int a=0,id=-1,lc=-1,rc=-1,size=0;S s{};};
vector<Node> tree;vector<int> ordervec;
int build(int l,int r){
 int me=tree.size();tree.emplace_back();Node& t=tree[me];t.size=r-l;
 if(r-l==1){t.id=ordervec[l];t.a=types[t.id].a;t.s=types[t.id].s;return me;}
 int m=(l+r)/2;
 t.lc=build(l,m);t.rc=build(m,r);
 auto &x=tree[t.lc],&y=tree[t.rc];t.a=x.a|y.a;
 for(int j=0;j<L;j++)t.s[j]=x.s[j]&y.s[j];
 return me;
}
bool witness(const Node& x,const Node& y,int q){
 const S& mx=adjallow[ap[ip[q]][y.a]];const S& my=adjallow[ap[q][x.a]];
 for(int i=0;i<L;i++)for(W v=x.s[i]&mx[i];v;v&=v-1){
   const S& row=crossrow[permcode[q][64*i+__builtin_ctzll(v)]];
   for(int j=0;j<L;j++)if(row[j]&y.s[j]&my[j])return true;
 }
 return false;
}
W visited,rect,covered;
void check(int i,int j,int q){
 const Node &x=tree[i],&y=tree[j];visited++;
 if(witness(x,y,q)){covered+=W(x.size)*y.size;rect++;return;}
 if(x.size==1&&y.size==1){
   cout<<"INCOMPATIBLE. Each line: base adjacency bitmasks, deleted root, ports in join order.\n";
   for(int side=0;side<2;side++){
     const auto& t=types[side?y.id:x.id];
     for(int k=0;k<t.order;k++)cout<<t.g[k]<<" ";
     cout<<"; "<<t.root<<" ; ";
     for(int k=0;k<3;k++)cout<<t.ports[side?k:PM[q][k]]<<" ";
     cout<<endl;
   }
   exit(0);
 }
 if(x.size>=y.size){check(x.lc,j,q);check(x.rc,j,q);}
 else{check(i,y.lc,q);check(i,y.rc,q);}
}
void check_all(){
 int k=types.size();ordervec.resize(k);iota(ordervec.begin(),ordervec.end(),0);
 sort(ordervec.begin(),ordervec.end(),[](int i,int j){
   auto &x=types[i],&y=types[j];
   return tie(x.a,x.coarse,x.s)<tie(y.a,y.coarse,y.s);
 });
 tree.clear();tree.reserve(2*k);build(0,k);
 covered=visited=rect=0;
 for(int q=0;q<6;q++)check(0,0,q);
 assert(covered==6*W(k)*k);
 cout<<" ordered type-pair/matchings certified="<<covered<<" rectangles="<<rect<<" visited="<<visited<<endl;
}
int main(){
 init();
 const W masses[]={1,70,19320,11166120,11543439600ULL,19491385914000ULL,50233275604512000ULL};
 map<G,int> last;
 for(n=4;n<=16;n+=2){
   map<G,int> cur;
   if(n==4){G g{};for(int i=0;i<4;i++)g[i]=15^(1<<i);cur[g]=24;}
   for(auto const& ent:last){
     const G& h=ent.first;vector<pair<int,int>> e;
     for(int i=0;i<n-2;i++)for(int j=i+1;j<n-2;j++)if(h[i]&(1<<j))e.emplace_back(i,j);
     for(int i=0;i<(int)e.size();i++)for(int j=0;j<i;j++){
       auto [a,b]=e[i];auto [c,d]=e[j];G s=h;
       toggle(s,a,b);toggle(s,c,d);toggle(s,n-2,n-1);
       int q[3][4]={{a,b,c,d},{a,c,b,d},{a,d,b,c}};
       for(auto& t:q){
         if(t[0]==t[1]||t[2]==t[3])continue;
         G g=s;for(int k=0;k<4;k++)toggle(g,t[k],n-2+k/2);
         Canon z(g);cur.emplace(z.best,z.aut);
       }
     }
   }
   W mass=0,fact=1;for(int i=1;i<=n;i++)fact*=i;
   int raw=0,skip=0,orbs=0,sm=M+1,lg=0;
   for(const auto& [g,a]:cur){
     mass+=fact/a;Canon orb(g,true);assert(orb.aut==a);
     for(int root=0;root<n;root++){
       full=((1u<<n)-1)^(1u<<root);
       for(int i=0;i<n;i++)nb[i]=g[i]&full;
       U reach=full&-full;
       while(true){U y=reach|neighbors(reach);if(y==reach)break;reach=y;}
       if(reach!=full){skip++;continue;}
       raw++;if(orb.find(root)!=root)continue;orbs++;
       int k=0;for(U x=g[root];x;x&=x-1)p[k++]=ix(x);assert(k==3);
       int a3=0;
       for(int j=0;j<3;j++)for(int i=0;i<j;i++)if(nb[p[i]]&(1u<<p[j]))a3|=1<<pairbit(i,j);
       S s=signatures();int sz=0;for(W x:s)sz+=__builtin_popcountll(x);
       sm=min(sm,sz);lg=max(lg,sz);record(g,root,a3,s);
     }
   }
   assert(mass==masses[(n-4)/2]);
   cout<<"order="<<n<<" bases="<<cur.size()<<" connected deletions="<<raw<<" skipped="<<skip
       <<" root orbits="<<orbs<<" signatures min/max="<<sm<<"/"<<lg<<" cumulative exact types="<<types.size()<<endl;
   check_all();last.swap(cur);
 }
}
'''
with TemporaryDirectory(dir=".") as d:
    w = Path(d).resolve()
    (w/"test.cpp").write_text(src)
    subprocess.run(["g++", "-std=c++17", "-O3", str(w/"test.cpp"), "-o", str(w/"test")], check=True)
    t = time.monotonic()
    try:
        subprocess.run([str(w/"test")], check=True, timeout=278)
    except subprocess.TimeoutExpired:
        print("Time limit; only the completed coverage lines count.")
    print("search seconds:", round(time.monotonic()-t, 2))
```
