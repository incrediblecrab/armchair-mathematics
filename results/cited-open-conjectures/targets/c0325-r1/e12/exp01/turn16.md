```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which

# Put an off-p five-red secant at infinity, its unique blue horizontal.
# The finite points are p, three reds, ten blues. Every horizontal row
# of blues contains either p or one red. An unpopulated row may contain
# several reds; do not assume there are four distinct, populated rows.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
struct M {int end;U f;unsigned r,b,own;bool witness;};
struct St {U ord;unsigned data;bool operator==(St x)const{return ord==x.ord&&data==x.data;}};
struct Hash{size_t operator()(St s)const{
 U x=s.ord^(U(s.data)*0x9e3779b97f4a7c15ULL);
 x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;return x^(x>>31);
}};
struct Row{int r,p,b,pos;};
int rowid[14],cl[14],rb[14],bb[14],redId[3],blueId[10],pId;
U initial,goal;unsigned horizRed;
unordered_set<St,Hash> seen;
int limit=90000;
bool timeout=false;
long long visits=0;
int dig(U x,int i){return (x>>(4*i))&15;}
U flip(U x,int i,int j){U d=0;for(;i<j;i++,j--){
 U t=dig(x,i)^dig(x,j);d|=(t<<(4*i))|(t<<(4*j));}return d;}
bool dfs(U ord,int md,unsigned ow,unsigned ru){
 if(ord==goal)return md==5&&ow==1023&&ru==7;
 if(int(seen.size())>=limit){timeout=true;return false;}
 if(!seen.insert({ord,(ru<<13)|(ow<<3)|unsigned(md)}).second)return false;
 visits++;
 int pos[14];for(int i=0;i<14;i++)pos[dig(ord,i)]=i;
 auto unused=[&](int a,int b){return (rowid[a]-rowid[b])*(pos[a]-pos[b])>0;};
 int need=5-md;
 if(need){
   for(int a:redId){
     int n=unused(a,pId);
     for(int b:blueId)n+=unused(a,b);
     if(n<need)return false;
   }
   int pairs=0;for(int a:blueId)for(int b:blueId)if(a<b)pairs+=unused(a,b);
   if(pairs<need)return false;
 }
 for(int a:blueId)if(!(ow&bb[a])){
   int n=0;for(int r:redId)n+=unused(a,r);
   if(n<(need?1:2))return false;
 }
 vector<M> ma[14],un;
 for(int i=0;i<13;i++){
   unsigned rm=0,bm=0;bool p=false;
   for(int j=i;j<14;j++){
     int id=dig(ord,j);if(j>i&&rowid[id]<=rowid[dig(ord,j-1)])break;
     rm|=rb[id];bm|=bb[id];p|=cl[id]==2;
     if(j==i)continue;
     int r=__builtin_popcount(rm),b=__builtin_popcount(bm);
     U f=flip(ord,i,j);
     if((p&&!b&&r)||(!p&&r&&b==1)||(!p&&!r&&b>=2)){
       ma[i].push_back({j+1,f,rm,bm,r&&b?bm:0,!p&&!r&&b>=2});
     }
     if(p?!(r&&b):(r&&b&&(r==1||b==1))){
       un.push_back({j+1,f,(!p&&b>=2)?rm:0,bm,(!p&&r>=2)?bm:0,false});
     }
   }
 }
 if(need){
   auto choose=[&](auto&&self,int i,U f,unsigned r,bool w,unsigned o)->bool{
     if(i>=13){
       if(r==7&&w&&dfs(ord^f,md+1,ow|o,ru))return true;
       return false;
     }
     if(self(self,i+1,f,r,w,o))return true;
     if(timeout)return false;
     for(auto m:ma[i]){
       if(self(self,m.end,f^m.f,r|m.r,w||m.witness,o|m.own))return true;
       if(timeout)return false;
     }
     return false;
   };
   if(choose(choose,0,0,0,false,0))return true;
 }
 for(auto m:un){
   if(dfs(ord^m.f,md,ow|m.own,ru|m.r))return true;
   if(timeout)return false;
 }
 return false;
}
using Code=vector<array<int,4>>;
map<int,vector<Code>> cases;
long long grid=0;
void generate(vector<Row>& a,int r,int p,int b){
 if(!r&&!p&&!b){
   Code c,h;
   for(auto t:a){c.push_back({t.r,t.p,t.b,t.pos});h.push_back({t.r,t.p,t.b,t.b-t.pos});}
   Code v=c,vh=h;reverse(v.begin(),v.end());reverse(vh.begin(),vh.end());
   if(c>v||c>h||c>vh)return;
   // For two populated horizontal rows the x-by-y grid of blue pairs
   // must be covered by five marked directions plus the finite owners
   // outside BOTH rows. Each gives a line of nonzero finite slope.
   // If the uncovered leading coefficients contain two consecutive
   // indices this contradicts real-rootedness. If there are no owners
   // between the rows, all grid slopes are positive, so even one missing
   // coefficient is impossible.
   for(int i=0;i<int(a.size());i++)for(int j=0;j<i;j++){
     int x=a[i].b,y=a[j].b;if(!x||!y)continue;
     int d=9-a[i].r-a[i].p-a[j].r-a[j].p;
     if(max(x,y)>d || x+y>=d+3 || (i==j+1&&x+y>=d+2)){grid++;return;}
   }
   int occupied=0;for(auto t:a)occupied+=t.b>0;
   if(occupied<=1){grid++;return;}
   cases[occupied].push_back(c);return;
 }
 if(p)for(int n=0;n<=b;n++)for(int j=0;j<=n;j++){
   a.push_back({0,1,n,j});generate(a,r,p-1,b-n);a.pop_back();}
 if(r)for(int m=1;m<=r;m++)for(int n=0;n<=(m==1?b:0);n++)for(int j=0;j<=n;j++){
   a.push_back({m,0,n,j});generate(a,r-m,p,b-n);a.pop_back();}
}
void init(const Code& c){
 int id=0,rc=0,bc=0;initial=goal=0;horizRed=0;
 for(int q=0;q<int(c.size());q++){
   auto [r,p,b,pos]=c[q];
   for(int j=0;j<r+p+b;j++,id++){
     rowid[id]=q;bb[id]=rb[id]=0;
     if(j>=pos&&j<pos+r+p){
       if(p){cl[id]=2;pId=id;}
       else {cl[id]=1;rb[id]=1<<rc;redId[rc++]=id;if(b)horizRed|=rb[id];}
     }else{cl[id]=0;bb[id]=1<<bc;blueId[bc++]=id;}
     initial|=U(id)<<(4*id);
   }
 }
 int k=0;
 for(int q=c.size()-1;q>=0;q--)for(int i=0;i<14;i++)if(rowid[i]==q)goal|=U(i)<<(4*k++);
}
int main(){
 vector<Row>a;generate(a,3,1,10);
 printf("grid/one-row exclusions %lld; remaining row-order orbits:",grid);
 for(auto &kv:cases)printf(" (%d populated,%zu)",kv.first,kv.second.size());
 printf("\n");fflush(stdout);
 auto start=chrono::steady_clock::now();
 for(auto &kv:cases){
   int hard=0,pass=0,n=0;long long startn=visits;
   for(auto &c:kv.second){
     init(c);seen.clear();timeout=false;n++;
     bool sat=dfs(initial,0,0,horizRed);
     if(sat||timeout){
       if((sat&&pass<2)||(timeout&&hard<2)){
         printf("nonexcluded %s row code:",sat?"allowable":"budget");
         for(auto t:c)printf(" (%d,%d,%d,%d)",t[0],t[1],t[2],t[3]);
         printf("\n");fflush(stdout);}
       pass+=sat;hard+=timeout;
     }
     if(n%1000==0){printf("rows %d through %d, hard %d allowable %d nodes %lld\n",kv.first,n,hard,pass,visits);fflush(stdout);}
     if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>240)break;
   }
   printf("FINAL rows %d examined %d excluded %d allowable %d budget %d nodes %lld\n",
       kv.first,n,n-hard-pass,pass,hard,visits-startn);fflush(stdout);
   if(n<(int)kv.second.size())break;
 }
}
'''
with TemporaryDirectory() as d:
    f=Path(d)/"five.cpp";e=Path(d)/"five"
    f.write_text(src)
    run([which("c++") or "g++","-std=c++17","-O3",str(f),"-o",str(e)],check=True)
    run([str(e)],check=True)
```
