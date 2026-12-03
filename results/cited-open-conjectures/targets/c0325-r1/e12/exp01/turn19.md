```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which

# Four reds and their blue owner on the line at infinity. Sweep the
# remaining 4 reds, 10 blues and p. Use the completed five-red and
# six/seven-blue exclusions only where explicitly counted.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using Code=vector<array<int,4>>;
constexpr int N=15,M=4;
struct State{U ord;unsigned data;bool operator==(State o)const{return ord==o.ord&&data==o.data;}};
struct Hash{size_t operator()(State s)const{
 U x=s.ord^(U(s.data)*0x9e3779b97f4a7c15ULL);
 x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;return x^(x>>31);
}};
using DP=vector<array<unsigned char,2>>;
unordered_map<U,DP> memo;
const DP *dp[N];
int row[N],cl[N],bb[N],rb[N],stride[N][N];
unsigned ru0;
U initord,goal;
vector<Code> layouts;
unordered_set<State,Hash> seen;
long long visits=0,rootfail=0,caprows=0,grid=0;
int cap;
bool budget;

bool legal(int r,int b,int p,int mark){
 if(p)return mark?!b:!(r&&b);
 if(mark)return r?(b==1&&r<=3):b>=1;
 return r&&b&&(r==1||b==1)&&r<=4&&b<=5;
}
void gen(Code& a,int r,int p,int b){
 if(!r&&!p&&!b){
   Code h=a,v=a;for(auto &t:h)t[3]=t[2]-t[3];reverse(v.begin(),v.end());
   if(a>h||a>v)return;
   reverse(h.begin(),h.end());if(a>h)return;
   for(auto t:a)if(t[2]>(t[1]?5:4)){caprows++;return;}
   // For consecutive rows, all centers outside the rows induce
   // order-preserving matchings, including the four infinity centers.
   // An antidiagonal staircase of x+y-1 pairs needs distinct centers.
   for(int i=1;i<int(a.size());i++)if(a[i][2]&&a[i-1][2]&&a[i][2]+a[i-1][2]>8){grid++;return;}
   layouts.push_back(a);return;
 }
 if(p)for(int n=0;n<=b;n++)for(int j=0;j<=n;j++){
   a.push_back({0,1,n,j});gen(a,r,0,b-n);a.pop_back();}
 for(int m=1;m<=r;m++)for(int n=0;n<=(m==1?b:0);n++)for(int j=0;j<=n;j++){
   a.push_back({m,0,n,j});gen(a,r-m,p,b-n);a.pop_back();}
}
bool setup(const Code& layout){
 int id=0,bc=0,rc=0;initord=goal=0;ru0=0;
 for(int q=0;q<int(layout.size());q++){
   auto [r,p,b,pos]=layout[q];
   for(int j=0;j<r+p+b;j++,id++){
     row[id]=q;bb[id]=rb[id]=0;
     if(j>=pos&&j<pos+r+p){
       if(p)cl[id]=2;
       else{cl[id]=1;rb[id]=1<<rc++;if(b)ru0|=rb[id];}
     }else{cl[id]=0;bb[id]=1<<bc++;}
     initord|=U(id)<<(4*id);
   }
 }
 int k=0;
 for(int q=layout.size()-1;q>=0;q--)for(int i=0;i<N;i++)if(row[i]==q)goal|=U(i)<<(4*k++);
 for(int color:{1,0,2})for(int i=0;i<N;i++)if(cl[i]==color){
   vector<pair<int,vector<int>>> vv;
   for(int q=0;q<int(layout.size());q++)if(q!=row[i]){
     vector<int> v;
     for(int j=0;j<N;j++)if(row[j]==q)v.push_back(j);
     if(q<row[i])reverse(v.begin(),v.end());
     int code=1;for(int j:v)code=code*4+cl[j];
     vv.push_back({code,v});
   }
   sort(vv.begin(),vv.end());
   int sz=1;U key=cl[i]+1;
   for(auto &[code,v]:vv){
     key=(key<<14)|code;
     for(int j:v)stride[i][j]=sz;
     sz*=v.size()+1;
   }
   auto [it,inserted]=memo.try_emplace(key);
   auto &d=it->second;
   if(inserted){
     d.assign(sz,{0,0});
     for(int a=sz-1;a>=0;a--){
       int top[5],n=0;
       for(auto &[code,v]:vv){
         int j=(a/stride[i][v[0]])%(v.size()+1);
         if(j<int(v.size()))top[n++]=v[j];
       }
       unsigned w[2]={unsigned(a==sz-1),0};
       for(int s=1;s<(1<<n);s++){
         int r=color==1,b=color==0,p=color==2,nx=a;
         for(int t=s;t;t&=t-1){int j=top[__builtin_ctz(t)];nx+=stride[i][j];r+=cl[j]==1;b+=cl[j]==0;p+=cl[j]==2;}
         for(int m=0;m<=1;m++)if(legal(r,b,p,m)){
           bool unsafe=!p&&(color==0?r+m>=2:color==1&&b>=2);
           w[0]|=unsigned(d[nx][0])<<m;w[1]|=unsigned(d[nx][!unsafe])<<m;
         }
       }
       for(int s=0;s<2;s++){
         if(color!=1&&w[s])w[s]|=0u-(w[s]&-w[s]);
         d[a][s]=w[s]&31;
       }
     }
   }
   dp[i]=&d;
   bool need=cl[i]==0||(cl[i]==1&&!(ru0&rb[i]));
   if(!(d[0][need]&16))return false;
 }
 return true;
}
struct Move{int end;U f;unsigned cm,bo,ru;bool wit;};
bool dfs(U ord,int md,unsigned ow,unsigned ru){
 if(ord==goal)return md==4&&ow==1023&&ru==15;
 State st={ord,(ru<<13)|(ow<<3)|unsigned(md)};
 if(seen.count(st))return false;
 if(int(seen.size())>=cap){budget=true;return false;}
 seen.insert(st);visits++;
 int at[N]={},ids[N];int need=M-md;
 for(int j=0;j<N;j++)ids[j]=(ord>>(4*j))&15;
 int bluepairs=0;
 for(int j=1;j<N;j++)for(int k=0;k<j;k++){
   int a=ids[k],b=ids[j];
   if(row[a]>row[b]){at[a]+=stride[a][b];at[b]+=stride[b][a];}
   else if(row[a]<row[b]&&cl[a]==0&&cl[b]==0)bluepairs++;
 }
 if(bluepairs<need)return false;
 unsigned must=0;
 auto unsafeNeeded=[&](int i,unsigned o,unsigned r){
   return (cl[i]==0&&!(o&bb[i]))||(cl[i]==1&&!(r&rb[i]));
 };
 for(int i=0;i<N;i++){
   bool s=unsafeNeeded(i,ow,ru);
   int f=(*dp[i])[at[i]][s];
   if(!(f&(1<<need)))return false;
   if(need&&(cl[i]==1||!(f&(1<<(need-1)))))must|=1u<<i;
 }
 Move ma[N][5],un[60];int nm[N]={},nu=0;
 for(int i=0;i<N-1;i++){
   unsigned rm=0,bm=0,cm=0;bool p=false;int delta[6]={};
   for(int j=i;j<N;j++){
     int id=ids[j];if(j>i&&row[id]<=row[ids[j-1]])break;
     rm|=rb[id];bm|=bb[id];cm|=1u<<id;p|=cl[id]==2;
     for(int k=i;k<j;k++){delta[j-i]+=stride[id][ids[k]];delta[k-i]+=stride[ids[k]][id];}
     if(i==j)continue;
     int r=__builtin_popcount(rm),b=__builtin_popcount(bm);
     U f=0;for(int a=i,z=j;a<z;a++,z--){U d=ids[a]^ids[z];f|=(d<<(4*a))|(d<<(4*z));}
     for(int m=0;m<=int(need>0);m++)if(legal(r,b,p,m)){
       unsigned bo=(!p&&r+m>=2)?bm:0,red=(!p&&b>=2)?rm:0;
       bool ok=true;
       for(int k=i;k<=j;k++){
         int x=ids[k];bool s=unsafeNeeded(x,ow|bo,ru|red);
         if(!((*dp[x])[at[x]+delta[k-i]][s]&(1<<(need-m)))){ok=false;break;}
       }
       if(!ok)continue;
       Move mv={j+1,f,cm,bo,red,!p&&!r&&b>=2};
       if(m)ma[i][nm[i]++]=mv;else un[nu++]=mv;
     }
   }
 }
 if(need){
   unsigned possible[N+1]={};bool wit[N+1]={};
   for(int i=N-2;i>=0;i--){
     possible[i]=possible[i+1];wit[i]=wit[i+1];
     for(int k=0;k<nm[i];k++){possible[i]|=ma[i][k].cm;wit[i]|=ma[i][k].wit;}
   }
   auto choose=[&](auto&&self,int i,U f,unsigned left,bool w,unsigned bo,unsigned red)->bool{
     if((left&~possible[i])||!(w||wit[i]))return false;
     if(i>=N-1)return dfs(ord^f,md+1,ow|bo,ru|red);
     if(self(self,i+1,f,left,w,bo,red))return true;
     if(budget)return false;
     for(int j=0;j<nm[i];j++){auto m=ma[i][j];
       if(self(self,m.end,f^m.f,left&~m.cm,w||m.wit,bo|m.bo,red|m.ru))return true;
       if(budget)return false;
     }
     return false;
   };
   if(choose(choose,0,0,must,false,0,0))return true;
 }
 for(int j=0;j<nu;j++){
   auto m=un[j];if(dfs(ord^m.f,md,ow|m.bo,ru|m.ru))return true;
   if(budget)return false;
 }
 return false;
}
int main(){
 Code tmp;gen(tmp,4,1,10);
 printf("all four-red row-order orbits %lld: earlier size bounds %lld, adjacent-row bound %lld, sweep inputs %zu\n",
        (long long)layouts.size()+grid+caprows,caprows,grid,layouts.size());fflush(stdout);
 auto t0=chrono::steady_clock::now();int closed=0,pass=0;
 vector<Code> todo;todo.swap(layouts);
 for(int stage=0;stage<4;stage++){
   cap=stage==0?3000:stage==1?30000:stage==2?250000:1500000;
   vector<Code> hard;
   for(int k=0;k<int(todo.size());k++){
     auto &c=todo[k];
     if(stage==1)for(auto &t:c)t[3]=t[2]-t[3];
     if(!setup(c)){rootfail++;closed++;}
     else{
       seen.clear();budget=false;
       if(dfs(initord,0,0,ru0)){
         pass++;
         if(pass<=3){printf("ALLOWABLE");for(auto t:c)printf(" (%d,%d,%d,%d)",t[0],t[1],t[2],t[3]);printf("\n");}
       }else if(budget)hard.push_back(c);else closed++;
     }
     if(k%20000==19999){printf("stage %d through %d, closed %d allowable %d pending %zu nodes %lld\n",stage,k+1,closed,pass,hard.size(),visits);fflush(stdout);}
     if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>249){
       printf("TIME stage %d index %d/%zu; cumulative sweep exclusions %d allowable %d unresolved %zu; root DP %lld states %lld\n",
              stage,k+1,todo.size(),closed,pass,hard.size()+todo.size()-k-1,rootfail,visits);return 0;}
   }
   printf("stage %d cumulative sweep exclusions %d allowable %d pending %zu root DP %lld states %lld cached tables %zu\n",
          stage,closed,pass,hard.size(),rootfail,visits,memo.size());fflush(stdout);
   if(hard.empty())break;todo.swap(hard);
 }
}
'''
with TemporaryDirectory() as d:
    f=Path(d)/"four.cpp"; e=Path(d)/"four"
    f.write_text(src)
    run([which("c++") or "g++","-std=c++17","-O3",str(f),"-o",str(e)],check=True)
    run([str(e)],check=True)
```
