```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which

# Exhaust the five-red infinity-line branch. Strengthen the joint sweep
# by an exact one-point suffix DP: from a pivot, crossings with points on
# any other horizontal row occur in their horizontal order (reversed for
# lower rows). Each future marked slope must also be legal at this pivot.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
struct St{U ord;unsigned data;bool operator==(St o)const{return ord==o.ord&&data==o.data;}};
struct Hash{size_t operator()(St s)const{U x=s.ord^(U(s.data)*0x9e3779b97f4a7c15ULL);
 x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;return x^(x>>31);}};
using Code=vector<array<int,4>>;
vector<Code> cases;
int row[14],cl[14],rb[14],bb[14],stride[14][14],cap;
vector<array<unsigned char,2>> dp[14];
U goal,initial;unsigned rinit;
bool budget;
unordered_set<St,Hash> seen;
long long visits=0, rootfail=0;
int dig(U x,int i){return (x>>(4*i))&15;}
U flip(U x,int i,int j){U f=0;for(;i<j;i++,j--){U d=dig(x,i)^dig(x,j);f|=d<<(4*i)|d<<(4*j);}return f;}
bool legal(int r,int b,int p,bool mark){
 if(mark)return p ? !b : r ? b==1 : b>=1;
 return p ? !(r&&b) : r&&b&&(r==1||b==1);
}
void init(const Code& c){
 int id=0,rc=0,bc=0;initial=goal=0;rinit=0;
 for(int q=0;q<int(c.size());q++){
   auto [r,p,b,pos]=c[q];
   for(int a=0;a<r+p+b;a++,id++){
     row[id]=q;bb[id]=rb[id]=0;
     if(a>=pos&&a<pos+r+p){
       if(p)cl[id]=2;
       else{cl[id]=1;rb[id]=1<<rc++;if(b)rinit|=rb[id];}
     }else{cl[id]=0;bb[id]=1<<bc++;}
     initial|=U(id)<<(4*id);
   }
 }
 int k=0;
 for(int q=c.size()-1;q>=0;q--)for(int i=0;i<14;i++)if(row[i]==q)goal|=U(i)<<(4*k++);
 for(int i=0;i<14;i++){
   vector<vector<int>> seq;
   int size=1;
   for(int q=0;q<int(c.size());q++)if(q!=row[i]){
     vector<int> v;
     for(int j=0;j<14;j++)if(row[j]==q){v.push_back(j);stride[i][j]=size;}
     if(q<row[i])reverse(v.begin(),v.end());
     size*=v.size()+1;seq.push_back(v);
   }
   dp[i].assign(size,{0,0});
   for(int a=size-1;a>=0;a--){
     int top[4],n=0;
     for(auto &v:seq){
       int j=(a/stride[i][v[0]])%(v.size()+1);
       if(j<int(v.size()))top[n++]=v[j];
     }
     unsigned poss[2]={unsigned(a==size-1),0};
     for(int sub=1;sub<(1<<n);sub++){
       int r=cl[i]==1,b=cl[i]==0,p=cl[i]==2,next=a;
       for(int j=0;j<n;j++)if(sub>>j&1){
         int x=top[j];r+=cl[x]==1;b+=cl[x]==0;p+=cl[x]==2;next+=stride[i][x];
       }
       for(int m=0;m<2;m++)if(legal(r,b,p,m)){
         bool unsafe=!p&&(cl[i]==0 ? r+m>=2 : cl[i]==1&&b>=2);
         for(int s=0;s<2;s++)poss[s]|=unsigned(dp[i][next][s&&!unsafe])<<m;
       }
     }
     // A slope may be marked without a finite crossing at this pivot:
     // a finite blue or p may stand alone with the red at infinity.
     for(int s=0;s<2;s++){
       if(cl[i]!=1)for(int j=0;j<5;j++)poss[s]|=poss[s]<<1;
       dp[i][a][s]=poss[s]&63;
     }
   }
 }
}
struct M{int end;U f;unsigned reds,own,unsafe;bool witness;};
bool dfs(U ord,int md,unsigned ow,unsigned ru){
 if(ord==goal)return md==5&&ow==1023&&ru==7;
 St st{ord,(ru<<13)|(ow<<3)|unsigned(md)};
 if(seen.count(st))return false;
 if(int(seen.size())>=cap){budget=true;return false;}
 seen.insert(st);visits++;
 int at[14]={},order[14];
 for(int j=0;j<14;j++)order[j]=dig(ord,j);
 for(int j=1;j<14;j++)for(int k=0;k<j;k++){
   int a=order[k],b=order[j];
   if(row[a]>row[b]){at[a]+=stride[a][b];at[b]+=stride[b][a];}
 }
 for(int i=0;i<14;i++){
   bool need=(cl[i]==0&&!(ow&bb[i]))||(cl[i]==1&&!(ru&rb[i]));
   if(!(dp[i][at[i]][need]>>(5-md)&1)){rootfail+=ord==initial;return false;}
 }
 vector<M> ma[14],un;
 for(int i=0;i<13;i++){
   unsigned rm=0,bm=0;bool p=false;
   for(int j=i;j<14;j++){
     int id=order[j];if(j>i&&row[id]<=row[order[j-1]])break;
     rm|=rb[id];bm|=bb[id];p|=cl[id]==2;
     if(j==i)continue;
     int r=__builtin_popcount(rm),b=__builtin_popcount(bm);
     U f=flip(ord,i,j);
     if(legal(r,b,p,true))ma[i].push_back({j+1,f,rm,r&&!p?bm:0,0,!r&&!p&&b>=2});
     if(legal(r,b,p,false))un.push_back({j+1,f,0,r>=2&&!p?bm:0,b>=2&&!p?rm:0,false});
   }
 }
 if(md<5){
   auto choose=[&](auto&&self,int i,U f,unsigned r,bool w,unsigned o)->bool{
     if(i>=13)return r==7&&w&&dfs(ord^f,md+1,ow|o,ru);
     if(self(self,i+1,f,r,w,o))return true;
     if(budget)return false;
     for(auto m:ma[i]){
       if(self(self,m.end,f^m.f,r|m.reds,w||m.witness,o|m.own))return true;
       if(budget)return false;
     }
     return false;
   };
   if(choose(choose,0,0,0,false,0))return true;
 }
 for(auto m:un){
   if(dfs(ord^m.f,md,ow|m.own,ru|m.unsafe))return true;
   if(budget)return false;
 }
 return false;
}
void gen(Code& a,int r,int p,int b){
 if(!r&&!p&&!b){
   Code h=a,v=a;
   for(auto &t:h)t[3]=t[2]-t[3];
   reverse(v.begin(),v.end());
   if(a>h||a>v)return;
   reverse(h.begin(),h.end());if(a>h)return;
   cases.push_back(a);return;
 }
 if(p)for(int n=0;n<=b;n++)for(int j=0;j<=n;j++){
   a.push_back({0,1,n,j});gen(a,r,0,b-n);a.pop_back();}
 for(int m=1;m<=r;m++)for(int n=0;n<=(m==1?b:0);n++)for(int j=0;j<=n;j++){
   a.push_back({m,0,n,j});gen(a,r-m,p,b-n);a.pop_back();}
}
int main(){
 Code tmp;gen(tmp,3,1,10);
 printf("all row orbits (no grid exclusions assumed) %zu\n",cases.size());fflush(stdout);
 auto start=chrono::steady_clock::now();
 vector<Code> todo=cases;int pass=0,closed=0;
 for(int stage=0;stage<3;stage++){
   cap=stage==0?25000:stage==1?200000:2000000;
   vector<Code> hard;
   for(int k=0;k<int(todo.size());k++){
     auto c=todo[k];
     if(stage==1)for(auto &t:c)t[3]=t[2]-t[3];
     init(c);seen.clear();budget=false;
     bool sat=dfs(initial,0,0,rinit);
     if(sat){pass++;printf("ALLOWABLE");for(auto t:c)printf(" (%d,%d,%d,%d)",t[0],t[1],t[2],t[3]);printf("\n");}
     else if(budget)hard.push_back(c);else closed++;
     if(k%4000==3999){printf("stage %d through %d closed %d hard %zu nodes %lld\n",stage,k+1,closed,hard.size(),visits);fflush(stdout);}
     if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>240){
       printf("time limit: stage %d through %d of %zu; excluded %d allowable %d unresolved %zu\n",
              stage,k+1,todo.size(),closed,pass,cases.size()-closed-pass);return 0;}
   }
   printf("stage %d cumulative closed %d allowable %d remaining %zu nodes %lld root DP exclusions %lld\n",
          stage,closed,pass,hard.size(),visits,rootfail);fflush(stdout);
   if(hard.empty())break;
   todo.swap(hard);
 }
}
'''
with TemporaryDirectory() as d:
    f=Path(d)/"pivot.cpp";e=Path(d)/"pivot";f.write_text(src)
    run([which("c++") or "g++","-std=c++17","-O3",str(f),"-o",str(e)],check=True)
    run([str(e)],check=True)
```
