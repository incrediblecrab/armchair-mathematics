```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which

# Exact sweep for a blue-rich off-p secant. There are M blue directions,
# the horizontal red anchor, C finite blues, Y finite reds, and finite p.
# Run the full M=6 case. Also recover M=7 as a control, without assuming
# that all horizontal blue rows are populated.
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
struct St{U perm;unsigned meta;
 bool operator==(const St& z)const{return perm==z.perm&&meta==z.meta;}};
struct Hash{size_t operator()(St s)const{
 U x=s.perm^(U(s.meta)*0x9e3779b97f4a7c15ULL);
 x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;return x^(x>>31);}};
using Code=vector<array<int,4>>;
int M,C,Y,N,fullC,fullY,row[16],cl[16],cb[16],yb[16],stride[16][16];
U goal,initial;int safe0;
int cap;
unordered_set<St,Hash> seen;
vector<array<unsigned short,2>> dp[16];
bool budget;
long long visits=0,rootfail=0;
int dig(U x,int i){return (x>>(4*i))&15;}
U flip(U x,int i,int j){U f=0;for(;i<j;i++,j--){U d=dig(x,i)^dig(x,j);f|=d<<(4*i)|d<<(4*j);}return f;}
bool legal(int c,int y,int p,bool mark){
 if(mark)return p ? !y : c ? y==1 : y>=1;
 return p ? !(c&&y) : c&&y&&(c==1||y==1);
}
bool setup(const Code& layout){
 int id=0,ci=0,yi=0;initial=goal=0;safe0=0;
 for(int q=0;q<int(layout.size());q++){
   auto [c,p,y,pos]=layout[q];
   for(int a=0;a<c+p+y;a++,id++){
     row[id]=q;cb[id]=yb[id]=0;
     if(a>=pos&&a<pos+c+p){
       if(p)cl[id]=2;
       else{cl[id]=1;cb[id]=1<<ci++;if(y)safe0|=cb[id];}
     }else{cl[id]=0;yb[id]=1<<yi++;}
     initial|=U(id)<<(4*id);
   }
 }
 int k=0;
 for(int q=layout.size()-1;q>=0;q--)for(int i=0;i<N;i++)if(row[i]==q)goal|=U(i)<<(4*k++);
 // A blue on a populated row consumes y finite reds horizontally.
 // Each of its M OTHER marked directions needs p or a new red.
 for(auto t:layout)if(t[0]){
   if(M>Y-t[2]+1 || (!t[2]&&M+2>Y+1))return false;
 }
 // Build local DPs only until a pivot already excludes the layout.
 vector<int> piv;
 for(int ch:{1,0,2})for(int i=0;i<N;i++)if(cl[i]==ch)piv.push_back(i);
 for(int i:piv){
   vector<vector<int>> seq;
   int size=1;
   for(int q=0;q<int(layout.size());q++)if(q!=row[i]){
     vector<int> v;
     for(int j=0;j<N;j++)if(row[j]==q){v.push_back(j);stride[i][j]=size;}
     if(q<row[i])reverse(v.begin(),v.end());
     size*=v.size()+1;seq.push_back(v);
   }
   dp[i].assign(size,{0,0});
   int keep=(1<<(M+1))-1;
   for(int a=size-1;a>=0;a--){
     int top[8],n=0;
     for(auto &v:seq){
       int j=(a/stride[i][v[0]])%(v.size()+1);
       if(j<int(v.size()))top[n++]=v[j];
     }
     unsigned poss[2]={unsigned(a==size-1),0};
     for(int sub=1;sub<(1<<n);sub++){
       int c=cl[i]==1,y=cl[i]==0,p=cl[i]==2,next=a;
       for(int s=sub;s;s&=s-1){
         int j=__builtin_ctz(s),x=top[j];c+=cl[x]==1;y+=cl[x]==0;p+=cl[x]==2;next+=stride[i][x];
       }
       for(int m=0;m<2;m++)if(legal(c,y,p,m)){
         bool unsafe=!p&&(cl[i]==0 ? c+m>=2 : cl[i]==1&&y>=2);
         poss[0]|=unsigned(dp[i][next][0])<<m;
         poss[1]|=unsigned(dp[i][next][!unsafe])<<m;
       }
     }
     for(int s=0;s<2;s++){
       if(cl[i]!=1 && poss[s])poss[s]|=unsigned(-int(poss[s]&-poss[s]));
       dp[i][a][s]=poss[s]&keep;
     }
   }
   int need=cl[i]==0||(cl[i]==1&&!(safe0&cb[i]));
   if(!(dp[i][0][need]&(1<<M)))return false;
 }
 return true;
}
struct Move{int end;U f;unsigned cm,own,unsafe;bool witness;};
bool dfs(U ord,int md,unsigned ow,unsigned cu){
 if(ord==goal)return md==M&&ow==unsigned(fullY)&&cu==unsigned(fullC);
 St st{ord,(cu<<(Y+4))|(ow<<4)|unsigned(md)};
 if(seen.count(st))return false;
 if(int(seen.size())>=cap){budget=true;return false;}
 seen.insert(st);visits++;
 int at[16]={},order[16];
 for(int j=0;j<N;j++)order[j]=dig(ord,j);
 for(int j=1;j<N;j++)for(int k=0;k<j;k++){
   int a=order[k],b=order[j];
   if(row[a]>row[b]){at[a]+=stride[a][b];at[b]+=stride[b][a];}
 }
 for(int i=0;i<N;i++){
   bool need=(cl[i]==0&&!(ow&yb[i]))||(cl[i]==1&&!(cu&cb[i]));
   if(!(dp[i][at[i]][need]>>(M-md)&1))return false;
 }
 vector<Move> ma[16],un;
 for(int i=0;i<N-1;i++){
   unsigned cm=0,ym=0;bool p=false;
   for(int j=i;j<N;j++){
     int id=order[j];if(j>i&&row[id]<=row[order[j-1]])break;
     cm|=cb[id];ym|=yb[id];p|=cl[id]==2;
     if(j==i)continue;
     int c=__builtin_popcount(cm),y=__builtin_popcount(ym);
     U f=flip(ord,i,j);
     if(legal(c,y,p,true))ma[i].push_back({j+1,f,cm,c&&!p?ym:0,0,!c&&!p&&y>=2});
     if(legal(c,y,p,false))un.push_back({j+1,f,0,c>=2&&!p?ym:0,y>=2&&!p?cm:0,false});
   }
 }
 if(md<M){
   unsigned suffix[17]={};bool wit[17]={};
   for(int i=N-2;i>=0;i--){
     suffix[i]=suffix[i+1];wit[i]=wit[i+1];
     for(auto a:ma[i]){suffix[i]|=a.cm;wit[i]|=a.witness;}
   }
   auto choose=[&](auto&&self,int i,U f,unsigned c,bool w,unsigned o)->bool{
     if((c|suffix[i])!=unsigned(fullC)||!(w||wit[i]))return false;
     if(i>=N-1)return dfs(ord^f,md+1,ow|o,cu);
     if(self(self,i+1,f,c,w,o))return true;
     if(budget)return false;
     for(auto m:ma[i]){
       if(self(self,m.end,f^m.f,c|m.cm,w||m.witness,o|m.own))return true;
       if(budget)return false;
     }
     return false;
   };
   if(choose(choose,0,0,0,false,0))return true;
 }
 for(auto m:un){
   if(dfs(ord^m.f,md,ow|m.own,cu|m.unsafe))return true;
   if(budget)return false;
 }
 return false;
}
void gen(Code& a,int c,int p,int y,vector<Code>& out){
 if(!c&&!p&&!y){
   Code h=a,v=a;for(auto &t:h)t[3]=t[2]-t[3];reverse(v.begin(),v.end());
   if(a>h||a>v)return;
   reverse(h.begin(),h.end());if(a<=h)out.push_back(a);return;
 }
 if(p)for(int n=0;n<=y;n++)for(int j=0;j<=n;j++){
   a.push_back({0,1,n,j});gen(a,c,0,y-n,out);a.pop_back();}
 for(int m=1;m<=c;m++)for(int n=0;n<=(m==1?y:0);n++)for(int j=0;j<=n;j++){
   a.push_back({m,0,n,j});gen(a,c-m,p,y-n,out);a.pop_back();}
}
int main(int argc,char**argv){
 M=atoi(argv[1]);C=11-M;Y=7;N=C+Y+1;fullC=(1<<C)-1;fullY=(1<<Y)-1;
 vector<Code> todo;Code dummy;gen(dummy,C,1,Y,todo);
 printf("blue infinity directions %d, row-order orbits %zu\n",M,todo.size());fflush(stdout);
 auto t0=chrono::steady_clock::now();int closed=0,pass=0;
 for(int stage=0;stage<3;stage++){
   cap=stage==0?25000:stage==1?200000:2000000;
   vector<Code> hard;
   for(int ix=0;ix<int(todo.size());ix++){
     auto &c=todo[ix];bool ok=setup(c);
     if(!ok){rootfail++;closed++;}
     else{
       seen.clear();budget=false;
       if(dfs(initial,0,0,safe0)){
         pass++;if(pass<=3){printf("ALLOWABLE");for(auto t:c)printf(" (%d,%d,%d,%d)",t[0],t[1],t[2],t[3]);printf("\n");}
       }else if(budget)hard.push_back(c);else closed++;
     }
     if(ix%25000==24999){printf("stage %d index %d closed %d allowable %d budget %zu states %lld\n",stage,ix+1,closed,pass,hard.size(),visits);fflush(stdout);}
     if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>atoi(argv[2])){
       printf("TIME stage %d through %d/%zu closed %d allowable %d unresolved %zu\n",stage,ix+1,todo.size(),closed,pass,hard.size()+todo.size()-ix-1);return 0;}
   }
   printf("stage %d closed %d allowable %d pending %zu root exclusions %lld global states %lld\n",stage,closed,pass,hard.size(),rootfail,visits);fflush(stdout);
   if(hard.empty())break;todo.swap(hard);
 }
}
'''
with TemporaryDirectory() as d:
    f=Path(d)/"blue.cpp";e=Path(d)/"blue";f.write_text(src)
    run([which("c++") or "g++","-std=c++17","-O3",str(f),"-o",str(e)],check=True)
    for m,sec in [(7,28),(6,235)]:
        run([str(e),str(m),str(sec)],check=True)
```
