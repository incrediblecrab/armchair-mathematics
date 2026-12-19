```python
import itertools, subprocess, tempfile, time
from pathlib import Path

def lr1(L,M,N):
    if any(x>y for x,y in zip(L,N)): return False
    cells=[(i,j) for i in range(len(L)) for j in range(N[i]-1,L[i]-1,-1)]
    G=[[0]*v for v in N]; u=[0]*len(L)
    def dfs(t,cap):
        if t==len(cells): return 1
        i,j=cells[t]; s=0
        for v in range(1+(G[i-1][j] if i else 0),(G[i][j+1] if j+1<N[i] else i+1)+1):
            k=v-1
            if u[k]==M[k] or (k and u[k]==u[k-1]): continue
            G[i][j]=v; u[k]+=1
            s+=dfs(t+1,cap-s)
            u[k]-=1; G[i][j]=0
            if s==cap: break
        return s
    return dfs(0,2)==1

H=[]
for n in range(1,8):
    S=list(itertools.combinations(range(8),n))
    tau={s:tuple(reversed([u-i for i,u in enumerate(s)])) for s in S}
    groups={}
    for s in S: groups.setdefault(sum(tau[s]),[]).append(s)
    for i in S:
        for j in S:
            for k in groups.get(sum(tau[i])+sum(tau[j]),()):
                if lr1(tau[i],tau[j],tau[k]):
                    H.append(tuple(sum(1<<j for j in s) for s in (i,j,k)))
assert len(H)==8499
data="".join("%d %d %d\n"%t for t in H)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using X=array<int,100>; using B=array<int,24>; using H=array<int,3>;
int p,q,r,raw,old,dim,id[9][9]{};
int a(const X&x,int i,int j){
 if(j>i||j==8)return 0;
 if(j>=3)return x[id[i][j]];
 if(i>2)return ((j==1&&i==p)||(j==2&&i==q))?x[0]:0;
 if(i!=j)return 0;
 int v=-x[0];for(int t=3;t<=8;t++)v+=x[id[t][3]];return v;
}
X expand(X x){
 int n=raw;x[n++]=a(x,r,3)-x[0];x[n++]=a(x,1,1);
 for(int j=4;j<=7;j++)for(int i=j;i<=8;i++){
  int v=0;for(int u=1;u<i;u++)v+=a(x,u,j-1);
  for(int u=1;u<=i;u++)v-=a(x,u,j);x[n++]=v;
 }
 old=n;
 for(int i=4;i<=8;i++)for(int j=1;j<=i;j++){
  int v=x[i-3];for(int t=1;t<j;t++)v+=a(x,i-1,t);
  for(int t=1;t<=j;t++)v-=a(x,i,t);x[n++]=v;
 }
 dim=n;assert(dim<=100);return x;
}
int degree(const X&x){int v=0;for(int i=0;i<raw;i++)v+=x[i];return v;}
bool dominated_by(const X&x,const X&y,int cut,int s){
 for(int i=0;i<cut;i++)if(x[i]>y[i])return false;
 return s*x[cut]<=s*y[cut];
}
vector<X> impose(const vector<X>&base,int cut){
 if(all_of(base.begin(),base.end(),[&](auto &x){return x[cut]>=0;}))return base;
 map<int,set<X>> todo;for(auto &x:base)todo[degree(x)].insert(x);
 vector<X> pos,neg,zero;
 while(!todo.empty()){
  auto it=todo.begin();auto batch=move(it->second);todo.erase(it);
  for(auto &x:batch){
   int v=x[cut],s=v<0?-1:1;
   auto &same=v<0?neg:pos,&opp=v<0?pos:neg;
   bool red=false;for(auto &y:zero)if(dominated_by(y,x,cut,s)){red=true;break;}
   if(!red&&v)for(auto &y:same)if(dominated_by(y,x,cut,s)){red=true;break;}
   if(red)continue;
   if(!v){zero.push_back(x);continue;}
   for(auto &y:opp)if(x[0]+y[0]<=1){
    X z{};for(int i=0;i<dim;i++)z[i]=x[i]+y[i];todo[degree(z)].insert(z);
   }
   same.push_back(x);
  }
 }
 pos.insert(pos.end(),zero.begin(),zero.end());return pos;
}
vector<B> Z,E;
void gens(){
 raw=6;for(int i=3;i<=8;i++)for(int j=3;j<=min(i,7);j++)id[i][j]=raw++;
 vector<X> g;
 for(int i=1;i<=5;i++){X x{};x[i]=1;g.push_back(expand(x));}
 for(int m=0;m<256;m++){
  vector<int> t;for(int i=1;i<=8;i++)if(m&(1<<(i-1)))t.push_back(i);
  if(t.size()<3||t.size()>7)continue;
  bool exc=t[0]==p&&t[1]==q&&t[2]==r;
  if(!exc&&!(t[0]==1&&t[1]==2&&t[2]<=r))continue;
  X x{};x[0]=exc;
  for(int j=3;j<=(int)t.size();j++)x[id[t[j-1]][j]]++;
  g.push_back(expand(x));
 }
 for(int j=old;j<dim;j++)g=impose(g,j);
 set<B> U[2];
 for(auto &x:g){
  for(int i=0;i<dim;i++)assert(x[i]>=0);
  B b{};for(int i=7;i>=1;i--)b[i-1]=b[i]+(i<3?0:x[i-2]);
  for(int i=1;i<=8;i++){
   b[15+i]=b[i-1];for(int j=1;j<=i;j++){int t=a(x,i,j);b[7+j]+=t;b[15+i]+=t;}
  }
  U[x[0]].insert(b);
 }
 Z.assign(U[0].begin(),U[0].end());E.assign(U[1].begin(),U[1].end());
}
using Mask=array<uint64_t,3>;
void bit(Mask&m,int i){m[i/64]|=uint64_t(1)<<(i%64);}
bool has(Mask m,int i){return (m[i/64]>>(i%64))&1;}
int sizeM(Mask m){int v=0;for(auto x:m)v+=__builtin_popcountll(x);return v;}
bool subset(Mask a,Mask b){for(int i=0;i<3;i++)if(a[i]&~b[i])return false;return true;}
Mask inter(Mask a,Mask b){for(int i=0;i<3;i++)a[i]&=b[i];return a;}
vector<H> horn;
vector<int> gaps,clauses;
int support(B b){
 int s=0;for(int i=0;i<(int)gaps.size();i++){
  int j=gaps[i];s|=(int(b[j]>b[j+1])<<i);
 }return s;
}
bool okcost(int s){
 int g[24]{};
 for(int i=0;i<(int)gaps.size();i++)g[gaps[i]]=(s>>i)&1;
 int tot=0;
 for(int k:{0,8,16}){
  int c=0,run=1;for(int i=0;i<7;i++){
   if(g[k+i])run=1;else c+=run++;
  }if(c>9)return false;tot+=c;
 }return tot<=13;
}
void makecost(){
 for(int i:{2,3,4,5,6,10,11,12,13,14,17,18,19,20,21,22})gaps.push_back(i);
 int all=(1<<gaps.size())-1;vector<char> good(all+1);
 for(int s=0;s<=all;s++)good[s]=okcost(s);
 for(int s=0;s<=all;s++)if(!good[s]){
  bool mx=true;
  for(int u=all^s;u;u&=u-1)if(!good[s|(u&-u)]){mx=false;break;}
  if(mx)clauses.push_back(all^s);
 }
}
void subs(B b,int tab[3][256]){
 for(int k=0;k<3;k++){
  tab[k][0]=0;for(int i=1;i<256;i++)
   tab[k][i]=tab[k][i&(i-1)]+b[8*k+__builtin_ctz(i)];
 }
}
vector<Mask> hit;
vector<char> satisfied(B b){
 int tab[3][256];subs(b,tab);vector<char> v;
 for(auto h:horn){
  int w=tab[0][h[0]]+tab[1][h[1]]-tab[2][h[2]];
  assert(w>=0);v.push_back(w>0);
 }
 int s=support(b);for(int c:clauses)v.push_back(bool(s&c));return v;
}
map<B,int> cache;
int countLR(const B&b){
 auto it=cache.find(b);if(it!=cache.end())return it->second;
 int used[8]{}, G[8][128]{},c=0;
 vector<pair<int,int>> cells;
 for(int i=0;i<8;i++){
  assert(b[16+i]<128);
  for(int j=b[16+i]-1;j>=b[i];j--)cells.push_back({i,j});
 }
 auto rec=[&](auto&&self,int t)->void{
  if(t==(int)cells.size()){c++;return;}
  auto [i,j]=cells[t];int low=1+(i?G[i-1][j]:0),high=j+1<b[16+i]?G[i][j+1]:i+1;
  for(int v=low;v<=high;v++){
   int k=v-1;if(used[k]==b[8+k]||(k&&used[k]==used[k-1]))continue;
   used[k]++;G[i][j]=v;self(self,t+1);G[i][j]=0;used[k]--;
   if(c==4)return;
  }
 };
 rec(rec,0);assert(c);cache[b]=c;return c;
}
using LL=long long;
LL nodes=0,zero=0,four=0,small=0,maxdepth=0,rootClauses=0;
uint64_t audit=1469598103934665603ULL;
void mix(uint64_t x){audit^=x;audit*=1099511628211ULL;}
B add(B b,const B&d){for(int i=0;i<24;i++)b[i]+=d[i];return b;}
void search(B b,const vector<Mask>&req,Mask avail,int depth){
 nodes++;maxdepth=max(maxdepth,LL(depth));
 for(int v:b)mix(v);
 int best=999;Mask choice{};
 for(auto m:req){
  auto u=inter(m,avail);int s=sizeM(u);
  if(s<best){best=s;choice=u;if(!s)break;}
 }
 if(!best){zero++;mix(1000);return;}
 int ct=countLR(b);mix(ct);
 if(ct==4){four++;return;}
 if(req.empty()){
  if(small++<4){
   cout<<"small strict cost-screened leaf count="<<ct<<" boundary";
   for(int v:b)cout<<" "<<v;cout<<endl;
  }
  return;
 }
 for(int w=0;w<3;w++)for(uint64_t v=choice[w];v;v&=v-1){
  int j=w*64+__builtin_ctzll(v);avail[w]&=~(uint64_t(1)<<(j%64));
  vector<Mask> rem;for(auto m:req)if(!has(m,j))rem.push_back(m);
  search(add(b,Z[j]),rem,avail,depth+1);
 }
}
int main(int argc,char**argv){
 p=atoi(argv[1]);q=atoi(argv[2]);r=atoi(argv[3]);
 H h;while(cin>>h[0]>>h[1]>>h[2])horn.push_back(h);assert(horn.size()==8499);
 gens();makecost();assert(Z.size()<=192);
 hit.resize(horn.size()+clauses.size());Mask all{};
 for(int i=0;i<(int)Z.size();i++){
  bit(all,i);auto ok=satisfied(Z[i]);
  for(int t=0;t<(int)ok.size();t++)if(ok[t])bit(hit[t],i);
 }
 for(const B&b:E){
  auto ok=satisfied(b);set<Mask> masks;
  for(int i=0;i<(int)ok.size();i++)if(!ok[i])masks.insert(hit[i]);
  vector<Mask> sorted(masks.begin(),masks.end()),minimal;
  sort(sorted.begin(),sorted.end(),[](Mask a,Mask b){
   int i=sizeM(a),j=sizeM(b);return i!=j?i<j:a<b;
  });
  for(auto m:sorted){
   bool red=false;for(auto u:minimal)if(subset(u,m)){red=true;break;}
   if(!red)minimal.push_back(m);
  }
  rootClauses+=minimal.size();
  search(b,minimal,all,0);
 }
 cout<<"DONE "<<p<<q<<r<<" projected generators "<<Z.size()<<","<<E.size()
     <<" cost clauses "<<clauses.size()<<" root clause total "<<rootClauses
     <<" nodes "<<nodes<<" impossible leaves "<<zero<<" four leaves "<<four
     <<" unresolved strict/cost leaves "<<small<<" depth "<<maxdepth
     <<" distinct counted "<<cache.size()<<" replay hash "<<hex<<audit<<dec<<endl;
}
'''
with tempfile.TemporaryDirectory(prefix="lr8_cover_") as tmp:
    path=Path(tmp); (path/"cover.cpp").write_text(cpp); exe=str(path/"cover")
    subprocess.run(["g++","-O3","-std=c++17",str(path/"cover.cpp"),"-o",exe],check=True)
    for f in [(4,5,6),(5,6,7),(4,5,8),(5,6,8),(4,5,7)]:
        start=time.monotonic()
        try:
            proc=subprocess.run([exe,*map(str,f)],input=data,text=True,capture_output=True,timeout=52)
            print(proc.stdout,proc.stderr,"rc",proc.returncode,"seconds",round(time.monotonic()-start,2),flush=True)
        except subprocess.TimeoutExpired as e:
            print("timeout",f,e.stdout,flush=True)
```
