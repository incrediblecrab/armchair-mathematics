```python
import subprocess, tempfile
from pathlib import Path

# Independently census the second caps, including those with no four-colour
# boundary. Suppressing all five ports leaves a connected cubic multigraph.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using E=pair<int,int>;
using Edges=vector<E>;
using Order=array<int,10>;
using Lens=array<int,15>;
E edge(int i,int j){return minmax(i,j);}

struct Canon {
 int n,m[10][10]={}; bool record,used[10]={};
 Order p{}; vector<Order> orders; string best;
 Canon(int n,const Edges& es,bool record):n(n),record(record){
  for(auto [i,j]:es){m[i][j]++;if(i!=j)m[j][i]++;}
  for(int i=0;i<n;i++){p[0]=i;used[i]=1;visit(0,1);used[i]=0;}
 }
 void visit(int q,int end){
  if(end==n){
   string s; s.reserve(n*(n+1)/2);
   for(int a=0;a<n;a++)for(int b=a;b<n;b++)s.push_back('0'+m[p[a]][p[b]]);
   if(best.empty()||s<best){best=s;orders.clear();}
   if(record && s==best)orders.push_back(p);
   return;
  }
  assert(q<end);
  int v=p[q],nbr[3],k=0;
  for(int j=0;j<n;j++)if(!used[j]&&m[v][j])nbr[k++]=j;
  do{
   for(int h=0;h<k;h++){used[nbr[h]]=1;p[end+h]=nbr[h];}
   visit(q+1,end+k);
   for(int h=0;h<k;h++)used[nbr[h]]=0;
  }while(next_permutation(nbr,nbr+k));
 }
};

map<string,Edges> grow(int n,const map<string,Edges>& cores){
 map<string,Edges> out;
 auto put=[&](Edges h){
  for(auto& [a,b]:h)if(b<a)swap(a,b);
  sort(h.begin(),h.end());
  auto key=Canon(n+2,h,false).best;
  out.emplace(key,h);
 };
 for(auto& entry:cores){
  const Edges& g=entry.second;
  for(int i=0;i<(int)g.size();i++){
   auto [a,b]=g[i]; int u=n,v=n+1;
   Edges base=g; base.erase(base.begin()+i);
   Edges h=base;h.insert(h.end(),{{a,u},{u,b},{u,v},{v,v}});put(h);
   h=base;h.insert(h.end(),{{a,u},{u,v},{u,v},{v,b}});put(h);
   for(int j=i+1;j<(int)g.size();j++){
    auto [c,d]=g[j];h=base;h.erase(h.begin()+j-1);
    h.insert(h.end(),{{a,u},{u,b},{c,v},{v,d},{u,v}});put(h);
   }
  }
 }
 return out;
}

struct DS {
 int p[15]; DS(){iota(p,p+15,0);}
 int root(int i){while(i!=p[i])i=p[i];return i;}
 void join(int i,int j){p[root(i)]=root(j);}
};
struct Stats {
 long long total=0,four=0,impossible=0,exception=0,quotients=0,searchnodes=0;
};
struct Cap {
 int core,n,deg[15]={},a[15][3]={},ord[15],col[15]; Stats& st;
 Cap(int core,Stats& st):core(core),n(core),st(st){}
 void add(int v,int w){
  assert(v!=w&&deg[v]<3&&deg[w]<3);
  assert(find(a[v],a[v]+deg[v],w)==a[v]+deg[v]);
  a[v][deg[v]++]=w;a[w][deg[w]++]=v;
 }
 void order(){
  bool seen[15]={};
  for(int d=0;d<n;d++){
   int mx=-1,v=-1;
   for(int j=0;j<n;j++)if(!seen[j]){
    int score=deg[j];
    for(int h=0;h<deg[j];h++){
     int u=a[j][h];score+=20*seen[u];
     if(deg[u]==3){
      int t=seen[a[u][0]]+seen[a[u][1]]+seen[a[u][2]];
      score+=1+(t==2?25:t==1?6:0);
     }
    }
    if(score>mx){mx=score;v=j;}
   }
   ord[d]=v;seen[v]=1;
  }
 }
 bool dfs(int depth,int mx){
  if(depth==n)return true;
  st.searchnodes++;
  int v=ord[depth];
  for(int c=0;c<=min(3,mx+1);c++){
   col[v]=c;bool ok=true;
   for(int i=0;i<deg[v]&&ok;i++){
    int u=a[v][i];if(col[u]==c){ok=false;break;}
    if(deg[u]==3){
     int x=col[a[u][0]],y=col[a[u][1]],z=col[a[u][2]];
     if(min({x,y,z})>=0 && (int(x==y)+int(x==z)+int(y==z)!=1))ok=false;
    }
   }
   if(ok&&dfs(depth+1,max(mx,c)))return true;
  }
  col[v]=-1;return false;
 }
 void run(const Edges& es,const Lens& len){
  for(int j=0;j<(int)es.size();j++){
   auto [u,v]=es[j];for(int t=0;t<len[j];t++){add(u,n);u=n++;}
   add(u,v);
  }
  assert(n==core+5);
  for(int v=0;v<n;v++)assert(deg[v]==(v<core?3:2));
  order();fill(col,col+n,-1);st.total++;
  if(dfs(0,-1)){
   // Check a full boundary witness, explicitly choosing each exterior.
   for(int v=0;v<n;v++){
    int used=0;for(int j=0;j<deg[v];j++){
     int c=col[a[v][j]];assert(c!=col[v]&&c>=0&&c<4);used|=1<<c;
    }
    if(deg[v]==2){
     int c=0;while(c<4&&(c==col[v]||__builtin_popcount(used|(1<<c))!=2))c++;
     assert(c<4);used|=1<<c;
    }
    assert(__builtin_popcount(used)==2);
   }
   st.four++;return;
  }
  // With unlimited colours each degree-two port can always be completed.
  // At each cubic vertex select the singleton among its three neighbours.
  int lim=1;for(int j=0;j<core;j++)lim*=3;
  int feasible=0;
  for(int s=0;s<lim;s++){
   DS ds;int z=s,which[10];
   for(int j=0;j<core;j++){
    int k=which[j]=z%3;z/=3;
    ds.join(a[j][(k+1)%3],a[j][(k+2)%3]);
   }
   bool ok=true;
   for(int j=0;j<n&&ok;j++){
    for(int h=0;h<deg[j];h++)if(ds.root(j)==ds.root(a[j][h])){ok=false;break;}
    if(j<core&&ds.root(a[j][which[j]])==ds.root(a[j][(which[j]+1)%3]))ok=false;
   }
   feasible+=ok;
  }
  st.quotients+=lim;
  if(!feasible)st.impossible++;
  else{
   st.exception++;
   cout<<"unrestricted-only cap, loopless selections "<<feasible<<" core and lengths:";
   for(int i=0;i<(int)es.size();i++)cout<<" "<<es[i].first<<","<<es[i].second<<":"<<len[i];
   cout<<endl;
  }
 }
};

struct Subdivide {
 int n;const Edges& es;Stats& st;Lens len{};vector<Lens> sym;
 Subdivide(int n,const Edges& es,Stats& st):n(n),es(es),st(st){
  auto orders=Canon(n,es,true).orders;
  for(auto& o:orders){
   int img[10];for(int j=0;j<n;j++)img[orders[0][j]]=o[j];
   Lens perm{};bool nonid=false;
   for(int j=0;j<(int)es.size();j++){
    auto [u,v]=es[j];E e=edge(img[u],img[v]);
    auto b=lower_bound(es.begin(),es.end(),e);
    assert(b!=es.end()&&*b==e);
    int h=b-es.begin()+(j-(lower_bound(es.begin(),es.end(),es[j])-es.begin()));
    assert(h<(int)es.size()&&es[h]==e);perm[j]=h;nonid|=(j!=h);
   }
   if(nonid)sym.push_back(perm);
  }
  rec(0,5);
 }
 void rec(int i,int left){
  if(i==(int)es.size()){
   if(left)return;
   for(auto& p:sym){
    for(int j=0;j<i;j++)if(len[j]!=len[p[j]]){
     if(len[j]>len[p[j]])return;
     break;
    }
   }
   Cap(n,st).run(es,len);return;
  }
  int lo=es[i].first==es[i].second?2:0;
  if(i&&es[i]==es[i-1])lo=max({lo,len[i-1],1});
  for(int k=lo;k<=left;k++){len[i]=k;rec(i+1,left-k);}
 }
};

int main(){
 map<string,Edges> cores;
 for(Edges g:{Edges{{0,1},{0,1},{0,1}},Edges{{0,0},{0,1},{1,1}}})
  cores.emplace(Canon(2,g,false).best,g);
 for(int n=2;n<=10;n+=2){
  Stats st;
  for(auto& e:cores)Subdivide(n,e.second,st);
  cout<<"cap order "<<n+5<<" cores "<<cores.size()<<" types "<<st.total
      <<" four "<<st.four<<" impossible "<<st.impossible<<" unrestricted-only "<<st.exception
      <<" equality selections checked on failures "<<st.quotients
      <<" four-colour search nodes "<<st.searchnodes<<endl;
  if(n<10)cores=grow(n,cores);
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'caps.cpp'; e=Path(d)/'caps'; p.write_text(src)
    subprocess.run(['g++','-O3','-std=c++17',str(p),'-o',str(e)],check=True)
    subprocess.run([str(e)],check=True)
```
