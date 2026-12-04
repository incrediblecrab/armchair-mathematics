```python
from pathlib import Path
import shutil, subprocess, importlib.util, time
w = next(Path.cwd().glob("gp7mixed-*"))
print("available:", {k:shutil.which(k) for k in ("g++","clang++","nauty-geng","geng","genreg","nauty-genreg")}, flush=True)
print("modules:", {k:bool(importlib.util.find_spec(k)) for k in ("pynauty","igraph","rdkit")}, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <iostream>
#include <sstream>
#include <fstream>
#include <set>
#include <map>
#include <vector>
#include <string>
#include <numeric>
using namespace std;
using G=vector<int>;
using Part=vector<vector<int>>;
int bit(int x){return 1<<x;}
void edge(G&g,int a,int b){g[a]^=bit(b);g[b]^=bit(a);}
vector<int> members(int b){vector<int>r;while(b){int v=__builtin_ctz(b);b&=b-1;r.push_back(v);}return r;}
string canon(const G &g,Part p){
 for(;;){
   vector<int> masks;for(auto&c:p){int m=0;for(int u:c)m|=bit(u);masks.push_back(m);}
   Part q;for(auto&c:p){
     if(c.size()==1){q.push_back(c);continue;}
     map<string,vector<int>> d;
     for(int u:c){string sig;for(int m:masks)sig+=char(__builtin_popcount(g[u]&m));d[sig].push_back(u);}
     for(auto&kv:d)q.push_back(kv.second);
   }
   if(q.size()==p.size())break;
   p=move(q);
 }
 int ix=-1;for(int i=0;i<(int)p.size();i++)if(p[i].size()>1&&(ix<0||p[i].size()<p[ix].size()))ix=i;
 if(ix==-1){string s;for(int i=1;i<(int)p.size();i++)for(int j=0;j<i;j++)s+=char('0'+!!(g[p[i][0]]&bit(p[j][0])));return s;}
 string best;
 for(int u:p[ix]){Part q=p;auto&cell=q[ix];cell.erase(find(cell.begin(),cell.end(),u));q.insert(q.begin()+ix,{u});
 auto s=canon(g,move(q));if(best.empty()||s<best)best=move(s);}
 return best;
}
string key(const G&g){vector<int>v(g.size());iota(v.begin(),v.end(),0);return canon(g,{v});}
vector<pair<int,int>> edges(const G&g){vector<pair<int,int>>r;for(int i=0;i<(int)g.size();i++)for(int j:members(g[i]))if(i<j)r.emplace_back(i,j);return r;}
string fmt(const G&g){ostringstream os;for(int x:g)os<<x<<" ";return os.str();}
G parse(const string&s){G a;int x;istringstream is(s);while(is>>x)a.push_back(x);return a;}
vector<G> readg(int n){ifstream f("g"+to_string(n));string s;vector<G>r;while(getline(f,s))r.push_back(parse(s));return r;}
void gen(int n){
 ofstream out("g"+to_string(n));set<string>seen;
 auto add=[&](G a){if(seen.insert(key(a)).second)out<<fmt(a)<<"\n";};
 if(n==4)add({14,13,11,7});
 for(G a:readg(n-2)){auto es=edges(a);int x=n-2,y=n-1;
   for(int i=0;i<(int)es.size();i++)for(int j=0;j<i;j++){
     G b=a;b.resize(n);for(auto t:{make_pair(es[i],x),make_pair(es[j],y)}){auto [u,v]=t.first;int z=t.second;edge(b,u,v);edge(b,u,z);edge(b,v,z);}
     edge(b,x,y);add(b);
   }
   for(int u=0;u<x;u++){G b=a;b.resize(n);auto ns=members(a[u]);edge(b,u,ns[1]);edge(b,x,ns[1]);edge(b,u,ns[2]);edge(b,y,ns[2]);edge(b,u,x);edge(b,u,y);edge(b,x,y);add(b);}
 }
 for(G a:readg(n-4))for(auto [u,v]:edges(a)){G b=a;int x=b.size();b.resize(n);edge(b,u,v);edge(b,u,x);edge(b,v,x+1);
 for(int i=0;i<4;i++)for(int j=0;j<i;j++)if(i+j!=1)edge(b,x+i,x+j);add(b);}
 for(G a:readg(n-6))for(auto [u,v]:edges(a)){G b=a;int x=b.size();b.resize(n);edge(b,u,v);edge(b,u,x);edge(b,v,x);edge(b,x,x+1);
 edge(b,x+1,x+2);edge(b,x+1,x+3);for(int i=2;i<6;i++)for(int j=2;j<i;j++)if(i+j!=5)edge(b,x+i,x+j);add(b);}
 cout<<"parents "<<n<<" "<<seen.size()<<endl;
}
string norm(const array<int,6>&t){int ren[30]={},k=0;string s;for(int c:t){if(!ren[c])ren[c]=++k;s+=char('0'+ren[c]-1);}return s;}
vector<string> names;map<string,int> idx;
void states(){for(int m=0;m<46656;m++){array<int,6>t;int q=m;for(int i=5;i>=0;i--){t[i]=q%6;q/=6;}
 if(t[0]==t[1]||t[2]==t[3]||t[4]==t[5])continue;string s=norm(t);if(!idx.count(s)){idx[s]=names.size();names.push_back(s);}}
 ofstream out("states");for(auto&s:names)out<<s<<"\n";
}
struct Enum{
 int N,orig,order[30],col[30],bound[6];vector<int>ad[30];vector<array<int,3>> stars;
 vector<int>before[30];vector<pair<int,int>>last[30];string mask;
 int decode[46656];
 Enum(){fill(decode,decode+46656,-1);for(int m=0;m<46656;m++){array<int,6>t;int q=m;for(int i=5;i>=0;i--){t[i]=q%6;q/=6;}auto it=idx.find(norm(t));if(it!=idx.end())decode[m]=it->second;}}
 void dfs(int depth,int k){
   if(depth==N){array<int,6> t;int ren[30]={},l=0,h=0;for(int v:bound){int c=col[v];if(!ren[c])ren[c]=++l;h=6*h+ren[c]-1;}int i=decode[h];if(i<0)abort();mask[i]=max(mask[i],char(k<=4?'2':'1'));return;}
   int u=order[depth];int avail=bit(k+1)-1;
   for(int v:before[u])avail&=~bit(col[v]);
   for(auto [v,z]:last[u]){int i=col[v],j=col[z];if(i==j)avail&=~bit(i);else avail&=bit(i)|bit(j);}
   while(avail){int c=__builtin_ctz(avail);avail&=avail-1;col[u]=c;dfs(depth+1,max(k,c+1));}
 }
 string run(const G&g,int d){
   orig=g.size()-1;N=orig+3;for(int i=0;i<N;i++){ad[i].clear();last[i].clear();before[i].clear();}stars.clear();
   auto ps=members(g[d]);auto num=[&](int v){return v-(v>d);};
   for(int h=0;h<3;h++){bound[2*h]=num(ps[h]);bound[2*h+1]=orig+h;ad[orig+h].push_back(num(ps[h]));}
   for(int u=0;u<=orig;u++)if(u!=d){int x=num(u);for(int v:members(g[u]))ad[x].push_back(v==d?orig+(find(ps.begin(),ps.end(),u)-ps.begin()):num(v));
     stars.push_back({ad[x][0],ad[x][1],ad[x][2]});}
   int used=0;for(int i=0;i<N;i++){int best=-1,score=-100000;
     for(int v=0;v<N;v++)if(!(used&bit(v))){int s=v>=orig?-38:0;
       for(int a:ad[v])s+=((used&bit(a))?10:1);
       for(auto t:stars)if(find(t.begin(),t.end(),v)!=t.end()){int cnt=0;for(int a:t)cnt+=!!(used&bit(a));s+=cnt==2?35:cnt==1?7:0;}
       if(s>score)score=s,best=v;
     }
     int v=order[i]=best;for(int a:ad[v])if(used&bit(a))before[v].push_back(a);
     for(auto t:stars)if(find(t.begin(),t.end(),v)!=t.end()){vector<int>pr;for(int a:t)if(used&bit(a))pr.push_back(a);if(pr.size()==2)last[v].emplace_back(pr[0],pr[1]);}
     used|=bit(v);
   }
   mask=string(names.size(),'0');dfs(0,0);return mask;
 }
};
int main(int argc,char**argv){
 int n=stoi(argv[2]);if(string(argv[1])=="gen"){gen(n);return 0;}
 states();Enum e;auto gs=readg(n);ofstream out("r"+to_string(n));int id=0;
 for(auto&g:gs){for(int d=0;d<n;d++)out<<id<<" "<<d<<" "<<e.run(g,d)<<"\n";id++;}
 cout<<"relations "<<n<<" "<<id*n<<" states "<<names.size()<<endl;
}
'''
(w/"cat.cpp").write_text(src)
exe = shutil.which("g++") or shutil.which("clang++")
subprocess.run([exe,"-O3","-std=c++17","cat.cpp","-o","cat"],cwd=w,check=True)
for n in range(4,15,2):
    t=time.monotonic()
    subprocess.run(["./cat","gen",str(n)],cwd=w,check=True, timeout=100)
    if n<=12:
        subprocess.run(["./cat","rel",str(n)],cwd=w,check=True, timeout=100)
    print("order",n,"seconds",round(time.monotonic()-t,2),flush=True)
```

