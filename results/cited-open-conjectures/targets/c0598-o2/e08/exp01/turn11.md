```python
import base64, zlib, subprocess, tempfile
from pathlib import Path
import networkx as nx

# Remaining case: H is fold-free of actual maximum degree seven. Its saturated
# vertex w has no neighbor in N(v), so the two closed stars are disjoint.
# The other core G-N[w] also has order 15 and actual degree seven. If folded,
# it was exhausted in turn 9. Thus BOTH cores must be fold-free and resist
# two cops. Select the side with fewer incidences to the common seven vertices.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using M=unsigned; using U=unsigned long long;
M b(int i){return 1u<<i;}
int pc(M m){return __builtin_popcount(m);}
int ix(M m){return __builtin_ctz(m);}
M pop(M&m){M c=m&-m;m^=c;return c;}
struct G{
 int n=0;M a[24]{};
 void add(M x){a[n]=x;while(x)a[ix(pop(x))]|=b(n);++n;}
 void undo(){--n;M x=a[n];while(x)a[ix(pop(x))]^=b(n);a[n]=0;}
 M full()const{return b(n)-1;}
 M component(M m)const{M s=m&-m,r=s;while(r){M z=0;while(r)z|=a[ix(pop(r))];r=z&m&~s;s|=r;}return s;}
 bool hard(M m)const{while(m){M s=component(m);m^=s;
  while(s&(s-1)){M kill=0,t=s;while(t&&!kill){M i=pop(t),y=a[ix(i)]&s;
   while(y){M j=pop(y);if(!(a[ix(i)]&s&~(a[ix(j)]|j))){kill=i;break;}}}
   if(!kill)return true;s^=kill;}
 }return false;}
 bool path(int u)const{M A=a[u],ii=A;while(ii){M i=pop(ii),B=a[ix(i)],jj=B&~(A|b(u));
  while(jj){M j=pop(jj),C=a[ix(j)],kk=C&~(A|B|i|b(u));while(kk){
   M k=pop(kk),D=a[ix(k)],l=A&~(B|C|D),r=D&~(A|B|C),far=full()&~(A|B|C|D);
   while(l){M e=a[ix(pop(l))];if((e&far)||(r&~e))return true;}
   while(r)if(a[ix(pop(r))]&far)return true;
  }}
 }return false;}
 bool res(M F,int k)const{
  M N[24],s[24][24],r[24][24],t[24][24];int nj=k==1?1:n;
  for(int i=0;i<n;++i)N[i]=a[i]|b(i);
  for(int i=0;i<n;++i)for(int j=0;j<nj;++j)if(!(s[i][j]=F&~(N[i]|(k==1?0:N[j]))))return false;
  for(;;){
   for(int i=0;i<n;++i)for(int j=0;j<nj;++j){M x=s[i][j],m=x;while(x)m|=a[ix(pop(x))];r[i][j]=m;}
   for(int i=0;i<n;++i)for(int j=0;j<nj;++j){M x=k==1?1:N[j],m=F;while(x&&m)m&=r[i][ix(pop(x))];t[i][j]=m;}
   bool ch=false;for(int i=0;i<n;++i)for(int j=0;j<nj;++j){M x=N[i],m=s[i][j];while(x&&m)m&=t[ix(pop(x))][j];
    if(!m)return false;ch|=m!=s[i][j];s[i][j]=m;}if(!ch)return true;
  }
 }
 string raw()const{string s(1,63+n);int acc=0,k=0;for(int j=1;j<n;++j)for(int i=0;i<j;++i){
  acc=acc*2+!!(a[j]&b(i));if(++k==6){s+=char(63+acc);k=acc=0;}
 }if(k)s+=char(63+(acc<<(6-k)));return s;}
 static G dec(string s){G g;int k=0;for(int j=0;j<s[0]-63;++j){M x=0;for(int i=0;i<j;++i,++k)
  if((s[1+k/6]-63)>>(5-k%6)&1)x|=b(i);g.add(x);}return g;}
};
constexpr M F=127,W=128;
struct Search{
 G g;M hardpart,other,fold[7];int budget,selected[7],minsz;
 vector<M> masks; vector<int> cost;int same[128][128],cross[128][128];
 U visits=0,probes=0,leaves=0,hardleaves=0,seedct=0,livect=0;
 set<string>hits;
 chrono::steady_clock::time_point end;bool timed=false;
 bool distinguishes(const vector<M>&V)const{
  M seen=0,dist[7]{};
  for(M t:V){M x=t&F;seen|=x;for(M u=x;u;)dist[ix(pop(u))]|=F^x;}
  if(!(seen&hardpart)||(other&&!(seen&other)))return false;
  for(int i=0;i<7;++i)if(fold[i]&~dist[i])return false;
  return true;
 }
 // Fraction-free necessary packing bound. If a set of vertices intersects
 // each possible row at least k times, its residual capacity must be >= 7k.
 bool capacity(const vector<M>&V,M sat)const{
  if(V.empty()||!distinguishes(V))return false;
  M uni=0,inter=g.full();int smallest=24;
  for(M x:V){uni|=x;inter&=x;smallest=min(smallest,pc(x));}
  for(M u=inter;u;)if(pc(g.a[ix(pop(u))])>0)return false;
  int capsum=0;for(M t=uni;t;)capsum+=7-pc(g.a[ix(pop(t))]);
  if(capsum<7*smallest)return false;
  // Especially effective when the remaining capacity on J is uneven.
  M low=0;
  for(int c=1;c<=7;++c){
   for(int i=0;i<7;++i)if(7-pc(g.a[i])==c)low|=b(i);
   M z=low&~sat;int cap=0;
   for(M t=z;t;)cap+=7-pc(g.a[ix(pop(t))]);
   if(cap>=49)continue;
   int req=cap/7+1;bool fail=true;
   for(M x:V)if(pc(x&z)<req){fail=false;break;}
   if(fail)return false;
  }
  return true;
 }
 void dfs(int s,int lo,int used,const vector<M>&A){
  if(timed)return;
  if((++visits&1023)==0&&chrono::steady_clock::now()>end){timed=true;return;}
  M sat=0,all=g.full();
  for(int i=0;i<g.n;++i)if(pc(g.a[i])>=7)sat|=b(i);
  // A vertex whose degree is fixed cannot later escape an existing fold.
  for(M t=s==7?all:sat;t;){M i=pop(t);for(M u=all^i;u;){
   M j=pop(u);if(!(g.a[ix(i)]&~(g.a[ix(j)]|j)))return;
  }}
  if(s==7){
   if(g.component(all)!=all)return;
   for(int i=0;i<g.n;++i)if(!g.hard(all&~(b(i)|g.a[i])))return;
   ++leaves;if(!g.res(all,2))return;++hardleaves;
   // At least one x from the other star must survive the two-mobile-cop game.
   g.add(0);int v=g.n-1;
   vector<M> viable;
   for(M x:A){g.add(x|b(v));if(g.res(all,2))viable.push_back(x);g.undo();}
   g.undo();if(!capacity(viable,sat))return;
   hits.insert(g.raw());return;
  }
  for(int j=lo;j<(int)masks.size()&&!timed;++j){
   M x=masks[j];int c=cost[j];
   if(used+(7-s)*c>budget)break;
   if(x&sat)continue;
   M must=0,may=0;bool ok=true;
   for(int i=0;i<s;++i){int op=same[selected[i]][x];M y=b(8+i);
    if(!op||(op==2&&(sat&y))){ok=false;break;}if(op==2)must|=y;if(op==3&&!(sat&y))may|=y;
   }if(!ok||1+c+pc(must)>7)continue;selected[s]=x;
   for(M t=may;;t=(t-1)&may){
    M z=W|x|must|t;if(pc(z)<=7){
     g.add(z);
     bool good=!g.path(g.n-1);
     if(good){
      M nsat=0;for(int i=0;i<g.n;++i)if(pc(g.a[i])>=7)nsat|=b(i);
      vector<M> next;M nb=b(g.n-1);
      g.add(0);M vb=b(g.n-1);
      for(M old:A)if(!(old&nsat)){
       int op=cross[old&F][x];
       for(int e=0;e<=1;++e)if((op&(1<<e))&&(!e||(!(nsat&nb)&&pc(old)<6))){
        M y=old|(e?nb:0);g.add(y|vb);++probes;
        if(!g.path(g.n-1))next.push_back(y);
        g.undo();
       }
      }
      g.undo();
      if(capacity(next,nsat)&&(s==6||g.res(hardpart,1)))dfs(s+1,j,used+c,next);
     }
     g.undo();
    }if(!t||timed)break;
   }
  }
 }
 bool seed(G J,double limit){
  hardpart=other=0;int cap=0;
  for(int i=0;i<7;++i){if(!J.a[i]||J.path(i))return true;
   cap+=7-pc(J.a[i]);fold[i]=0;for(int j=0;j<7;++j)if(i!=j&&!(J.a[i]&~(J.a[j]|b(j))))fold[i]|=b(j);}
  for(M t=F;t;){M c=J.component(t);t^=c;if(J.hard(c))hardpart=c;else other|=c;}
  if(!hardpart)return true;++seedct;budget=cap/2;g=J;g.add(0);
  masks.clear();cost.clear();
  for(M x=1;x<=F;++x)if(pc(x)<=6){
   g.add(x|W);if(!g.path(g.n-1)&&g.res(hardpart,1))masks.push_back(x);g.undo();}
  sort(masks.begin(),masks.end(),[](M x,M y){return pc(x)!=pc(y)?pc(x)<pc(y):x<y;});
  if(masks.empty()||7*pc(masks.front())>budget||!distinguishes(masks))return true;
  ++livect;for(M x:masks)cost.push_back(pc(x));
  for(M x:masks)for(M y:masks){
   int a=0,c=0;g.add(x|W);
   for(int e=0;e<2;++e)if(1+e+max(pc(x),pc(y))<=7){
    g.add(y|W|(e?b(8):0));if(!g.path(g.n-1)&&g.res(hardpart,1))a|=1<<e;g.undo();
    g.add(0);g.add(y|b(9)|(e?b(8):0));
    if(!g.path(g.n-1)&&g.res(hardpart,1))c|=1<<e;g.undo();g.undo();
   }
   g.undo();same[x][y]=a;cross[x][y]=c;
  }
  timed=false;end=chrono::steady_clock::now()+chrono::milliseconds(int(1000*limit));
  dfs(0,0,0,masks);return !timed;
 }
};
int main(int argc,char**argv){
 double sec=stod(argv[1]);string s;Search S;vector<string>pending;
 while(cin>>s){if(!S.seed(G::dec(s),sec))pending.push_back(s);}
 cout<<"seeds "<<S.seedct<<" within incidence budget "<<S.livect<<" tree nodes "<<S.visits
 <<" opposite single probes "<<S.probes<<" exact two-cop tests "<<S.leaves<<" hard small sides "<<S.hardleaves
 <<" labeled hard sides still packable after confined singles "<<S.hits.size()<<" pending "<<pending.size()<<endl;
 for(auto&x:pending)cout<<"P "<<x<<endl;for(auto&x:S.hits)cout<<"H "<<x<<endl;
}
'''
rows=[nx.to_graph6_bytes(g,header=False).decode().strip() for g in nx.graph_atlas_g() if len(g)==7]
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","-march=native","s.cpp","-o","s"],cwd=p,check=True)
    import time
    end=time.monotonic()+253
    pending=[]
    for i in range(0,len(rows),80):
        if time.monotonic()>end-5:
            print("Unstarted atlas offset",i,flush=True)
            break
        try:
            run=subprocess.run(["./s","0.28"],cwd=p,input="\n".join(rows[i:i+80]),text=True,
                               capture_output=True,timeout=end-time.monotonic(),check=True)
        except subprocess.TimeoutExpired:
            print("Incomplete batch, atlas offset",i,flush=True)
            break
        print("batch",i,run.stdout.replace("\nP "," ").strip(),flush=True)
        pending.extend(line[2:] for line in run.stdout.splitlines() if line.startswith("P "))
    if pending and time.monotonic()<end-3:
        for s in pending:
            if time.monotonic()>end-3:break
            run=subprocess.run(["./s",str(min(4,end-time.monotonic()-1))],cwd=p,input=s,text=True,
                               capture_output=True,timeout=12,check=True)
            print("retry",s,run.stdout.strip(),flush=True)
```
