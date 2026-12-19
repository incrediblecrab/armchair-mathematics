```python
from pathlib import Path
import tempfile, subprocess, networkx as nx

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
using M=unsigned;
M b(int i){return 1u<<i;}
int pc(M x){return __builtin_popcount(x);}
int ix(M x){return __builtin_ctz(x);}
M pop(M&x){M z=x&-x;x^=z;return z;}
struct G{
 int n=0; M a[20]{};
 M F()const{return b(n)-1;}
 void add(M x){a[n]=x;while(x)a[ix(pop(x))]|=b(n);++n;}
 void undo(){--n;M x=a[n];while(x)a[ix(pop(x))]^=b(n);a[n]=0;}
 M comp(M m)const{M s=m&-m,r=s;while(r){M z=0;while(r)z|=a[ix(pop(r))];r=z&m&~s;s|=r;}return s;}
 bool hard(M m)const{while(m){M s=comp(m);m^=s;
  while(s&(s-1)){M k=0,t=s;while(t&&!k){M i=pop(t),y=a[ix(i)]&s;
   while(y){M j=pop(y);if(!(a[ix(i)]&s&~(a[ix(j)]|j))){k=i;break;}}}
   if(!k)return true;s^=k;}
 }return false;}
 bool path(int u)const{M U=a[u],ii=U;while(ii){int i=ix(pop(ii));M A=a[i],jj=A&~(U|b(u));
  while(jj){int j=ix(pop(jj));M B=a[j],kk=B&~(U|A|b(i)|b(u));
   while(kk){int k=ix(pop(kk));M C=a[k],l=U&~(A|B|C),r=C&~(U|A|B),f=F()&~(U|A|B|C);
    while(l){M e=a[ix(pop(l))];if((e&f)||(r&~e))return true;}
    while(r)if(a[ix(pop(r))]&f)return true;
   }
  }
 }return false;}
 bool res(M F,int k)const{
  M N[20],s[20][20],r[20][20],t[20][20];int nj=k==1?1:n;
  for(int i=0;i<n;++i)N[i]=a[i]|b(i);
  for(int i=0;i<n;++i)for(int j=0;j<nj;++j)if(!(s[i][j]=F&~(N[i]|(k==1?0:N[j]))))return false;
  for(;;){
   for(int i=0;i<n;++i)for(int j=0;j<nj;++j){M x=s[i][j],m=x;while(x)m|=a[ix(pop(x))];r[i][j]=m;}
   for(int i=0;i<n;++i)for(int j=0;j<nj;++j){M x=k==1?1:N[j],m=F;while(x&&m)m&=r[i][ix(pop(x))];t[i][j]=m;}
   bool ch=false;for(int i=0;i<n;++i)for(int j=0;j<nj;++j){M x=N[i],m=s[i][j];while(x&&m)m&=t[ix(pop(x))][j];
    if(!m)return false;ch|=m!=s[i][j];s[i][j]=m;}if(!ch)return true;
  }
 }
 using P=array<M,20>;
 string enc(const P&p)const{string s(1,63+n);int acc=0,k=0;for(int j=1;j<n;++j)for(int i=0;i<j;++i){
  acc=acc*2+!!(a[ix(p[j])]&p[i]);if(++k==6){s+=char(63+acc);k=acc=0;}
 }if(k)s+=char(63+(acc<<(6-k)));return s;}
 void can(P p,int q,string&best)const{for(;;){int old=q;for(int t=0;t<q&&q<n;++t){P np{};int z=0;
  for(int i=0;i<q;++i){M x=p[i];if(!(x&(x-1))){np[z++]=x;continue;}
   M bins[20]={},u=0;while(x){M c=pop(x);int k=pc(a[ix(c)]&p[t]);bins[k]|=c;u|=b(k);}while(u)np[z++]=bins[ix(pop(u))];}
  if(z!=q){p=np;q=z;break;}}if(old==q)break;}
  if(q==n){auto s=enc(p);if(best.empty()||s<best)best=s;return;}
  int k=-1;for(int i=0;i<q;++i)if(pc(p[i])>1&&(k<0||pc(p[i])<pc(p[k])))k=i;
  M x=p[k];while(x){M c=pop(x),t=x;while(t){M v=pop(t);if(!((a[ix(v)]^a[ix(c)])&~(v|c)))x^=v;}
   P np=p;for(int j=q;j>k+1;--j)np[j]=p[j-1];np[k]=c;np[k+1]=p[k]^c;can(np,q+1,best);}
 }
 string key()const{P p{};p[0]=F();string s;can(p,1,s);return s;}
 static G dec(string s){G g;int k=0;for(int j=0;j<s[0]-63;++j){M x=0;for(int i=0;i<j;++i,++k)
  if((s[1+k/6]-63)>>(5-k%6)&1)x|=b(i);g.add(x);}return g;}
};
constexpr int m=7,d=7,h=15;
constexpr M F=127;
struct Search{
 G g,base;M hardcomp,comp2;vector<M>X;int L,sel[d];vector<signed char>opt;
 vector<array<unsigned char,128>> aut;
 set<string> found;
 unsigned long long visits=0,games=0,seeds=0,live=0;
 bool timed=false;
 chrono::steady_clock::time_point end;
 int pair(int i,int j){auto&o=opt[i*L+j];if(o>=0)return o;
  G t=base; M P=X[i],Q=X[j];t.add(P|b(m));o=0;
  for(M k=Q;k;)if(pc(t.a[ix(pop(k))])>=d)return 0;
  for(int e=0;e<2;++e)if(1+e+max(pc(P),pc(Q))<=d){
   t.add(Q|b(m)|(e?b(m+1):0));if(!t.path(t.n-1)&&t.res(hardcomp,1))o|=1<<e;t.undo();
  }return o;
 }
 bool ordered(int s)const{
  for(int j=1;j<s;++j)if(sel[j-1]==sel[j]){
   int i=m+j,k=i+1;M z=(g.a[i]^g.a[k])&~(b(i)|b(k));
   if(z&&(g.a[i]&(z&-z)))return false;
  }return true;
 }
 void dfs(int s,const vector<int>&pool,const vector<int>&group,M touched){
  if(timed)return;
  if((++visits&65535)==0&&chrono::steady_clock::now()>end){timed=true;return;}
  if(!ordered(s))return;
  M sat=0,all=g.F();for(int i=0;i<g.n;++i)if(pc(g.a[i])==d)sat|=b(i);
  M needs=0,ban=0;bool last=s==d-1;
  for(M u=(s==d||last?all:sat);u;){M i=pop(u);for(M v=all^i;v;){M j=pop(v);
   if(!(g.a[ix(i)]&~(g.a[ix(j)]|j))){
    if(!last||(sat&i))return;
    needs|=i;ban|=j;
   }
  }}
  if(s==d){
   if(g.comp(all)!=all)return;
   for(int i=0;i<h;++i)if(!g.hard(all&~(g.a[i]|b(i))))return;
   ++games;if(g.res(all,2))found.insert(g.key());return;
  }
  if(last){
   for(int i=0;i<g.n;++i){M safe=all&~(g.a[i]|b(i));
    if(!g.hard(safe))ban|=b(i);
    for(int j=0;j<i;++j)if(!(safe&~(g.a[j]|b(j))))ban|=b(i)|b(j);
   }
   if((needs&ban)||(b(m)&ban))return;
  }
  vector<int>legal;vector<M>forced,maybe;M cov=0,dist[7]{};
  for(int j:pool){M x=X[j],must=0,may=0;if((x&(sat|ban))||((needs&F)&~x))continue;
   bool ok=true;for(int i=0;i<s;++i){M z=b(m+1+i);int p=pair(sel[i],j);
    if(!p||(p==2&&((sat|ban)&z))){ok=false;break;}if(p==2)must|=z;if(p==3&&!(z&(sat|ban)))may|=z;
   }
   M req=needs&~(F|b(m));if(req&~(must|may))continue;must|=req;may&=~req;
   if(!ok||1+pc(x)+pc(must)>d)continue;legal.push_back(j);forced.push_back(must);maybe.push_back(may);cov|=x;
   for(M z=x;z;)dist[ix(pop(z))]|=F^x;
  }
  if(legal.empty()||!(hardcomp&(touched|cov))||(comp2&&!(comp2&(touched|cov))))return;
  for(int i=0;i<m;++i)for(M z=F&~(dist[i]|b(i));z;){M j=pop(z);if(!(g.a[i]&~(g.a[ix(j)]|j)))return;}
  while(!legal.empty()&&!timed){
   int j=legal.back();M x=X[j],must=forced.back(),may=maybe.back();bool minimal=true;vector<int>stab;
   for(int p:group){M z=aut[p][x];if(z<x){minimal=false;break;}if(z==x)stab.push_back(p);}
   if(minimal){sel[s]=j;for(M t=may;;t=(t-1)&may){M z=x|b(m)|must|t;if(pc(z)<=d){g.add(z);
    if(s<2||(!g.path(g.n-1)&&(last||g.res(hardcomp,1))))dfs(s+1,legal,stab,touched|x);g.undo();}if(!t||timed)break;}}
   legal.pop_back();forced.pop_back();maybe.pop_back();
  }
 }
 bool seed(G J,double sec){
  for(int i=0;i<m;++i)if(!J.a[i]||J.path(i))return true;
  hardcomp=0;comp2=0;for(M t=F;t;){M c=J.comp(t);t^=c;if(J.hard(c)){assert(!hardcomp);hardcomp=c;}else comp2|=c;}
  if(!hardcomp)return true;++seeds;J.add(0);g=base=J;X.clear();M U=0;
  for(int i=0;i<m;++i)if(pc(g.a[i])<d)U|=b(i);
  for(M x=U;x;x=(x-1)&U)if(pc(x)<d){g.add(x|b(m));if(!g.path(g.n-1)&&g.res(hardcomp,1))X.push_back(x);g.undo();}
  if(X.empty())return true;++live;L=X.size();opt.assign(L*L,-1);
  array<int,m>p; iota(p.begin(),p.end(),0);aut.clear();
  do{
   bool ok=true;for(int i=0;i<m&&ok;++i)for(int j=0;j<i;++j)
    if(!!(J.a[i]&b(j))!=!!(J.a[p[i]]&b(p[j]))){ok=false;break;}
   if(!ok)continue;array<unsigned char,128>t{};for(M x=1;x<=F;++x)t[x]=t[x&(x-1)]|b(p[ix(x)]);aut.push_back(t);
  }while(next_permutation(p.begin(),p.end()));
  vector<int>group(aut.size()-1),pool(L);iota(group.begin(),group.end(),1);iota(pool.begin(),pool.end(),0);
  timed=false;end=chrono::steady_clock::now()+chrono::milliseconds(int(sec*1000));dfs(0,pool,group,0);return !timed;
 }
};
int main(int argc,char**argv){
 double sec=argc>1?stod(argv[1]):3;Search S;string row;vector<string>miss;
 while(cin>>row){if(!S.seed(G::dec(row),sec)){miss.push_back(row);cout<<"pending "<<row<<endl;}}
 cout<<"actual core degree 7 at order 15: seeds "<<S.seeds<<" usable "<<S.live<<" visits "<<S.visits
 <<" exact two-cop tests "<<S.games<<" pending "<<miss.size()<<" distinct "<<S.found.size()<<endl;
 for(auto&s:S.found)cout<<s<<endl;
}
'''
rows=[nx.to_graph6_bytes(g,header=False).decode().strip() for g in nx.graph_atlas_g() if len(g)==7]
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"q.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","q.cpp","-o","q"],cwd=p,check=True)
    subprocess.run(["./q","4"],cwd=p,input="\n".join(rows),text=True,timeout=265,check=True)
```
