```python
import itertools, subprocess, tempfile, time
from pathlib import Path
import networkx as nx

# Enumerate the neighborhood masks first. For an undecided edge inside N(u),
# grant the edge to the robber, but not to the cops. A cop win then eliminates
# *every* completion, even if the strategy is not stationary at u in the core.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using M=unsigned;using A=array<M,24>;
M B(int i){return 1u<<i;} M U(int n){return B(n)-1;}
int w(M x){return __builtin_popcount(x);}int id(M x){return __builtin_ctz(x);}
#define E(i,m) for(M _##i=(m);_##i;_##i&=_##i-1)if(int i=id(_##i);true)
void edge(A&a,int i,int j){a[i]|=B(j);a[j]|=B(i);}
void ext(A&a,int v,M x){a[v]=x;E(i,x)a[i]|=B(v);}
M comp(const A&a,M rem){M q=rem&-rem,s=q;while(q){int v=id(q);q&=q-1;M z=a[v]&rem&~s;s|=z;q|=z;}return s;}
bool cop1(const A&a,M s){while(s&(s-1)){M del=0;E(i,s){M t=a[i]&s;
 E(j,t)if(!(t&~(a[j]|B(j)))){del=B(i);break;}if(del)break;}
 if(!del)return false;s^=del;}return true;}
bool chain(const A&l,const A&r,int i,M no,int k){M c=l[i]&~no;if(k==1)return c;
 E(j,c)if(chain(l,r,j,no|r[i]|B(j),k-1))return true;return false;}
bool path6(const A&l,const A&r,int n){for(int i=0;i<n;++i)if(chain(l,r,i,B(i),5))return true;return false;}
bool one(const A&l,const A&r,int n,M rob){
 M s[24],z[24];for(int i=0;i<n;++i)s[i]=rob&~(l[i]|B(i));
 while(true){for(int i=0;i<n;++i){if(!s[i])return true;M v=s[i];E(j,s[i])v|=r[j];z[i]=v;}
 bool ch=false;for(int i=0;i<n;++i){M v=s[i];E(j,l[i]|B(i))v&=z[j];ch|=v!=s[i];s[i]=v;}
 if(!ch)return false;}
}
bool two(const A&l,const A&r,int n,M rob){
 M a[24],s[24][24],z[24][24],t[24][24];
 for(int i=0;i<n;++i)a[i]=l[i]|B(i);
 for(int i=0;i<n;++i)for(int j=0;j<=i;++j)s[i][j]=rob&~(a[i]|a[j]);
 while(true){for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
 M v=s[i][j];if(!v)return true;E(k,s[i][j])v|=r[k];z[i][j]=z[j][i]=v;}
 for(int i=0;i<n;++i)for(int j=0;j<n;++j){M v=rob;E(k,a[j])v&=z[i][k];t[i][j]=v;}
 bool ch=false;for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
 M v=s[i][j];E(k,a[i])v&=t[k][j];ch|=v!=s[i][j];s[i][j]=v;}
 if(!ch)return false;}
}
int h,d,f,amb;bool ff;set<string> answer;
string raw(const A&a,vector<int> p){string s(1,char(63+p.size()));int k=0,v=0;
 for(int j=1;j<(int)p.size();++j)for(int i=0;i<j;++i){
 v=v*2+!!(a[p[i]]&B(p[j]));if(++k==6){s+=char(63+v);v=k=0;}}
 if(k)s+=char(63+(v<<(6-k)));return s;}
string canon(const A&a,vector<M> cells){
 while(true){vector<M> nc;for(M c:cells){if(!(c&(c-1))){nc.push_back(c);continue;}map<string,M> split;
 E(i,c){string k;for(M t:cells)k+=char(w(a[i]&t));split[k]|=B(i);}for(auto&kv:split)nc.push_back(kv.second);}
 if(nc.size()==cells.size())break;cells.swap(nc);}
 int pos=-1,sz=100;for(int i=0;i<(int)cells.size();++i){int k=w(cells[i]);if(k>1&&k<sz){sz=k;pos=i;}}
 if(pos<0){vector<int> p;for(M c:cells)p.push_back(id(c));return raw(a,p);}
 M c=cells[pos],done=0;string res;E(i,c){bool twin=false;E(j,done)if(!((a[i]^a[j])&~(B(i)|B(j)))){twin=true;break;}
 if(twin)continue;done|=B(i);auto t=cells;t[pos]^=B(i);t.insert(t.begin()+pos,B(i));auto s=canon(a,t);
 if(res.empty()||s<res)res=s;}return res;
}
long long tuples=0,branches=0,games=0,outerP=0,outerS=0,outerPairs=0;
void outer(A a){
 vector<M> ms;M av=0;for(int i=0;i<h;++i)if(w(a[i])<amb)av|=B(i);
 for(M x=av;x;x=(x-1)&av)if(w(x)<amb){A q=a;ext(q,h+1,x|B(h));
 if(!path6(q,q,h+2)){++outerP;if(!two(q,q,h+2,U(h))){++outerS;ms.push_back(x);}}}
 int np=0;for(int i=0;i<(int)ms.size();++i)for(int j=i;j<(int)ms.size();++j){
 A q=a;ext(q,h+1,ms[i]|B(h));ext(q,h+2,ms[j]|B(h));bool ok=true;
 for(int k=0;k<h;++k)ok&=w(q[k])<=amb;
 if(ok&&!two(q,q,h+3,U(h))){++np;++outerPairs;}}
 if(np)cout<<"PAIR_SURVIVORS "<<np<<" core "<<canon(a,{U(h)})<<endl;
}
void solve(A l,A r){
 ++branches;
 for(int i=f+1;i<h;++i){int deg=w(l[i]);if(deg>d)return;
 if(deg==d){M x=r[i]&~l[i];E(j,x)r[j]^=B(i);r[i]=l[i];}}
 if(ff)for(int i=0;i<h;++i)for(int j=0;j<h;++j)
 if(i!=j && !(r[i]&~(l[j]|B(j))))return;
 if(path6(l,r,h))return;
 // Guard any vertex. Components are taken with *all* possible robber edges.
 for(int i=0;i<h;++i){M rem=U(h)&~(l[i]|B(i));bool survives=false;
 while(rem){M c=comp(r,rem);rem^=c;if(w(c)>=4&&!one(l,r,h,c)){survives=true;break;}
 // With asymmetric uncertain edges even a 2- or 3-vertex component might
 // resist one cop. In that case run the same exact test, not a size shortcut.
 if(w(c)<4&&!one(l,r,h,c)){survives=true;break;}}
 if(!survives)return;}
 ++games;if(two(l,r,h,U(h)))return;
 int best=-1,bi=-1,bj=-1;
 for(int i=f+1;i<h;++i){M z=(r[i]&~l[i])&~U(i+1);E(j,z){
 int score=10*(w(l[i])+w(l[j]))-w(r[i]&~l[i])-w(r[j]&~l[j]);if(score>best||bi<0){best=score;bi=i;bj=j;}}}
 if(bi<0){string s=canon(l,{U(h)});if(answer.insert(s).second){outer(l);cout<<"CORE "<<s<<endl;}return;}
 A q=r;q[bi]^=B(bj);q[bj]^=B(bi);solve(l,q);edge(l,bi,bj);solve(l,r);
}
struct Search{
 A a{};M hard,cc[16];int nc=0,sel[10];vector<M> ms;
 vector<vector<int>> pairval,autos;
 void grow(int t,int lo,M av,A l,A r,vector<int> const&stab,M hit){
  if(t==d){
   for(int i=0;i<nc;++i)if(!(cc[i]&hit))return;
   ++tuples;solve(l,r);return;}
  int v=f+1+t;
  for(int z=lo;z<(int)ms.size();++z){M x=ms[z];if(x&~av)continue;
   bool keep=true;for(int p:stab)if(autos[p][z]<z){keep=false;break;}if(!keep)continue;
   M req=x|B(f),may=req;
   for(int k=0;k<t;++k){int g=pairval[sel[k]][z];if(!g){keep=false;break;}
   if(g==2)req|=B(f+1+k);if(g&2)may|=B(f+1+k);}
   if(!keep||w(req)>d)continue;
   A ll=l,rr=r;ext(ll,v,req);ext(rr,v,may);
   M next=av;E(i,x)if(w(ll[i])==d)next^=B(i);
   for(int k=0;k<t;++k)if(w(ll[f+1+k])>d)keep=false;
   if(!keep)continue;
   vector<int> st;for(int p:stab)if(autos[p][z]==z)st.push_back(p);
   sel[t]=z;grow(t+1,z,next,ll,rr,st,hit|x);
  }
 }
 void run(A seed,M k){
  a=seed;hard=k;M av=0;
  for(int i=0;i<f;++i){if(ff&&!a[i])return;if(w(a[i])<d)av|=B(i);}
  for(M rem=U(f);rem;){M c=comp(a,rem);cc[nc++]=c;rem^=c;}
  for(M x=av;;x=(x-1)&av){
   if((x||!ff)&&w(x)<d){A q=a;ext(q,f+1,x|B(f));
   if(!path6(q,q,f+2)&&!one(q,q,f+2,hard))ms.push_back(x);}
   if(!x)break;}
  if(ms.empty())return;sort(ms.begin(),ms.end());
  M hit=0;for(auto x:ms)hit|=x;for(int i=0;i<nc;++i)if(!(cc[i]&hit))return;
  int m=ms.size();vector<int> p(f);for(int i=0;i<f;++i)p[i]=i;
  do{auto image=[&](M x){M y=0;E(i,x)y|=B(p[i]);return y;};
   if(image(hard)!=hard)continue;bool ok=true;
   for(int i=0;i<f&&ok;++i)ok=image(a[i])==a[p[i]];
   if(ok){vector<int> tr;bool diff=false;for(int j=0;j<m;++j){int k=lower_bound(ms.begin(),ms.end(),image(ms[j]))-ms.begin();tr.push_back(k);diff|=j!=k;}
   if(diff)autos.push_back(tr);}
  }while(next_permutation(p.begin(),p.end()));
  sort(autos.begin(),autos.end());autos.erase(unique(autos.begin(),autos.end()),autos.end());
  vector<int> st;for(int i=0;i<(int)autos.size();++i)st.push_back(i);
  pairval.assign(m,vector<int>(m));for(int i=0;i<m;++i)for(int j=i;j<m;++j){
   A q=a;ext(q,f+1,ms[i]|B(f));ext(q,f+2,ms[j]|B(f));int val=0;
   for(int e=0;e<=1;++e){if(e)edge(q,f+1,f+2);bool ok=true;
   for(int k=0;k<f+3;++k)ok&=w(q[k])<=d;
   if(ok&&!path6(q,q,f+3)&&!one(q,q,f+3,hard))val|=1<<e;}
   pairval[i][j]=pairval[j][i]=val;}
  grow(0,0,av,a,a,st,0);
 }
};
int main(int argc,char**argv){
 h=atoi(argv[1]);d=atoi(argv[2]);ff=atoi(argv[3]);f=h-d-1;amb=21-h;
 int z=0;A a{};while(cin>>a[0]){for(int j=1;j<f;++j)cin>>a[j];++z;
 if(!path6(a,a,f)){for(M rem=U(f);rem;){M c=comp(a,rem);rem^=c;if(!cop1(a,c)){Search s;s.run(a,c);}}}
 if(z%50==0)cout<<"progress "<<z<<" "<<tuples<<" "<<branches<<" "<<games<<" "<<answer.size()<<endl;}
 cout<<"DONE h d ff seeds tuples branches games cores outerP6free outerResist pairs "<<h<<" "<<d<<" "<<ff<<" "<<z<<" "<<tuples<<" "<<branches<<" "<<games<<" "<<answer.size()<<" "<<outerP<<" "<<outerS<<" "<<outerPairs<<endl;}
'''
atlas=nx.graph_atlas_g()
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/'a.cpp').write_text(src)
    subprocess.run(['g++','-O3','-std=c++17','a.cpp','-o','a'],cwd=p,check=True)
    for h,d,ff,limit in [(14,7,1,125),(14,6,1,125)]:
        f=h-d-1
        gs=[g for g in atlas if len(g)==f and max(dict(g.degree()).values())<=d and min(dict(g.degree()).values())>=1]
        gs.sort(key=lambda g:(-g.number_of_edges(),nx.to_graph6_bytes(g,header=False)))
        data=''.join(' '.join(str(sum(1<<j for j in g[i])) for i in range(f))+'\n' for g in gs)
        start=time.monotonic()
        try:
            q=subprocess.run(['./a',str(h),str(d),str(ff)],cwd=p,input=data,text=True,capture_output=True,timeout=limit,check=True)
            out=q.stdout
        except subprocess.TimeoutExpired as e:
            out=(e.stdout or b'').decode()+'TIME LIMIT'
        print('branch',h,d,'seed inputs',len(gs),'seconds',round(time.monotonic()-start,1),
              '\n'+'\n'.join(s for s in out.splitlines() if not s.startswith('progress'))+
              '\nlast progress '+str([s for s in out.splitlines() if s.startswith('progress')][-2:]),flush=True)
```
