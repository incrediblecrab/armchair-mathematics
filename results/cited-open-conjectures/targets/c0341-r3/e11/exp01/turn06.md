```python
import shutil, subprocess, tempfile
from pathlib import Path

# Compute a closure of full, integral triangle laws under gluing. A law
# survives a round only if EVERY matching rooted block extends it, with
# every other face using a law from the preceding round.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using V=array<int,5>;
using Tri=array<int,3>;
using Key=array<int,7>;
struct Bits{
 U a=0,b=0;
 void add(int i){if(i<64)a|=U(1)<<i;else b|=U(1)<<(i-64);}
 int size()const{return __builtin_popcountll(a)+__builtin_popcountll(b);}
 Bits operator&(Bits z)const{return {a&z.a,b&z.b};}
};
Bits all,compat[6][126]; int masks[126],joint[126][126];
using Dom=array<Bits,7>;
int sig(int a,int b,int c){return (a*6+b)*6+c;}
int lut[216][8][5];
struct Law{Tri ids;int id;};
vector<Law> roots[216];vector<Key> keys;map<Key,int> ids;
void init(){
 int N=0;for(int x=0;x<512;x++)if(__builtin_popcount(x)==4){masks[N]=x;all.add(N++);}
 assert(N==126);for(int i=0;i<N;i++)for(int j=0;j<N;j++){
  int r=joint[i][j]=__builtin_popcount(masks[i]&masks[j]);
  for(int q=1;q<=5;q++)if(q-1<=4-r&&4-r<=q)compat[q][i].add(j);
 }
 for(int a=1;a<=5;a++)for(int b=1;b<=5;b++)for(int c=1;c<=5;c++){
  int z=sig(a,b,c);set<array<int,4>> seen;
  for(int j=0;j<N;j++)for(int h=0;h<N;h++){
   int u=joint[0][j],v=joint[0][h],w=joint[j][h],t=__builtin_popcount(masks[0]&masks[j]&masks[h]);
   int d=a+u-4,e=b+v-4,f=c+w-4;
   if(min({d,e,f})<0||max({d,e,f})>1||!seen.insert({u,v,w,t}).second)continue;
   array<pair<int,int>,3> pp{{{a,u},{b,v},{c,w}}};sort(pp.begin(),pp.end());
   Key key{pp[0].first,pp[1].first,pp[2].first,pp[0].second,pp[1].second,pp[2].second,t};
   auto [it,ins]=ids.emplace(key,keys.size());if(ins)keys.push_back(key);
   int id=it->second;lut[z][d+2*e+4*f][t]=id;roots[z].push_back({{0,j,h},id});
  }
 }
}
struct Entry{bool ok;U cuts;};
bool valid(const V&p,int m,int g){
 int e=0,o=999;
 for(int i=0;i<m;i++){int a=2*p[i],b=g-a;if(a<1||b<1)return false;
  int E=min(e+a,o+b),O=min(o+a,e+b);e=E;o=O;}
 return o>=g;
}
vector<Entry> table(vector<int> cyc,int n){
 int m=cyc.size(),len=1;for(int i=0;i<m;i++)len*=5;
 vector<Entry> out(len);
 for(int j=0;j<len;j++){
  int x=j;V p{};for(int i=0;i<m;i++){p[i]=1+x%5;x/=5;}
  U cuts=0;bool ok=valid(p,m,11);
  if(ok)for(int c=0;c<(1<<(n+1));c++){
   V s=p;for(int i=0;i<m;i++)s[i]-=((2*c>>cyc[i])^(2*c>>cyc[(i+1)%m]))&1;
   if(valid(s,m,9))cuts|=U(1)<<c;
  }
  out[j]={ok,cuts};
 }
 return out;
}
struct Core{int N;vector<pair<int,int>> E;vector<Tri> faces;set<string> lib;};
struct Star{int id;U up,dn;V pre,suf;};
vector<vector<int>> autos(const Core&C){
 int ei[7][7];for(auto &a:ei)fill(a,a+7,-1);
 for(int i=0;i<(int)C.E.size();i++){auto [u,v]=C.E[i];ei[u][v]=ei[v][u]=i;}
 vector<int>P(C.N);iota(P.begin(),P.end(),0);vector<vector<int>> A;
 do{vector<int> a;for(auto [u,v]:C.E)a.push_back(ei[P[u]][P[v]]);
  if(*min_element(a.begin(),a.end())>=0)A.push_back(a);
 }while(next_permutation(P.begin(),P.end()));
 return A;
}
Core bip(int n){
 Core C{};C.N=n+2;
 for(int i=0;i<n;i++)C.E.push_back({i,(i+1)%n});
 for(int j:{n,n+1})for(int i=0;i<n;i++){
  C.E.push_back({j,i});C.faces.push_back({j,i,(i+1)%n});}
 auto aut=autos(C);vector<vector<Entry>> A,B,D;vector<pair<int,int>> diag;
 vector<int>P(n);iota(P.begin(),P.end(),0);auto R=table(P,n);
 for(int i=0;i<n;i++){
  A.push_back(table({i,(i+1)%n,n},n));B.push_back(table({i,(i+1)%n,n+1},n));
  for(int j=i+2;j<n;j++)if(!(i==0&&j==n-1)){
   diag.push_back({i,j});D.push_back(table({i,n,j,n+1},n));}
 }
 vector<V> words(R.size());
 for(int id=0;id<(int)words.size();id++){int x=id;
  for(int i=0;i<n;i++){words[id][i]=1+x%5;x/=5;}}
 for(int id=0;id<(int)words.size();id++){
  const V&r=words[id];if(!R[id].ok)continue;bool canon=true;
  for(int t=0;t<n;t++)for(int d:{1,-1}){V v=r;
   for(int i=0;i<n;i++)v[i]=r[(t+d*i+2*n)%n];if(v<r)canon=false;}
  if(!canon)continue;
  vector<Star> stars;
  for(int j=0;j<(int)words.size();j++){
   const V&s=words[j];Star w{};w.id=j;w.up=w.dn=R[id].cuts;bool ok=true;
   for(int i=0;i<n;i++){
    int h=r[i]-1+5*((s[(i+1)%n]-1)+5*(s[i]-1));
    if(!A[i][h].ok){ok=false;break;} w.up&=A[i][h].cuts;w.dn&=B[i][h].cuts;
   }
   if(!ok)continue;
   for(int l=0;l<(int)diag.size();l++){auto [u,v]=diag[l];w.pre[l]=s[u]-1+5*(s[v]-1);
    w.suf[l]=25*((s[v]-1)+5*(s[u]-1));}
   stars.push_back(w);
  }
  for(int i=0;i<(int)stars.size();i++)for(int j=i;j<(int)stars.size();j++){
   const auto &a=stars[i],&b=stars[j];U cuts=a.up&b.dn;bool ok=true;
   for(int l=0;l<(int)diag.size();l++){const auto &v=D[l][a.pre[l]+b.suf[l]];
    if(!v.ok){ok=false;break;}cuts&=v.cuts;}
   if(ok&&!cuts){string s;for(auto v:{r,words[a.id],words[b.id]})for(int u=0;u<n;u++)s+=char('0'+v[u]);
    string best=s;for(const auto &p:aut){string z;for(int u:p)z+=s[u];best=min(best,z);}C.lib.insert(best);}
  }
 }
 return C;
}
Core tetra(){
 Core C{};C.N=4;
 for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){C.E.push_back({i,j});
  for(int h=j+1;h<4;h++)C.faces.push_back({i,j,h});}
 auto aut=autos(C);
 for(int id=0;id<15625;id++){
  int x=id,q[4][4]={};string s;
  for(auto [u,v]:C.E){int z=1+x%5;x/=5;q[u][v]=q[v][u]=z;s+=char('0'+z);}
  bool ok=true;for(auto f:C.faces){auto [u,v,w]=f;V p{q[u][v],q[v][w],q[w][u]};if(!valid(p,3,11))ok=false;}
  if(ok)for(auto &t:aut){string z;for(int u:t)z+=s[u];if(z<s){ok=false;break;}}
  if(ok)C.lib.insert(s);
 }
 return C;
}
struct Face{Tri f,q;int z,vm;};
int N,q[7][7],ans[7];vector<Face> fs;
vector<int> watch[7];vector<char> safe;bool risky[216];
int faceid(const Face&f){
 auto [u,v,w]=f.f;int a=ans[u],b=ans[v],c=ans[w];
 int x=f.q[0]+joint[a][b]-4,y=f.q[1]+joint[a][c]-4,z=f.q[2]+joint[b][c]-4;
 assert(min({x,y,z})>=0&&max({x,y,z})<=1);
 int t=__builtin_popcount(masks[a]&masks[b]&masks[c]);
 return lut[f.z][x+2*y+4*z][t];
}
void setup(const Core&C,const string&s){
 N=C.N;for(auto &r:q)fill(r,r+7,0);for(auto &v:watch)v.clear();fs.clear();
 for(int i=0;i<(int)C.E.size();i++){auto [u,v]=C.E[i];q[u][v]=q[v][u]=s[i]-'0';}
 for(auto f:C.faces){auto [u,v,w]=f;Tri t{q[u][v],q[u][w],q[v][w]};int z=sig(t[0],t[1],t[2]);
  if(risky[z])for(int j:f)watch[j].push_back(fs.size());
  fs.push_back({f,t,z,(1<<u)|(1<<v)|(1<<w)});
 }
}
bool dfs(int todo,Dom d){
 if(!todo)return true;
 int i=-1,best=999;
 for(int m=todo;m;m&=m-1){int u=__builtin_ctz(m),s=d[u].size();if(s<best){best=s;i=u;}}
 if(!best)return false;todo^=1<<i;
 for(int half=0;half<2;half++)for(U bits=half?d[i].b:d[i].a;bits;bits&=bits-1){
  int c=64*half+__builtin_ctzll(bits);ans[i]=c;bool ok=true;
  for(int j:watch[i])if(!(fs[j].vm&todo)&&!safe[faceid(fs[j])]){ok=false;break;}
  if(!ok)continue;Dom a=d;
  for(int m=todo;m;m&=m-1){int u=__builtin_ctz(m),l=q[i][u];if(l){
   a[u]=a[u]&compat[l][c];if(!(a[u].a|a[u].b)){ok=false;break;}}}
  if(ok&&dfs(todo,a))return true;
 }
 return false;
}
bool extend(int fi,const Law&l){
 if(!safe[l.id])return false;
 const Face&f=fs[fi];int todo=((1<<N)-1)^f.vm;Dom d;d.fill(all);
 for(int j=0;j<3;j++){int u=f.f[j],c=l.ids[j];ans[u]=c;
  for(int v=0;v<N;v++)if(q[u][v])d[v]=d[v]&compat[q[u][v]][c];}
 if(!dfs(todo,d))return false;
 for(int u=0;u<N;u++)for(int v=u+1;v<N;v++)if(q[u][v]){
  int delta=4-joint[ans[u]][ans[v]];assert(q[u][v]-1<=delta&&delta<=q[u][v]);}
 for(int j=0;j<3;j++)assert(ans[f.f[j]]==l.ids[j]);
 for(auto &t:fs)assert(safe[faceid(t)]);
 return true;
}
void refresh(){
 fill(risky,risky+216,false);
 for(int z=0;z<216;z++)for(auto &l:roots[z])if(!safe[l.id])risky[z]=true;
}
vector<char> step(const vector<Core>&cs,int count,bool first){
 refresh();auto next=safe;int miss=0,ok=0;
 for(int h=0;h<count;h++)for(auto &s:cs[h].lib){
  setup(cs[h],s);
  for(int i=0;i<(int)fs.size();i++)for(auto &l:roots[fs[i].z]){
   if(!safe[l.id])continue;
   if(extend(i,l))ok++;else{next[l.id]=false;miss++;}
  }
 }
 int lost=0;for(int i=0;i<(int)safe.size();i++)if(safe[i]&&!next[i]){
  lost++;if(first){cout<<"removed";for(int a:keys[i])cout<<" "<<a;cout<<"\n";}}
 cout<<"round verified extensions "<<ok<<" failed rooted instances "<<miss<<" new removed law orbits "<<lost<<endl;
 return next;
}
void centers(const vector<Core>&cs,bool example){
 refresh();
 for(auto &C:cs){int passed=0,fail=0;
  for(auto &s:C.lib){setup(C,s);bool ok=false;
   for(auto &l:roots[fs[0].z])if(extend(0,l)){ok=true;break;}
   if(ok){passed++;if(example&&s=="111243321155431"){
    cout<<"example "<<s<<" terminal four-set bitmasks";for(int i=0;i<N;i++)cout<<" "<<masks[ans[i]];cout<<endl;}}
   else{if(fail<12)cout<<"unresolved center "<<N<<" "<<s<<endl;fail++;}
  }
  cout<<"center vertices "<<C.N<<" exact passes "<<passed<<" misses "<<fail<<endl;
 }
}
int main(){
 init();vector<Core> cs{bip(4),bip(5),tetra()};for(auto&C:cs)cout<<"core "<<C.N<<" orbits "<<C.lib.size()<<endl;
 safe.assign(keys.size(),true);safe=step(cs,2,true);
 cout<<"stars with bipyramid/oct leaves:"<<endl;centers(cs,true);
 cout<<"universal recursive test, now also allowing K4 as leaves:"<<endl;
 for(int r=1;r<=16;r++){
  cout<<"closure round "<<r<<" ";auto next=step(cs,3,false);
  if(next==safe){cout<<"fixed point"<<endl;centers(cs,false);break;}
  safe=next;
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    f=Path(td)/"closure.cpp"; f.write_text(src)
    exe=str(Path(td)/"closure")
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(f),"-o",exe],check=True)
    try:
        p=subprocess.run([exe],capture_output=True,text=True,timeout=265)
        print(p.stdout,end=""); print(p.stderr,end="")
        p.check_returncode()
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b"").decode(),end="")
        print("Time limit; only the completed phases above count.")
```
