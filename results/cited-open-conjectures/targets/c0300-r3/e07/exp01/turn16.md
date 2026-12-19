```python
from collections import Counter
from pathlib import Path
import base64, zlib, shutil, subprocess, tempfile
import networkx as nx

# Independently audit the smaller catalogs on which the order-32 cut and
# adjacent-square reductions depend. Start with K1 and K2 only: the
# previously reported counts and graph6 strings are not generator inputs.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#if __has_include(<boost/graph/boyer_myrvold_planar_test.hpp>)
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
#define NATIVE_PLAN 1
#endif
using namespace std;
using U=uint32_t;using G=array<U,24>;using K=array<int,3>;
using L=vector<G>;using P=vector<K>;using C=array<int,24>;
U b(int i){return U(1)<<i;} U full(int n){return b(n)-1;}
int w(U s){return __builtin_popcount(s);} int v(U s){return __builtin_ctz(s);}
void edge(G&g,int i,int j){g[i]|=b(j);g[j]|=b(i);}
void send(const G&g,int n){for(int i=0;i<n;i++)cout<<" "<<g[i];cout<<endl;}
bool planar(const G&g,int n){
#ifdef NATIVE_PLAN
 boost::adjacency_list<boost::vecS,boost::vecS,boost::undirectedS> h(n);
 for(int i=0;i<n;i++)for(U s=g[i]&full(i);s;s&=s-1)boost::add_edge(i,v(s),h);
 return boost::boyer_myrvold_planarity_test(h);
#else
 cout<<"P";send(g,n);int x;cin>>x;return x;
#endif
}
string canon(const G&g,int n,C c={},int nc=1){
 array<pair<int,int>,24> sig;
 while(nc<n){
  for(int i=0;i<n;i++){
   array<int,3> a={};int j=0;for(U s=g[i];s;s&=s-1)a[j++]=c[v(s)]+1;
   sort(a.begin(),a.end());sig[i]={((c[i]*25+a[0])*25+a[1])*25+a[2],i};
  }
  sort(sig.begin(),sig.begin()+n);
  int z=0,last=-1;for(int i=0;i<n;i++){
   if(sig[i].first!=last){last=sig[i].first;++z;}c[sig[i].second]=z-1;
  }
  if(z==nc)break;nc=z;
 }
 if(nc==n){
  string key(3*n,0);
  for(int i=0;i<n;i++){int j=3*c[i];for(U s=g[i];s;s&=s-1)key[j++]=c[v(s)]+1;
   sort(key.begin()+3*c[i],key.begin()+3*c[i]+3);}
  return key;
 }
 int sz[24]={},cell=-1;for(int i=0;i<n;i++)sz[c[i]]++;
 for(int i=0;i<nc;i++)if(sz[i]>1&&(cell<0||sz[i]<sz[cell]))cell=i;
 string best;for(int i=0;i<n;i++)if(c[i]==cell){
  C x=c;x[i]=nc;auto k=canon(g,n,x,nc+1);if(best.empty()||k<best)best=move(k);
 }
 return best;
}
struct Oracle{
 const G&g;unordered_map<U,int> mem;
 int f(U s){
  if(!s)return 0;auto it=mem.find(s);if(it!=mem.end())return it->second;
  int i=v(s);for(U q=s;q;q&=q-1){int j=v(q);if(w(s&g[j])<=1){i=j;break;}}
  U t=s^b(i),h=t&g[i];int z=1+f(t&~h);if(w(h)>1)z=max(z,f(t));mem[s]=z;return z;
 }
};
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
struct Stop{};long long ticks=0;
void tick(){if(!(++ticks%4096)&&sec()>225)throw Stop();}
bool possible(K z){
 int n=z[0],k=z[1],D=z[2];
 if(n==1)return k==1&&D==3;
 if(n==2)return k==1&&D==4;
 if(n<3||k>=n||3*n>8*k||D<0||(n-D)%2||D>min(n+2,4*k-n+2)||D<8-n)return false;
 if(3*n==8*k&&2*D>n)return false;
 return true;
}
map<K,L> catalogs;L emptyL;
const L& cat(K);
map<array<int,7>,vector<P>> pt;
const vector<P>& parts(int n,int k,int D,int count,K lo){
 auto [it,ins]=pt.try_emplace({n,k,D,count,lo[0],lo[1],lo[2]});auto&out=it->second;
 if(!ins)return out;
 if(!n){if(!D&&!k)out.push_back({});return out;}
 if(count<=0||D<=0||3*n>8*k)return out;
 for(int m=lo[0];m<=n;m++)for(int a=(3*m+7)/8;a<=k;a++)for(int d=1;d<=min(m+2,D);d++){
  K z={m,a,d};if(z<lo||!possible(z))continue;
  for(const P&r:parts(n-m,k-a,D-d,count-1,z)){
   P p={z};p.insert(p.end(),r.begin(),r.end());out.push_back(move(p));
  }
 }
 return out;
}
struct Job{
 int n,k,D,d,m,e,h;L&out;unordered_set<string> keys;
 void accept(G g){
  for(int i=0;i<n;i++)if(w(g[i])==d){
   int a=0;for(U s=g[i];s;s&=s-1)a+=w(g[v(s)])-1;
   if(a<e)return;
  }
  if(keys.insert(canon(g,n)).second&&planar(g,n))out.push_back(g);
 }
 void attach(G R,const vector<U>&cs){
  tick();U must=0,twice=0,once=0,ports=0;vector<int> stubs;
  int need=0;
  for(int i=0;i<m;i++){int z=w(R[i]);if(z<3){
   ports|=b(i);if(z==2)once|=b(i);if(z<d)must|=b(i);
   if(z+1<d)twice|=b(i);need+=max(0,d-z);
   if(d==3)for(int j=z;j<3;j++)stubs.push_back(i);
  }}
  if(need>e)return;Oracle a{R,{}};U V=full(m);
  if(d==3){
   if(stubs.size()!=6||a.f(V&~ports)>k-3)return;
   set<array<U,3>> done;
   do{
    array<U,3>S;bool ok=true;
    for(int j=0;j<3;j++){int x=stubs[2*j],y=stubs[2*j+1];
     if(x==y||(R[x]&b(y))){ok=false;break;}S[j]=b(x)|b(y);}
    if(!ok||S[0]>S[1]||S[1]>S[2]||!done.insert(S).second)continue;
    int opt=max(h+1,3+a.f(V&~ports));
    for(int i=0;i<3;i++)opt=max(opt,2+a.f(V&~(S[i]|S[(i+1)%3])));
    if(opt!=k)continue;
    G g=R;for(int i=0;i<3;i++){edge(g,m,m+i+1);for(U q=S[i];q;q&=q-1)edge(g,m+i+1,v(q));}
    accept(g);
   }while(next_permutation(stubs.begin(),stubs.end()));
   return;
  }
  vector<U> options[3];options[0]={0};
  for(U q=ports;q;q&=q-1){int i=v(q);options[1].push_back(b(i));
   for(U s=ports&full(i)&~R[i];s;s&=s-1)options[2].push_back(b(i)|b(v(s)));}
  for(int l=1;l<=2;l++){
   int r=e-l;if(d==1?r!=0:(r<1||r>l))continue;
   for(U x:options[l])for(U y:options[r]){
    tick();U z=x|y;if((l==r&&x>y)||(once&x&y)||(must&~z)||(twice&~(x&y)))continue;
    bool ok=true;for(U c:cs)if(!(c&z))ok=false;if(!ok)continue;
    if(d==2&&(3*(m-w(z))>8*(k-2)||max(h+1,2+a.f(V&~z))!=k))continue;
    G g=R;edge(g,m,m+1);for(U q=x;q;q&=q-1)edge(g,m+1,v(q));
    if(d==2){edge(g,m,m+2);for(U q=y;q;q&=q-1)edge(g,m+2,v(q));}
    accept(g);
   }
  }
 }
 void assemble(const P&p,int i,int off,int lo,G g,vector<U>cs){
  if(i==(int)p.size()){attach(g,cs);return;}
  K z=p[i];const L&L0=cat(z);cs.push_back(full(z[0])<<off);
  for(int j=lo;j<(int)L0.size();j++){
   for(int a=0;a<z[0];a++)g[off+a]=L0[j][a]<<off;
   assemble(p,i+1,off+z[0],i+1<(int)p.size()&&p[i+1]==z?j:0,g,cs);
  }
 }
 void run(){
  for(d=D?1:3;d<=(D?2:3);d++){
   m=n-d-1;if(m<=0||3*m>8*(k-1))continue;
   for(e=d==1?1:d*(d-1);e<=2*d;e++)
    for(h=k-1;h>=max((3*m+7)/8,k-d);h--){
     if(d==1&&h!=k-1)continue;
     int dr=D-3-d+2*e;
     for(const P&p:parts(m,h,dr,e,{1,0,0}))assemble(p,0,0,0,{},{});
    }
  }
 }
};
const L& cat(K z){
 if(!possible(z))return emptyL;auto [it,fresh]=catalogs.try_emplace(z);
 L&out=it->second;if(!fresh)return out;
 int n=z[0];if(n<=2){G g={};if(n==2)edge(g,0,1);out.push_back(g);return out;}
 Job j{n,z[1],z[2],0,0,0,0,out,{}};j.run();return out;
}
int main(){
 try{for(int n:{8,16,24}){
  int total=0;for(int d=0;2*d<=n;d+=2){
   const auto&L0=cat({n,3*n/8,d});total+=L0.size();
   for(const auto&g:L0){cout<<"H "<<n<<" "<<d;send(g,n);}
  }
  cout<<"DONE "<<n<<" "<<total<<" seconds "<<sec()<<endl;
 }}catch(Stop&){cout<<"TIME "<<sec()<<endl;}
}
'''

def graph(A):
    g=nx.empty_graph(len(A))
    g.add_edges_from((i,j) for i in g for j in range(i) if A[i]>>j&1)
    return g

def unpack(s):
    return [nx.from_graph6_bytes(t) for t in zlib.decompress(base64.b85decode(s)).splitlines()]

B=nx.cycle_graph(8)
B.add_edges_from([(0,4),(3,7)])
ref={8:[B],16:unpack("c-mFWI|_g>5QO1AmzvpCi4ejVJb>8QdjG}+AHgZ6_=``+kjn&-79+9B_N22qijWC|BVO=cmtUQ4VZ<vmv#%1}ZAmSJ3Wb12*!%(t3nJ4"),
     24:unpack("c-obc!488U42JJ}sjr9*5@I^z!7Lsy*<N7pe_18V4vS8KQ~AG^zlCWDI!opb;vE7r0eny#3dxggTVw&(%k=6Sk`l!9#&|n#ObKh&nh3FkSeC?H-XHO|lYI0cb!dyTCBis3$EyD4<;$xZu)C<@_v;VlzemkKAOHDOzZ>(^y7{=uex=g?cKzq%gS1}pu?#*JX++omf+VCo2Rt%#75rlSaDt~i2Tp!?iQ%~Z8yFeORs")}
found={8:[],16:[],24:[]}
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"cores.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    cp=subprocess.run([cc,"-std=c++17","-O3",str(path/"cores.cpp"),"-o",str(path/"cores")],
                      capture_output=True,text=True,timeout=45)
    if cp.returncode:
        raise RuntimeError(cp.stderr[-2000:])
    with subprocess.Popen([str(path/"cores")],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as p:
        for line in p.stdout:
            s=line.split()
            if s[0]=="P":
                print(int(nx.check_planarity(graph(list(map(int,s[1:]))))[0]),file=p.stdin,flush=True)
            elif s[0]=="H":
                n,d=map(int,s[1:3])
                g=graph(tuple(map(int,s[3:])))
                assert nx.is_connected(g) and nx.check_planarity(g)[0] and not any(nx.triangles(g).values())
                assert max(map(len,nx.find_cliques(nx.complement(g))))==3*n//8
                assert all(2<=v<=3 for _,v in g.degree()) and sum(3-v for _,v in g.degree())==d
                found[n].append(g)
            elif s[0]=="DONE":
                n=int(s[1])
                matches=[[i for i,h in enumerate(ref[n]) if nx.is_isomorphic(g,h)] for g in found[n]]
                assert all(len(a)==1 for a in matches)
                assert sorted(a[0] for a in matches)==list(range(len(ref[n])))
                print(line.strip(),"verified bijection to earlier catalog, by deficit",
                      dict(sorted(Counter(3*n-2*g.number_of_edges() for g in found[n]).items())),flush=True)
            else:
                print(line.strip(),flush=True)
        assert p.wait()==0
```
