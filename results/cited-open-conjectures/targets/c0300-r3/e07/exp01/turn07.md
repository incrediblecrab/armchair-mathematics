```python
import base64, zlib, tempfile, subprocess, shutil
from pathlib import Path
from collections import Counter
from itertools import combinations
from functools import cache
from fractions import Fraction
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.card import CardEnc
from pysat.solvers import Solver

# Split the census by girth. Absence of a square is inherited by every
# residual. In this branch a leaf's two attachment sites have distance
# at least three, and different leaves cannot use the same site.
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
#include <boost/graph/boyer_myrvold_planar_test.hpp>
#include <boost/graph/adjacency_list.hpp>
#define NATIVE_PLANAR 1
#endif
using namespace std;
using U=uint32_t;using G=array<U,32>;using K=array<int,3>;using L=vector<G>;
U b(int i){return U(1)<<i;} U F(int n){return n==32?~U(0):b(n)-1;}
int w(U s){return __builtin_popcount(s);} int v(U s){return __builtin_ctz(s);}
void edge(G&g,int i,int j){g[i]|=b(j);g[j]|=b(i);}
void send(const G&g,int n){for(int i=0;i<n;i++)cout<<" "<<g[i];cout<<endl;}
bool planar(const G&g,int n){
#ifdef NATIVE_PLANAR
 boost::adjacency_list<boost::vecS,boost::vecS,boost::undirectedS> h(n);
 for(int i=0;i<n;i++)for(U s=g[i]&F(i);s;s&=s-1)boost::add_edge(i,v(s),h);
 return boost::boyer_myrvold_planarity_test(h);
#else
 cout<<"P";send(g,n);int r;cin>>r;return r;
#endif
}
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
struct Stop{}; long long ticks=0;
void tick(){if(!(++ticks%4096)&&sec()>218)throw Stop();}
using Col=array<int,32>;
string canon(const G&g,int n,Col c={},int nc=1){
 array<pair<int,int>,32> a;
 while(nc<n){
  for(int i=0;i<n;i++){
   array<int,3> t={};int j=0;for(U s=g[i];s;s&=s-1)t[j++]=c[v(s)]+1;
   sort(t.begin(),t.end());a[i]={((c[i]*33+t[0])*33+t[1])*33+t[2],i};
  }
  sort(a.begin(),a.begin()+n);
  int cc=0,old=-1;for(int i=0;i<n;i++){if(a[i].first!=old){cc++;old=a[i].first;}c[a[i].second]=cc-1;}
  if(cc==nc)break;nc=cc;
 }
 if(nc==n){string key(3*n,0);
  for(int i=0;i<n;i++){int j=3*c[i];for(U s=g[i];s;s&=s-1)key[j++]=1+c[v(s)];
   sort(key.begin()+3*c[i],key.begin()+3*c[i]+3);}
  return key;
 }
 int cnt[32]={};for(int i=0;i<n;i++)cnt[c[i]]++;
 int k=-1;for(int j=0;j<nc;j++)if(cnt[j]>1&&(k<0||cnt[j]<cnt[k]))k=j;
 string best;for(int i=0;i<n;i++)if(c[i]==k){auto t=c;t[i]=nc;auto ans=canon(g,n,t,nc+1);
 if(best.empty()||ans<best)best=move(ans);}return best;
}
struct Oracle{
 const G&g; unordered_map<U,int> mem;
 int f(U s){if(!s)return 0;auto it=mem.find(s);if(it!=mem.end())return it->second;
 int i=v(s);for(U q=s;q;q&=q-1){int j=v(q);if(w(g[j]&s)<=1){i=j;break;}}
 U t=s^b(i),h=g[i]&t;int z=1+f(t&~h);if(w(h)>1)z=max(z,f(t));mem[s]=z;return z;}
};
bool possible(int n,int a,int D){
 if(n==1)return a==1&&D==3;
 return n>=2&&a>=1&&a<n&&3*n<=8*a&&D>=1&&D<=min(n+2,4*a-n+2)
 &&(n-D)%2==0&&(n<4||3*D>=20-n);
}
map<K,L> catalogs;set<pair<int,int>> seeds;L emptyL;
const L& cat(int,int,int);
using P=vector<K>;
map<array<int,7>,vector<P>> ptab;
const vector<P>& parts(int n,int a,int D,int count,K lo){
 auto [it,ins]=ptab.try_emplace({n,a,D,count,lo[0],lo[1],lo[2]});auto &out=it->second;
 if(!ins)return out;if(!n){if(!a&&!D)out.push_back({});return out;}
 if(count<=0||D<=0||3*n>8*a)return out;
 for(int m=lo[0];m<=n;m++)for(int k=(3*m+7)/8;k<=a;k++)for(int d=1;d<=min(m+2,D);d++){
  K z={m,k,d};if(z<lo||!possible(m,k,d))continue;
  for(auto &t:parts(n-m,a-k,D-d,count-1,z)){P p={z};p.insert(p.end(),t.begin(),t.end());out.push_back(move(p));}}
 sort(out.begin(),out.end(),[](auto&x,auto&y){return x.size()>y.size();});return out;
}
struct Job{
 int n,k,D;L&out;int d,e,m,h;unordered_set<string> seen;
 void accept(G g){
  for(int i=0;i<n;i++)if(w(g[i])==d){
   int t=0;for(U s=g[i];s;s&=s-1)t+=w(g[v(s)])-1;
   if(t<e)return;
  }
  if(!seen.insert(canon(g,n)).second||!planar(g,n))return;
  out.push_back(g);if(n==32){cout<<"H "<<D;send(g,n);}
 }
 void attach(G R,const vector<U>& cs){
  tick();U ports=0,must=0;
  for(int i=0;i<m;i++){int deg=w(R[i]);if(deg<d-1)return;
   if(deg<3)ports|=b(i);if(deg<d)must|=b(i);}
  if(w(ports)<e||w(must)>e)return;
  U all=F(m);Oracle a{R,{}};
  if(d>=2 && d+a.f(all&~ports)>k)return;
  vector<U> opt[3];opt[0]={0};
  for(U s=ports;s;s&=s-1){int i=v(s);opt[1].push_back(b(i));
   for(U q=ports&F(i);q;q&=q-1){int j=v(q);
    if(!(R[i]&b(j))&&!(R[i]&R[j]))opt[2].push_back(b(i)|b(j));}}
  if(d==3){
   if(w(must)!=6||w(ports)!=6||a.f(all&~ports)>k-3)return;
   for(U x:opt[2])for(U y:opt[2])if(x<y&&!(x&y)){
    U z=ports&~(x|y);if(y>=z||find(opt[2].begin(),opt[2].end(),z)==opt[2].end())continue;
    if(a.f(all&~(x|y))>k-2||a.f(all&~(x|z))>k-2||a.f(all&~(y|z))>k-2)continue;
    G g=R;int j=m;for(U S:{x,y,z}){++j;edge(g,m,j);for(;S;S&=S-1)edge(g,j,v(S));}accept(g);
   }
   return;
  }
  for(int l=1;l<=2;l++){int r=e-l;
   if(d==1?r!=0:(r<1||r>l))continue;
   for(U x:opt[l])for(U y:opt[r]){
    tick();U z=x|y;if((x&y)||(l==r&&x>y)||(must&~z))continue;
    bool ok=true;for(U c:cs)if(!(c&z))ok=false;if(!ok)continue;
    if(d==2&&(3*(m-w(z))>8*(k-2)||max(h+1,2+a.f(all&~z))!=k))continue;
    G g=R;edge(g,m,m+1);for(U s=x;s;s&=s-1)edge(g,m+1,v(s));
    if(d==2){edge(g,m,m+2);for(U s=y;s;s&=s-1)edge(g,m+2,v(s));}
    accept(g);
   }
  }
 }
 void assemble(const P&p,int i,int off,int lo,G g,vector<U> cs){
  if(i==(int)p.size()){attach(g,cs);return;}
  K z=p[i];const L& L0=cat(z[0],z[1],z[2]);cs.push_back(F(z[0])<<off);
  for(int j=lo;j<(int)L0.size();j++){
   for(int t=0;t<z[0];t++)g[off+t]=L0[j][t]<<off;
   assemble(p,i+1,off+z[0],i+1<(int)p.size()&&p[i+1]==z?j:0,g,cs);
  }
 }
 void run(){
  for(d=D?1:3;d<=(D?2:3);d++){
   m=n-d-1;if(m<=0)continue;
   for(e=d==1?1:d*(d-1);e<=2*d;e++)
    for(h=k-1;h>=max((3*m+7)/8,k-d);h--){
     if((d==1||d==3)&&h!=k-1)continue;
     int dr=D-3-d+2*e;
     for(const P&p:parts(m,h,dr,e,{1,0,0}))assemble(p,0,0,0,{},{});
    }
  }
 }
};
const L& cat(int n,int k,int D){
 K z={n,k,D};auto it=catalogs.find(z);if(it!=catalogs.end())return it->second;
 if(seeds.count({n,k})||(!possible(n,k,D)&&!(n==32&&k==12&&D==0)))return emptyL;
 L &out=catalogs[z];if(n==1){out.push_back({});return out;}
 if(n==2){if(k==1&&D==4){G g={};edge(g,0,1);out.push_back(g);}return out;}
 Job j{n,k,D,out,0,0,0,0,{}};j.run();
 if(n>=25)cout<<"C "<<n<<" "<<k<<" "<<D<<" "<<out.size()<<" "<<sec()<<endl;
 return out;
}
int main(){
 int N;cin>>N;for(int i=0;i<N;i++){int n,k,keep;cin>>n>>k>>keep;seeds.insert({n,k});
  if(keep){G g={};int d=3*n;for(int j=0;j<n;j++){cin>>g[j];d-=w(g[j]);}catalogs[{n,k,d}].push_back(g);}}
 try{
  for(int D=0;D<=18;D+=2)cat(32,12,D);
  cout<<"DONE "<<sec()<<endl;
 }catch(Stop&){cout<<"TIME "<<sec()<<" catalog keys started "<<catalogs.size()<<endl;}
}
'''

def unpack(s):
    return [nx.from_graph6_bytes(t) for t in zlib.decompress(base64.b85decode(s)).splitlines()]

B = nx.cycle_graph(8)
B.add_edges_from([(0,4),(3,7)])
seeds = [B] + unpack("c-mFWI|_g>5QO1AmzvpCi4ejVJb>8QdjG}+AHgZ6_=``+kjn&-79+9B_N22qijWC|BVO=cmtUQ4VZ<vmv#%1}ZAmSJ3Wb12*!%(t3nJ4") + unpack("c-obc!488U42JJ}sjr9*5@I^z!7Lsy*<N7pe_18V4vS8KQ~AG^zlCWDI!opb;vE7r0eny#3dxggTVw&(%k=6Sk`l!9#&|n#ObKh&nh3FkSeC?H-XHO|lYI0cb!dyTCBis3$EyD4<;$xZu)C<@_v;VlzemkKAOHDOzZ>(^y7{=uex=g?cKzq%gS1}pu?#*JX++omf+VCo2Rt%#75rlSaDt~i2Tp!?iQ%~Z8yFeORs")
def squarefree(g):
    return all(len(g[u].keys() & g[v].keys()) <= 1 for u,v in combinations(g,2))
def graph(A):
    g=nx.empty_graph(len(A))
    g.add_edges_from((i,j) for i in g for j in range(i) if A[i]>>j&1)
    return g
def g6(g):
    return nx.to_graph6_bytes(g,header=False).strip().decode()

hosts=[]
print("girth >=5 tight connected seeds",dict(Counter(len(g) for g in seeds if squarefree(g))),flush=True)
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"sqfree.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    cp=subprocess.run([cc,"-std=c++17","-O2",str(path/"sqfree.cpp"),"-o",str(path/"sqfree")],
                      capture_output=True,text=True,timeout=45)
    if cp.returncode:
        raise RuntimeError(cp.stderr[-2500:])
    with subprocess.Popen([str(path/"sqfree")],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as p:
        print(len(seeds),file=p.stdin)
        for g in seeds:
            keep=squarefree(g)
            print(len(g),3*len(g)//8,int(keep),
                  *([sum(1<<j for j in g[i]) for i in range(len(g))] if keep else []),file=p.stdin)
        p.stdin.flush()
        for line in p.stdout:
            s=line.split()
            if s[0]=="P":
                print(int(nx.check_planarity(graph(list(map(int,s[1:]))))[0]),file=p.stdin,flush=True)
            elif s[0]=="H":
                hosts.append(tuple(map(int,s[2:])))
            else:
                print(line.strip(),flush=True)
        assert p.wait()==0

def maximal(g):
    for u,v in combinations([i for i in g if g.degree(i)<3],2):
        if g.has_edge(u,v) or g[u].keys() & g[v].keys():
            continue
        h=g.copy()
        h.add_edge(u,v)
        if nx.check_planarity(h)[0]:
            return False
    return True

def test(A):
    G=graph(A)
    assert nx.is_connected(G) and nx.check_planarity(G)[0] and squarefree(G)
    assert max(dict(G.degree()).values())<=3 and not any(nx.triangles(G).values())
    sets=[sum(1<<v for v in c) for c in nx.find_cliques(nx.complement(G))]
    assert max(m.bit_count() for m in sets)==12
    ms=[m for m in sets if m.bit_count()==12]
    M=((np.array(ms,dtype=np.uint64)[None,:]>>np.arange(32,dtype=np.uint64)[:,None])&1).astype(np.uint8)
    rows=[int.from_bytes(np.packbits(r,bitorder="little").tobytes(),"little") for r in M]
    def separate(w):
        aw=max(sum(w[i] for i in G if m>>i&1) for m in sets)
        assert min(w)>=0 and 8*aw<3*sum(w)
        print("COUNTEREXAMPLE graph6",g6(G),"integer weights",w,"alpha_w",aw,
              "comparison",8*aw,3*sum(w),flush=True)
    with Solver(name="g3",bootstrap_with=CardEnc.atleast(list(range(1,33)),6).clauses) as sat:
        for i,j in combinations(range(32),2):
            c=rows[i]&rows[j]
            if c:
                for k in range(j+1,32):
                    if c&rows[k]:
                        sat.add_clause([~i,~j,~k])
        if sat.solve():
            T=[x-1 for x in sat.get_model() if 1<=x<=32][:6]
            separate([4+int(i in T) for i in G])
            return False
    order=np.random.default_rng(42).permutation(len(ms))
    for k in sorted({min(len(ms),t) for t in (160,640,len(ms))}):
        js=order[:k]
        C=M[:,js]
        lp=linprog(np.zeros(k),A_eq=C,b_eq=[3/8]*32,method="highs-ds")
        if lp.status==2:
            continue
        assert lp.success
        ix=np.flatnonzero(lp.x>1e-10)
        C=C[:,ix]
        p=[Fraction(float(lp.x[i])).limit_denominator(10**8) for i in ix]
        def good():
            return min(p)>=0 and sum(p)==1 and all(sum(a for a,b in zip(p,r) if b)==Fraction(3,8) for r in C)
        if not good():
            import sympy as sp
            x,free=sp.Matrix(C.tolist()).gauss_jordan_solve(sp.Matrix([sp.Rational(3,8)]*32))
            assert not free.rows
            p=[Fraction(int(xi.p),int(xi.q)) for xi in x]
        assert good()
        print("balanced",g6(G),"12-sets",len(ms),"support",len(p),flush=True)
        return True
    AM=((np.array(sets,dtype=np.uint64)[:,None]>>np.arange(32,dtype=np.uint64)[None,:])&1)
    lp=linprog([0]*32+[1],A_ub=np.column_stack([AM,-np.ones(len(sets))]),b_ub=np.zeros(len(sets)),
               A_eq=[[1]*32+[0]],b_eq=[1],method="highs-ds")
    assert lp.success
    separate([max(0,round(float(z)*10**12)) for z in lp.x[:32]])
    return False

maxhosts=[A for A in hosts if maximal(graph(A))]
print("girth >=5 connected tight hosts",len(hosts),"edge-maximal in original class",len(maxhosts),
      "by deficit",dict(Counter(sum(3-r.bit_count() for r in A) for A in maxhosts)),flush=True)
print("exact balance certified",sum(test(A) for A in maxhosts),flush=True)
```
