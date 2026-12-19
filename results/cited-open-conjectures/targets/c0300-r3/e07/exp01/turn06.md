```python
import base64, zlib, tempfile, subprocess, shutil, pathlib, time, warnings
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
from math import lcm
from functools import cache
from itertools import combinations
from pysat.card import CardEnc
from pysat.solvers import Solver

# Native canonical augmentation, with a NetworkX planarity fallback.
# Every positive-deficit connected component is reconstructed at a
# minimum-degree vertex; among such vertices minimize the number of
# attachments of the deleted star. This is only an isomorphism pruning.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#if __has_include(<boost/graph/boyer_myrvold_planar_test.hpp>)
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
#define BOOST_PLAN 1
#endif
using namespace std;
using U=uint32_t;
using G=array<U,32>;
using K=array<int,3>;
using L=vector<G>;
U bit(int i){return U(1)<<i;}
U full(int n){return n==32?~U(0):bit(n)-1;}
int cnt(U x){return __builtin_popcount(x);}
int idx(U x){return __builtin_ctz(x);}
void edge(G&g,int i,int j){g[i]|=bit(j);g[j]|=bit(i);}
void send(const G&g,int n){for(int i=0;i<n;i++)cout<<" "<<g[i];cout<<endl;}
bool planar(const G&g,int n){
#ifdef BOOST_PLAN
 using namespace boost;
 adjacency_list<vecS,vecS,undirectedS> h(n);
 for(int i=0;i<n;i++)for(U s=g[i]&full(i);s;s&=s-1)add_edge(i,idx(s),h);
 return boyer_myrvold_planarity_test(h);
#else
 cout<<"P";send(g,n);int v;cin>>v;return v;
#endif
}
long long visits=0;
auto beginT=chrono::steady_clock::now();
double seconds(){return chrono::duration<double>(chrono::steady_clock::now()-beginT).count();}
struct Stop{};
void tick(){if((++visits&8191)==0 && seconds()>218)throw Stop();}
using C=array<int,32>;
string canon(const G&g,int n,C c,int nc){
 array<pair<int,int>,32> keys;
 while(nc<n){
  for(int i=0;i<n;i++){
   int a[3]={0,0,0},j=0;
   for(U s=g[i];s;s&=s-1)a[j++]=c[idx(s)]+1;
   if(a[0]>a[1])swap(a[0],a[1]);if(a[1]>a[2])swap(a[1],a[2]);if(a[0]>a[1])swap(a[0],a[1]);
   keys[i]={(((c[i]*33+a[0])*33+a[1])*33+a[2]),i};
  }
  sort(keys.begin(),keys.begin()+n);
  int cc=0,old=-1;
  for(int i=0;i<n;i++){if(keys[i].first!=old){old=keys[i].first;cc++;}c[keys[i].second]=cc-1;}
  if(nc==cc)break;
  nc=cc;
 }
 if(nc==n){
  string key(3*n,char(0));
  for(int i=0;i<n;i++){
   int p=3*c[i];for(U s=g[i];s;s&=s-1)key[p++]=char(1+c[idx(s)]);
   sort(key.begin()+3*c[i],key.begin()+3*c[i]+3);
  }
  return key;
 }
 int sizes[32]={};for(int i=0;i<n;i++)sizes[c[i]]++;
 int cell=-1;
 for(int j=0;j<nc;j++)if(sizes[j]>1 && (cell<0||sizes[j]<sizes[cell]))cell=j;
 string best;
 for(int i=0;i<n;i++)if(c[i]==cell){
  C b=c;b[i]=nc;string k=canon(g,n,b,nc+1);
  if(best.empty()||k<best)best=move(k);
 }
 return best;
}
struct Oracle{
 const G&g;unordered_map<U,int> memo;
 int f(U s){
  if(!s)return 0;
  auto it=memo.find(s);if(it!=memo.end())return it->second;
  int i=idx(s);
  for(U t=s;t;t&=t-1){int j=idx(t);if(cnt(g[j]&s)<=1){i=j;break;}}
  U t=s^bit(i),h=g[i]&t;
  int a=1+f(t&~h);if(cnt(h)>1)a=max(a,f(t));
  memo[s]=a;return a;
 }
};
bool poss(int n,int k,int D){
 if(n==1)return k==1&&D==3;
 return n>=2 && 3*n<=8*k && k<n && D>=1 && D<=min(n+2,4*k-n+2)
     && !((D-n)&1) && (n==2||D>=8-n);
}
map<K,L> catalogs;
set<pair<int,int>> seeded;
L emptyL;
const L& cat(int,int,int);
using Parts=vector<K>;
map<array<int,7>,vector<Parts>> pcache;
const vector<Parts>& parts(int n,int k,int D,int p,K lo){
 array<int,7> key={n,k,D,p,lo[0],lo[1],lo[2]};
 auto res=pcache.emplace(key,vector<Parts>{});
 auto& out=res.first->second;if(!res.second)return out;
 if(!n){if(!k&&!D)out.push_back({});return out;}
 if(!p||D<=0||3*n>8*k)return out;
 for(int m=lo[0];m<=n;m++)
  for(int a=(3*m+7)/8;a<=k;a++)
   for(int b=1;b<=min(D,m+2);b++){
    K z={m,a,b};if(z<lo||!poss(m,a,b))continue;
    for(auto& tail:parts(n-m,k-a,D-b,p-1,z)){
     Parts P={z};P.insert(P.end(),tail.begin(),tail.end());out.push_back(move(P));
    }
   }
 sort(out.begin(),out.end(),[](const Parts&a,const Parts&b){return a.size()>b.size();});
 return out;
}
struct Job{
 int n,k,D,d,e,h,m;L&out;unordered_set<string> seen;
 void accept(G&g){
  for(int i=0;i<n;i++)if(cnt(g[i])==d){
   int b=0;for(U s=g[i];s;s&=s-1)b+=cnt(g[idx(s)])-1;
   if(b<e)return;
  }
  auto key=canon(g,n,{},1);
  if(!seen.insert(move(key)).second||!planar(g,n))return;
  out.push_back(g);
  if(n==32){cout<<"H "<<D;send(g,n);}
 }
 void attach(G R,const vector<U>& comps){
  tick();U must=0,twice=0,one=0;vector<int> ports,stubs;
  int need=0;
  for(int i=0;i<m;i++){int v=cnt(R[i]);if(v<3){
    ports.push_back(i);if(v==2)one|=bit(i);
    if(v<d){must|=bit(i);need+=d-v;}if(v+1<d)twice|=bit(i);
    if(d==3)for(int j=v;j<3;j++)stubs.push_back(i);
  }}
  if(need>e)return;
  Oracle a{R,{}};
  if(d==3){
   if(stubs.size()!=6)return;
   set<array<U,3>> done;
   do {
    array<U,3> S;bool ok=true;
    for(int j=0;j<3;j++){int u=stubs[2*j],v=stubs[2*j+1];
     if(u==v||(R[u]&bit(v))){ok=false;break;}S[j]=bit(u)|bit(v);}
    if(!ok||S[0]>S[1]||S[1]>S[2]||!done.insert(S).second)continue;
    U all=S[0]|S[1]|S[2];
    if(a.f(full(m)&~all)>k-3)continue;
    for(int i=0;i<3;i++)if(a.f(full(m)&~(S[i]|S[(i+1)%3]))>k-2)ok=false;
    if(!ok)continue;
    G g=R;for(int j=0;j<3;j++){edge(g,m,m+j+1);for(U t=S[j];t;t&=t-1)edge(g,idx(t),m+j+1);}
    accept(g);
   }while(next_permutation(stubs.begin(),stubs.end()));
   return;
  }
  array<vector<U>,3> opt;opt[0]={0};
  for(int v:ports){opt[1].push_back(bit(v));for(int w:ports)if(w<v&&!(R[v]&bit(w)))opt[2].push_back(bit(v)|bit(w));}
  for(int l=1;l<=2;l++){
   int r=e-l;if((d==1&&r!=0)||(d==2&&(r<1||r>l)))continue;
   for(U x:opt[l])for(U y:opt[r]){
    tick();U z=x|y;
    if((l==r&&x>y)||(one&x&y)||(must&~z)||(twice&~(x&y)))continue;
    bool ok=true;for(U c:comps)if(!(z&c))ok=false;if(!ok)continue;
    if(d==2 && (3*(m-cnt(z))>8*(k-2)||max(h+1,2+a.f(full(m)&~z))!=k))continue;
    G g=R;edge(g,m,m+1);
    for(U t=x;t;t&=t-1)edge(g,idx(t),m+1);
    if(d==2){edge(g,m,m+2);for(U t=y;t;t&=t-1)edge(g,idx(t),m+2);}
    accept(g);
   }
  }
 }
 void assemble(const Parts&P,int at,int off,int lo,G g,vector<U> comps){
  if(at==(int)P.size()){attach(g,comps);return;}
  K z=P[at];auto& l=cat(z[0],z[1],z[2]);
  comps.push_back(full(z[0])<<off);
  for(int i=lo;i<(int)l.size();i++){
   for(int j=0;j<z[0];j++)g[off+j]=l[i][j]<<off;
   assemble(P,at+1,off+z[0],at+1<(int)P.size()&&P[at+1]==z?i:0,g,comps);
  }
 }
 void run(){
  for(d=(D?1:3);d<=(D?2:3);d++){
   m=n-d-1;if(m<=0)continue;
   for(e=(d==1?1:d*(d-1));e<=2*d;e++)
    for(h=k-1;h>=max((3*m+7)/8,k-d);h--){
     if(d==3&&h!=k-1)continue;
     int dr=D-3-d+2*e;
     for(auto&P:parts(m,h,dr,e,{1,0,0}))assemble(P,0,0,0,{},{});
    }
  }
 }
};
const L& cat(int n,int k,int D){
 K z={n,k,D};auto it=catalogs.find(z);if(it!=catalogs.end())return it->second;
 if(seeded.count({n,k})||(!poss(n,k,D)&&!(n==32&&k==12&&D==0)))return emptyL;
 L&out=catalogs[z];
 if(n==1){out.push_back({});return out;}
 if(n==2){if(k==1&&D==4){G g={};edge(g,0,1);out.push_back(g);}return out;}
 Job job{n,k,D,0,0,0,0,out,{}};job.run();
 if(n>=25)cout<<"C "<<n<<" "<<k<<" "<<D<<" "<<out.size()<<" "<<seconds()<<endl;
 return out;
}
int main(){
 int N;cin>>N;for(int z=0;z<N;z++){
  int n,k;cin>>n>>k;G g={};int D=3*n;for(int i=0;i<n;i++){cin>>g[i];D-=cnt(g[i]);}
  seeded.insert({n,k});catalogs[{n,k,D}].push_back(g);
 }
 try{
  for(int D:{0,2,4,6,8,10,12,14,16})cat(32,12,D);
  cout<<"DONE"<<endl;
 }catch(Stop&){cout<<"TIME "<<seconds()<<" completed catalogs "<<catalogs.size()<<" calls "<<visits<<endl;}
}
'''

def unpack(s):
    return [nx.from_graph6_bytes(t) for t in zlib.decompress(base64.b85decode(s)).splitlines()]

B=nx.cycle_graph(8)
B.add_edges_from([(0,4),(3,7)])
seeds=[B]+unpack("c-mFWI|_g>5QO1AmzvpCi4ejVJb>8QdjG}+AHgZ6_=``+kjn&-79+9B_N22qijWC|BVO=cmtUQ4VZ<vmv#%1}ZAmSJ3Wb12*!%(t3nJ4")+unpack("c-obc!488U42JJ}sjr9*5@I^z!7Lsy*<N7pe_18V4vS8KQ~AG^zlCWDI!opb;vE7r0eny#3dxggTVw&(%k=6Sk`l!9#&|n#ObKh&nh3FkSeC?H-XHO|lYI0cb!dyTCBis3$EyD4<;$xZu)C<@_v;VlzemkKAOHDOzZ>(^y7{=uex=g?cKzq%gS1}pu?#*JX++omf+VCo2Rt%#75rlSaDt~i2Tp!?iQ%~Z8yFeORs")
def graph(A):
    G=nx.empty_graph(len(A))
    G.add_edges_from((i,j) for i in G for j in range(i) if A[i]>>j&1)
    return G
def g6(A):
    return nx.to_graph6_bytes(graph(A),header=False).strip().decode()

hosts=[]
with tempfile.TemporaryDirectory() as td:
    path=pathlib.Path(td)
    (path/"census.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    if not cc:
        print("No native compiler; native census not run.")
    else:
        cp=subprocess.run([cc,"-std=c++17","-O2",str(path/"census.cpp"),"-o",str(path/"census")],
                          capture_output=True,text=True,timeout=50)
        if cp.returncode:
            print(cp.stderr[-2000:])
        else:
            with subprocess.Popen([str(path/"census")],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as p:
                print(len(seeds),file=p.stdin)
                for g in seeds:
                    print(len(g),3*len(g)//8,*(sum(1<<j for j in g[i]) for i in range(len(g))),file=p.stdin)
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

def maximal(A):
    for i,j in combinations([v for v,r in enumerate(A) if r.bit_count()<3],2):
        if A[i]>>j&1 or A[i]&A[j]:
            continue
        g=graph(A)
        g.add_edge(i,j)
        if nx.check_planarity(g)[0]:
            return False
    return True

def test(A):
    G=graph(A)
    assert nx.is_connected(G) and nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
    @cache
    def best(s):
        if not s:
            return 0
        b=s&-s;t=s^b
        return max(best(t),1+best(t&~A[b.bit_length()-1]))
    def walk(s,m):
        if not s:
            yield m
            return
        b=s&-s;t=s^b;u=t&~A[b.bit_length()-1]
        if best(s)==best(t):
            yield from walk(t,m)
        if best(s)==1+best(u):
            yield from walk(u,m|b)
    V=(1<<32)-1
    assert best(V)==12
    ms=list(walk(V,0))
    M=((np.array(ms,dtype=np.uint64)[None,:]>>np.arange(32,dtype=np.uint64)[:,None])&1).astype(np.uint8)
    rows=[int.from_bytes(np.packbits(r,bitorder="little").tobytes(),"little") for r in M]
    def separate(w):
        @cache
        def aw(s):
            if not s:
                return 0
            b=s&-s;t=s^b;i=b.bit_length()-1
            return max(aw(t),w[i]+aw(t&~A[i]))
        z=aw(V)
        assert min(w)>=0 and 8*z<3*sum(w)
        print("COUNTEREXAMPLE graph6",g6(A),"weights",w,"alpha_w",z,"comparison",8*z,3*sum(w),flush=True)
    with Solver(name="g3",bootstrap_with=CardEnc.atleast(list(range(1,33)),6).clauses) as sat:
        for i,j in combinations(range(32),2):
            c=rows[i]&rows[j]
            if c:
                for k in range(j+1,32):
                    if c&rows[k]:
                        sat.add_clause([~i,~j,~k])
        if sat.solve():
            T=[x-1 for x in sat.get_model() if 1<=x<=32][:6]
            separate([4+int(i in T) for i in range(32)])
            return
    js=np.random.default_rng(123).permutation(len(ms))
    for k in sorted({min(len(ms),t) for t in (128,512,len(ms))}):
        C=M[:,js[:k]]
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
        return len(ms),[(ms[js[i]],a) for i,a in zip(ix,p)]
    lp=linprog([0]*32+[1],A_ub=np.column_stack([M.T,-np.ones(len(ms))]),b_ub=np.zeros(len(ms)),
               A_eq=[[1]*32+[0]],b_eq=[1],bounds=[(-1,1)]*32+[(None,None)],method="highs-ds")
    assert lp.success
    w=[round(float(t)*10**12) for t in lp.x[:32]]
    shift=1+2*sum(map(abs,w))
    separate([t+shift for t in w])

saturated=[A for A in hosts if maximal(A)]
print("generated by deficit",dict(Counter(sum(3-r.bit_count() for r in A) for A in hosts)),
      "edge-maximal",len(saturated),flush=True)
print("packed edge-maximal graph6",base64.b85encode(zlib.compress("\n".join(map(g6,saturated)).encode(),9)).decode(),flush=True)
stats=Counter()
for i,A in enumerate(saturated):
    ans=test(A)
    if ans is None:
        break
    n,c=ans
    stats[n]+=1
    if i==0:
        d=lcm(*(x.denominator for _,x in c))
        print("certificate",g6(A),d,[(f"{m:08x}",int(x*d)) for m,x in c],flush=True)
print("exact balance certified; distribution of number of 12-sets",dict(stats),flush=True)
```
