```python
from pathlib import Path
from itertools import combinations
from functools import cache
from collections import Counter, defaultdict
from fractions import Fraction
import tempfile, subprocess, shutil, warnings, base64, zlib
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.card import CardEnc
from pysat.solvers import Solver

# Enumerate edge-maximal hosts with a simple 3-connected cubic kernel,
# starting at high deficit. Two nonadjacent degree-two vertices cannot
# share a neighbor (select both and apply HT on >=27 vertices). Thus
# no chain has three subdivision vertices. Distinct subdivided kernel
# edges cannot share a face: their new vertices could be joined.
# The marked edges therefore form a matching in the triangulation dual.
#
# A square cannot contain a degree-two vertex (select the opposite pair).
# Each triangular kernel face consequently needs a doubly subdivided
# edge. Conversely smoothing a double subdivision reduces alpha by
# exactly one, so it must create a triangle by HT on 30 vertices.
# In a polyhedral cubic kernel larger than K4 all triangles are facial
# and edge-disjoint. Thus t doubles = number of dual degree-3 vertices,
# and d-2t singles, for deficit d. The matching uses 2(d-t) of
# F=18-d/2 dual vertices. In particular d<=12, and d>=8 forces t>0.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;using A=array<U,18>;using G=array<U,32>;using T=array<int,3>;
using Cycle=vector<int>;using Disks=vector<Cycle>;
U b(int i){return U(1)<<i;} U full(int n){return n==32?~U(0):b(n)-1;}
int w(U s){return __builtin_popcount(s);}int v(U s){return __builtin_ctz(s);}
template<class X> void edge(X&g,int i,int j){g[i]|=b(j);g[j]|=b(i);}
int d,F,N,limitD,rot[2][18][18],sides[18][18],t,K;
bool triangles;long long calls,emb,kernels,marked,raw;
unordered_set<string> seen;auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
struct Stop{};
void tick(){if(!(++calls&16383)&&sec()>225)throw Stop();}
bool has(const G&g,U s,int k){
 while(k>0){
  if(w(s)<k)return false;
  int i=v(s),best=4;
  for(U p=s;p;p&=p-1){int j=v(p),deg=w(g[j]&s);if(deg<best){best=deg;i=j;if(best<=1)break;}}
  if(best<=1){s&=~(g[i]|b(i));--k;continue;}
  U r=s^b(i);
  return has(g,r&~g[i],k-1)||has(g,r,k);
 }
 return true;
}
void subdiv(G &g,int x,int y,int n,int count){
 g[x]^=b(y);g[y]^=b(x);edge(g,x,n);
 if(count==2){edge(g,n,n+1);edge(g,n+1,y);}else edge(g,n,y);
}
void match(const A&a,G g,U free,U tri,int skip,int n,vector<pair<int,int>>&dbl){
 tick();if(!free){
  if(skip||tri||n+2*(int)dbl.size()!=32)return;
  ++marked;
  for(auto p:dbl){subdiv(g,p.first,p.second,n,2);n+=2;}
  ++raw;cout<<"H "<<d;for(auto x:g)cout<<" "<<x;cout<<endl;return;
 }
 if(w(free)==skip){
  if(tri)return;
  match(a,g,0,0,0,n,dbl);return;
 }
 int i=-1,score=100;
 for(U p=tri?tri:free;p;p&=p-1){int j=v(p),s=w(a[j]&free);
  if(s<score){score=s;i=j;}}
 U rest=free^b(i);
 if(skip&&!(tri&b(i)))match(a,g,rest,tri,skip-1,n,dbl);
 for(U p=a[i]&rest;p;p&=p-1){
  int j=v(p),x=sides[i][j],y=sides[j][i];U pair=b(i)|b(j);
  if(tri&pair){
   if(w(tri&pair)!=1)continue;
   dbl.push_back({x,y});match(a,g,rest^b(j),tri&~pair,skip,n,dbl);dbl.pop_back();
  }else{
   if(n>=32-2*t)continue;
   G h=g;subdiv(h,x,y,n,1);
   if(!has(h,full(n+1),K+1))match(a,h,rest^b(j),tri,skip,n+1,dbl);
  }
 }
}
void finish(const A&a,const vector<T>&fs){
 U tri=0;for(int i=0;i<F;i++)if(w(a[i])==3)tri|=b(i);
 t=w(tri);int skip=F-2*(d-t);
 if(skip<0||2*t>d||bool(t)!=triangles)return;
 ++emb;G g={};
 for(int i=0;i<N;i++)for(int k=0;k<3;k++){
  int x=fs[i][k],y=fs[i][(k+1)%3],z=fs[i][(k+2)%3];
  rot[0][x][y]=z;rot[1][x][z]=y;sides[x][y]=i;
 }
 for(int i=0;i<F;i++)for(U s=a[i]&full(i);s;s&=s-1){
  int j=v(s);edge(g,sides[i][j],sides[j][i]);}
 K=12-t;
 if(has(g,full(N),K+1))return;
 // Canonical key of rooted rotations, minimizing over least-frequent
 // eligible root degree, both orientations and all initial neighbors.
 int hist[18]={},deg=-1;for(int i=0;i<F;i++)hist[w(a[i])]++;
 for(int i=3;i<F;i++)if(hist[i]&&(deg<0||i*hist[i]<deg*hist[deg]))deg=i;
 string best;
 for(int x=0;x<F;x++)if(w(a[x])==deg)
  for(U s=a[x];s;s&=s-1)for(int o=0;o<2;o++){
   int lab[18],vs[18],par[18];fill(lab,lab+18,-1);
   vs[0]=x;lab[x]=0;par[0]=v(s);string key;int n=1;
   for(int h=0;h<F;h++){int u=vs[h],y=par[h],D=w(a[u]);key.push_back(char(D));
    for(int k=0;k<D;k++){if(lab[y]<0){lab[y]=n;par[n]=u;vs[n++]=y;}
     key.push_back(char(lab[y]));y=rot[o][u][y];}}
   if(best.empty()||key<best)best=move(key);
  }
 if(!seen.insert(move(best)).second)return;
 ++kernels;vector<pair<int,int>>dbl;match(a,g,full(F),tri,skip,N,dbl);
}
void scan(int n,const A&a,const Disks&ds,vector<T>&fs){
 tick();U front=0,room[18]={};
 for(auto&c:ds){U h=0;for(int i:c)h|=b(i);front|=h;for(int i:c)room[i]|=h;}
 int cap[18],mandatory=0,possible=F-n;
 for(int i=0;i<n;i++){
  int deg=w(a[i]),hi=min(limitD,deg+((front&b(i))?F-n+w(room[i]&~(a[i]|b(i))):0));
  if(deg>limitD||hi<(triangles?3:4))return;
  cap[i]=hi-deg;mandatory+=(hi==3);possible+=(deg<=3);
 }
 if(2*mandatory>d||2*(d-min(possible,d/2))>F)return;
 if(ds.empty()){if(n==F)finish(a,fs);return;}
 int J=-1,off=-1,score=100000;
 for(int j=0;j<(int)ds.size();j++){auto&c=ds[j];int l=c.size();
  for(int i=0;i<l;i++){int x=c[i],y=c[(i+1)%l];
   int sc=100*min(cap[x],cap[y])+3*l+min(15,cap[x]+cap[y]);
   if(sc<score){score=sc;J=j;off=i;}}}
 Cycle c=ds[J];rotate(c.begin(),c.begin()+off,c.end());int l=c.size(),u=c[0],y=c[1];
 Disks rest=ds;rest.erase(rest.begin()+J);
 for(int i=2;i<=l;i++){bool fresh=i==l;int z=fresh?n:c[i];if(fresh&&n==F)continue;
  bool uz=fresh||i!=l-1,yz=fresh||i!=2;
  if((uz&&!cap[u])||(yz&&!cap[y]))continue;
  if(!fresh&&((uz&&(a[u]&b(z)))||(yz&&(a[y]&b(z)))||cap[z]<int(uz)+int(yz)))continue;
  A g=a;if(uz)edge(g,u,z);if(yz)edge(g,y,z);Disks child=rest;
  if(fresh){auto h=c;h.insert(h.begin()+1,z);child.push_back(move(h));}
  else{if(i>2)child.emplace_back(c.begin()+1,c.begin()+i+1);
   if(i<l-1){Cycle h(c.begin()+i,c.end());h.push_back(u);child.push_back(move(h));}}
  fs.push_back({u,y,z});scan(n+int(fresh),g,child,fs);fs.pop_back();
 }
}
int main(){
 try{for(int delta:{12,10,8,6,4,2})for(bool tr:{true,false}){
  d=delta;F=18-d/2;N=32-d;triangles=tr;if(!tr&&2*d>F)continue;
  seen.clear();calls=emb=kernels=marked=raw=0;
  for(int D=tr?3:F-1;D>=(tr?3:4);D--){
   limitD=tr?F-1:D;A a={};Cycle c;vector<T>fs;
   for(int i=1;i<=D;i++){int j=i%D+1;c.push_back(i);edge(a,0,i);edge(a,i,j);fs.push_back({0,j,i});}
   scan(D+1,a,{c},fs);
  }
  cout<<"DONE d="<<d<<" triangles="<<tr<<" rooted="<<emb<<" kernels-after-alpha="<<kernels
      <<" tight-markings="<<raw<<" seconds="<<sec()<<endl;
 }}catch(Stop&){cout<<"TIME d="<<d<<" triangles="<<triangles<<" kernels-after-alpha="<<kernels
    <<" tight-markings="<<raw<<" seconds="<<sec()<<endl;}
}
'''

def graph(A):
    g=nx.empty_graph(32)
    g.add_edges_from((i,j) for i in g for j in range(i) if A[i]>>j&1)
    return g

def g6(g):
    return nx.to_graph6_bytes(g,header=False).strip().decode()

warnings.filterwarnings("ignore",category=UserWarning,module="networkx")
bank=defaultdict(list)
hosts=[]
raw=Counter()
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"matching.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    cp=subprocess.run([cc,"-std=c++17","-O3",str(path/"matching.cpp"),"-o",str(path/"matching")],
                      capture_output=True,text=True,timeout=40)
    if cp.returncode:
        raise RuntimeError(cp.stderr[-2000:])
    with subprocess.Popen([str(path/"matching")],stdout=subprocess.PIPE,text=True) as proc:
        for line in proc.stdout:
            s=line.split()
            if s[0]!="H":
                print(line.strip(),flush=True)
                continue
            d=int(s[1]);raw[d]+=1
            g=graph(tuple(map(int,s[2:])))
            key=nx.weisfeiler_lehman_graph_hash(g,iterations=6)
            if not any(nx.is_isomorphic(g,h) for h in bank[key]):
                bank[key].append(g);hosts.append(g)
        assert proc.wait()==0

def test(g):
    assert len(g)==32 and nx.is_connected(g) and nx.check_planarity(g)[0] and not any(nx.triangles(g).values())
    assert max(dict(g.degree()).values())==3
    for i,j in combinations([v for v in g if g.degree(v)==2],2):
        if not g.has_edge(i,j) and not (g[i].keys()&g[j].keys()):
            h=g.copy();h.add_edge(i,j);assert not nx.check_planarity(h)[0]
    sets=[sum(1<<v for v in c) for c in nx.find_cliques(nx.complement(g))]
    assert max(map(int.bit_count,sets))==12
    ms=[s for s in sets if s.bit_count()==12]
    M=((np.array(ms,dtype=np.uint64)[None,:]>>np.arange(32,dtype=np.uint64)[:,None])&1).astype(np.uint8)
    rows=[int.from_bytes(np.packbits(r,bitorder="little").tobytes(),"little") for r in M]
    def separate(w):
        aw=max(sum(z for i,z in enumerate(w) if s>>i&1) for s in sets)
        assert min(w)>=0 and 8*aw<3*sum(w)
        print("COUNTEREXAMPLE graph6",g6(g),"weights",w,"alpha_w",aw,
              "8 alpha_w",8*aw,"3 w(V)",3*sum(w),flush=True)
    with Solver(name="g3",bootstrap_with=CardEnc.atleast(list(range(1,33)),6).clauses) as sol:
        for i,j in combinations(range(32),2):
            c=rows[i]&rows[j]
            for k in range(j+1,32):
                if c&rows[k]:
                    sol.add_clause([~i,~j,~k])
        if sol.solve():
            t=[a-1 for a in sol.get_model() if 1<=a<=32][:6]
            separate([4+int(i in t) for i in g])
            return False
    clauses=[];top=256
    for i in g:
        eq=CardEnc.equals(list(range(8*i+1,8*i+9)),3,top_id=top)
        clauses.extend(eq.clauses);top=eq.nv
    for i,j in g.edges():
        clauses.extend([-(8*i+c),-(8*j+c)] for c in range(1,9))
    i,j=next(iter(g.edges()))
    clauses.extend([[8*i+c] for c in (1,2,3)]+[[8*j+c] for c in (4,5,6)])
    with Solver(name="g3",bootstrap_with=clauses) as sol:
        sol.conf_budget(18000)
        if sol.solve_limited() is True:
            pos=set(sol.get_model())
            c=[sum(1<<i for i in g if 8*i+j in pos) for j in range(1,9)]
            assert set(c)<=set(ms) and all(sum(s>>i&1 for s in c)==3 for i in g)
            return len(ms),[f"{s:08x}" for s in c]
    lp=linprog(np.zeros(len(ms)),A_eq=M,b_eq=[3/8]*32,method="highs-ds")
    if lp.success:
        import sympy as sp
        ix=np.flatnonzero(lp.x>1e-10)
        C=sp.Matrix(M[:,ix].tolist());rhs=sp.Matrix([sp.Rational(3,8)]*32)
        x,free=C.gauss_jordan_solve(rhs)
        assert not free.rows and min(x)>=0 and sum(x)==1 and C*x==rhs
        return len(ms),[(f"{ms[i]:08x}",str(z)) for i,z in zip(ix,x)]
    assert lp.status==2
    P=((np.array(sets,dtype=np.uint64)[:,None]>>np.arange(32,dtype=np.uint64)[None,:])&1)
    lp=linprog([0]*32+[1],A_ub=np.column_stack([P,-np.ones(len(sets))]),
               b_ub=np.zeros(len(sets)),A_eq=[[1]*32+[0]],b_eq=[1],method="highs-ds")
    assert lp.success
    separate([max(0,round(float(z)*10**12)) for z in lp.x[:32]])
    return False

stats=Counter();examples={}
for g in hosts:
    out=test(g)
    if not out:
        break
    d=sum(3-k for _,k in g.degree());stats[d]+=1
    examples.setdefault(d,(g6(g),out))
print("isomorphism-reduced exact balance by deficit",dict(stats),"examples",examples)
print("packed graph6",base64.b85encode(zlib.compress("\n".join(map(g6,hosts)).encode(),9)).decode())
```
