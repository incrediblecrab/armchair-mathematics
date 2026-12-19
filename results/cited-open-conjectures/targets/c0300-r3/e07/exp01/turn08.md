```python
import subprocess, tempfile, shutil
from pathlib import Path
from collections import Counter
from itertools import combinations
from functools import cache
from fractions import Fraction
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.card import CardEnc
from pysat.solvers import Solver

# Independent generator for the 3-connected cubic branch: the dual is a
# simple plane triangulation on 18 vertices. Root at a maximum-degree
# dual vertex and triangulate the complementary disk. No convexity or
# Hamiltonicity assumption is made. q counts square faces of the primal.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
using Disk=vector<int>;
using Disks=vector<Disk>;
using Tri=array<int,3>;
using Adj=array<U,18>;
int cnt(U x){return __builtin_popcount(x);}
int idx(U x){return __builtin_ctz(x);}
U bit(int x){return U(1)<<x;}
void edge(Adj&a,int u,int v){a[u]|=bit(v);a[v]|=bit(u);}
int q,D;
long long calls=0,raw=0,tight=0;
set<string> types;
auto start=chrono::steady_clock::now();
double secs(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
struct Stop{};
int mis(const array<U,32>&g,U s){
 if(!s)return 0;
 int i=idx(s);
 for(U p=s;p;p&=p-1){int j=idx(p);if(cnt(g[j]&s)<=1)return 1+mis(g,s&~(bit(j)|g[j]));}
 U t=s^bit(i);return max(mis(g,t),1+mis(g,t&~g[i]));
}
void finish(const Adj&a,const vector<Tri>&faces){
 if(faces.size()!=32)throw 1;
 raw++;
 int rot[2][18][18]={};
 array<U,32> primal={};
 int side[18][18];for(auto &r:side)fill(r,r+18,-1);
 for(int j=0;j<32;j++)for(int k=0;k<3;k++){
  int x=faces[j][k],y=faces[j][(k+1)%3],z=faces[j][(k+2)%3];
  rot[0][x][y]=z;rot[1][x][z]=y;
  side[x][y]=j;if(side[y][x]>=0){int h=side[y][x];primal[h]|=bit(j);primal[j]|=bit(h);}
 }
 string best;
 for(int x=0;x<18;x++)if(cnt(a[x])==D)
  for(U e=a[x];e;e&=e-1)for(int o=0;o<2;o++){
   int lab[18],vs[18],par[18];fill(lab,lab+18,-1);vs[0]=x;lab[x]=0;par[0]=idx(e);
   string key;key.reserve(114);int n=1;
   for(int i=0;i<18;i++){
    int u=vs[i],v=par[i],deg=cnt(a[u]);key.push_back(char(deg));
    for(int k=0;k<deg;k++){
     if(lab[v]<0){vs[n]=v;lab[v]=n;par[n++]=u;}
     key.push_back(char(lab[v]));v=rot[o][u][v];
    }
    if(v!=par[i])throw 2;
   }
   if(best.empty()||key<best)best=move(key);
  }
 if(!types.insert(move(best)).second)return;
 for(U s:primal)if(cnt(s)!=3)throw 3;
 if(mis(primal,~U(0))==12){
  tight++;cout<<"H "<<q<<" "<<D;for(U s:primal)cout<<" "<<s;cout<<endl;
 }
}
void search(int n,const Adj&a,const Disks&ds,vector<Tri>&faces){
 if((++calls&16383)==0&&secs()>209)throw Stop();
 U front=0,room[18]={};
 for(auto &c:ds){U mask=0;for(int u:c)mask|=bit(u);front|=mask;for(int u:c)room[u]|=mask;}
 int deg[18],cap[18],excess=0,fours=0,maybe=18-n;
 for(int i=0;i<n;i++){
  deg[i]=cnt(a[i]);if(deg[i]>D)return;
  excess+=max(0,deg[i]-5);
  int hi=deg[i]+((front&bit(i))?18-n+cnt(room[i]&~(a[i]|bit(i))):0);
  if(hi<4)return;
  if(hi==4)fours++;
  if(deg[i]<=4)maybe++;
 }
 if(excess>6+q||fours>q||maybe<q)return;
 if(ds.empty()){if(n==18&&fours==q)finish(a,faces);return;}
 for(int i=0;i<n;i++)cap[i]=min(D-deg[i],max(0,5-deg[i])+6+q-excess);
 int J=-1,off=-1,score=100000;
 for(int j=0;j<(int)ds.size();j++){
  auto &c=ds[j];int l=c.size();
  for(int i=0;i<l;i++){
   int x=c[i],y=c[(i+1)%l];
   int sc=100*min(cap[x],cap[y])+3*l+min(15,cap[x]+cap[y]);
   if(sc<score){score=sc;J=j;off=i;}
  }
 }
 Disk c=ds[J];rotate(c.begin(),c.begin()+off,c.end());int l=c.size(),u=c[0],v=c[1];
 Disks rest=ds;rest.erase(rest.begin()+J);
 for(int i=2;i<=l;i++){
  bool fresh=(i==l);int z=fresh?n:c[i];
  if(fresh&&n==18)continue;
  bool uz=fresh||i!=l-1,vz=fresh||i!=2;
  if((uz&&!cap[u])||(vz&&!cap[v]))continue;
  if(!fresh&&((uz&&(a[u]&bit(z)))||(vz&&(a[v]&bit(z)))||cap[z]<int(uz)+int(vz)))continue;
  Adj g=a;if(uz)edge(g,u,z);if(vz)edge(g,v,z);
  Disks child=rest;
  if(fresh){
   Disk h=c;h.insert(h.begin()+1,z);child.push_back(move(h));
  }else{
   if(i>2)child.emplace_back(c.begin()+1,c.begin()+i+1);
   if(i<l-1){Disk h(c.begin()+i,c.end());h.push_back(u);child.push_back(move(h));}
  }
  faces.push_back({u,v,z});search(n+int(fresh),g,child,faces);faces.pop_back();
 }
}
int main(){
 try{for(q=0;q<=8;q++)for(D=min(17,11+q);D>=6;D--){
  calls=raw=tight=0;types.clear();Adj g={};Disk boundary;vector<Tri> faces;
  for(int i=1;i<=D;i++){int j=i%D+1;boundary.push_back(i);edge(g,0,i);edge(g,i,j);faces.push_back({0,j,i});}
  search(D+1,g,{boundary},faces);
  cout<<"DONE "<<q<<" "<<D<<" types "<<types.size()<<" rooted "<<raw<<" tight "<<tight
      <<" calls "<<calls<<" seconds "<<secs()<<endl;
 }}catch(Stop&){cout<<"TIME "<<q<<" "<<D<<" partial types "<<types.size()<<" tight "<<tight<<" seconds "<<secs()<<endl;}
}
'''

def graph(A):
    G = nx.empty_graph(len(A))
    G.add_edges_from((i,j) for i in G for j in range(i) if A[i]>>j&1)
    return G

def g6(G):
    return nx.to_graph6_bytes(G,header=False).strip().decode()

hosts = []
with tempfile.TemporaryDirectory() as td:
    path = Path(td)
    (path/"faces.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    cp = subprocess.run([cc,"-O3","-std=c++17",str(path/"faces.cpp"),"-o",str(path/"faces")],
                        capture_output=True,text=True,timeout=40)
    if cp.returncode:
        raise RuntimeError(cp.stderr[-2000:])
    with subprocess.Popen([str(path/"faces")],stdout=subprocess.PIPE,text=True) as p:
        for line in p.stdout:
            s = line.split()
            if s[0]=="H":
                hosts.append((int(s[1]),int(s[2]),tuple(map(int,s[3:]))))
            else:
                print(line.strip(),flush=True)
        assert p.wait()==0

def check(q,D,A):
    G = graph(A)
    pl,emb = nx.check_planarity(G)
    assert pl and nx.node_connectivity(G)==3 and not any(nx.triangles(G).values())
    assert len(A)==32 and all(r.bit_count()==3 for r in A)
    seen=set()
    faces=[emb.traverse_face(i,j,seen) for i in emb for j in emb[i] if (i,j) not in seen]
    assert sum(len(f)==4 for f in faces)==q and max(map(len,faces))==D
    sets=[sum(1<<v for v in c) for c in nx.find_cliques(nx.complement(G))]
    assert max(map(int.bit_count,sets))==12
    ms=[s for s in sets if s.bit_count()==12]
    M=((np.array(ms,dtype=np.uint64)[None,:]>>np.arange(32,dtype=np.uint64)[:,None])&1).astype(np.uint8)
    rows=[int.from_bytes(np.packbits(r,bitorder="little").tobytes(),"little") for r in M]
    def separate(w):
        aw=max(sum(z for i,z in enumerate(w) if s>>i&1) for s in sets)
        assert min(w)>=0 and 8*aw<3*sum(w)
        print("COUNTEREXAMPLE graph6",g6(G),"integer weights",w,"alpha_w",aw,
              "8 alpha_w",8*aw,"3 w(V)",3*sum(w),flush=True)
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
    # Prefer a short primal LP certificate; the SAT search is bounded,
    # and a failed eight-set search is never taken as infeasibility.
    cnf=[];top=256
    for i in G:
        eq=CardEnc.equals(list(range(8*i+1,8*i+9)),3,top_id=top)
        cnf.extend(eq.clauses);top=eq.nv
    for i,j in G.edges():
        cnf.extend([-(8*i+c),-(8*j+c)] for c in range(1,9))
    u,v=next(iter(G.edges()))
    cnf.extend([[8*u+c] for c in (1,2,3)]+[[8*v+c] for c in (4,5,6)])
    with Solver(name="g3",bootstrap_with=cnf) as sat:
        sat.conf_budget(16000)
        if sat.solve_limited() is True:
            pos=set(sat.get_model())
            c=[sum(1<<i for i in G if 8*i+j in pos) for j in range(1,9)]
            assert set(c)<=set(ms) and all(sum(s>>i&1 for s in c)==3 for i in G)
            print("balanced",q,D,g6(G),"12-sets",len(ms),"eight masks",*[f"{s:08x}" for s in c],flush=True)
            return True
    js=np.random.default_rng(128).permutation(len(ms))
    for k in sorted({min(len(ms),t) for t in (128,512,len(ms))}):
        C=M[:,js[:k]]
        lp=linprog(np.zeros(k),A_eq=C,b_eq=[3/8]*32,method="highs-ds")
        if lp.status==2:
            continue
        assert lp.success
        ix=np.flatnonzero(lp.x>1e-10)
        import sympy as sp
        x,free=sp.Matrix(C[:,ix].tolist()).gauss_jordan_solve(sp.Matrix([sp.Rational(3,8)]*32))
        assert not free.rows and min(x)>=0 and sum(x)==1
        assert all(sum(a for a,b in zip(x,r) if b)==sp.Rational(3,8) for r in C[:,ix])
        print("balanced",q,D,g6(G),"12-sets",len(ms),"exact support",len(x),flush=True)
        return True
    B=((np.array(sets,dtype=np.uint64)[:,None]>>np.arange(32,dtype=np.uint64)[None,:])&1)
    lp=linprog([0]*32+[1],A_ub=np.column_stack([B,-np.ones(len(sets))]),b_ub=np.zeros(len(sets)),
               A_eq=[[1]*32+[0]],b_eq=[1],method="highs-ds")
    assert lp.success
    separate([max(0,round(float(z)*10**12)) for z in lp.x[:32]])
    return False

print("tight 3-connected cubic hosts by (square faces, largest face)",dict(Counter((q,d) for q,d,_ in hosts)))
for q,d,A in hosts:
    if not check(q,d,A):
        break
```
