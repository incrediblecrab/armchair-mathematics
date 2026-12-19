```python
from collections import Counter
from itertools import combinations
from functools import cache
from pathlib import Path
import tempfile, subprocess, shutil
import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Solver
from scipy.optimize import linprog

# Complete the polyhedral cubic branch. Turn 9 excludes adjacent square
# faces on tight hosts. In the simple triangulation dual this says that
# the vertices of degree four are independent. Enforce it as soon as a
# vertex can no longer reach degree five. Count all completed rooted
# constructions, but canonicalize only after the independence test.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
using A=array<U,18>;
using T=array<int,3>;
using Cycle=vector<int>;
using Disks=vector<Cycle>;
int D;long long calls,leaves[9];set<string> types;
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
struct Stop{};
U bit(int i){return U(1)<<i;}
int wt(U s){return __builtin_popcount(s);}
int id(U s){return __builtin_ctz(s);}
void edge(A&a,int i,int j){a[i]|=bit(j);a[j]|=bit(i);}

// Decide existence of a 13-set, not the exact optimum of every rejection.
bool has(const array<U,32>&g,U s,int k){
 while(k>0){
  int n=wt(s);if(n<k)return false;
  int i=-1;
  for(U p=s;p;p&=p-1){int v=id(p);if(wt(g[v]&s)<=1){i=v;break;}}
  if(i<0){i=id(s);U r=s^bit(i);
   return has(g,r&~g[i],k-1)||has(g,r,k);
  }
  s&=~(bit(i)|g[i]);--k;
 }
 return true;
}
void finish(const A&a,const vector<T>&faces,int q){
 if(faces.size()!=32||q>8)throw 1;
 ++leaves[q];
 int side[18][18];for(auto&r:side)fill(r,r+18,-1);
 array<U,32> g={};
 for(int i=0;i<32;i++)for(int t=0;t<3;t++){
  int x=faces[i][t],y=faces[i][(t+1)%3];if(side[x][y]!=-1)throw 2;
  side[x][y]=i;int j=side[y][x];if(j>=0){g[i]|=bit(j);g[j]|=bit(i);}
 }
 if(has(g,~U(0),13))return;
 int rot[2][18][18]={};
 for(auto f:faces)for(int t=0;t<3;t++){int x=f[t],y=f[(t+1)%3],z=f[(t+2)%3];
  rot[0][x][y]=z;rot[1][x][z]=y;}
 string best;
 for(int x=0;x<18;x++)if(wt(a[x])==D)
  for(U s=a[x];s;s&=s-1)for(int o=0;o<2;o++){
   int lab[18],vs[18],par[18];fill(lab,lab+18,-1);vs[0]=x;lab[x]=0;par[0]=id(s);
   string key;int n=1;
   for(int i=0;i<18;i++){
    int u=vs[i],v=par[i],d=wt(a[u]);key.push_back(char(d));
    for(int j=0;j<d;j++){
     if(lab[v]<0){vs[n]=v;lab[v]=n;par[n++]=u;}key.push_back(char(lab[v]));v=rot[o][u][v];
    }
    if(v!=par[i])throw 3;
   }
   if(best.empty()||key<best)best=move(key);
  }
 if(types.insert(move(best)).second){cout<<"H "<<D<<" "<<q;
  for(U s:g)cout<<" "<<s;cout<<endl;}
}
void search(int n,const A&a,const Disks&ds,vector<T>&fs){
 if(!(++calls&32767)&&sec()>234)throw Stop();
 U front=0,room[18]={},forced=0,ban=0;
 for(auto&c:ds){U h=0;for(int u:c)h|=bit(u);front|=h;for(int u:c)room[u]|=h;}
 int deg[18],hi[18],cap[18],ex=0;
 for(int i=0;i<n;++i){
  deg[i]=wt(a[i]);if(deg[i]>D)return;
  hi[i]=min(D,deg[i]+((front&bit(i))?18-n+wt(room[i]&~(a[i]|bit(i))):0));
  if(hi[i]<4)return;
  if(hi[i]==4){if(ban&bit(i))return;forced|=bit(i);ban|=a[i];}
  ex+=max(0,deg[i]-5);
 }
 int qmax=18-n;
 for(int i=0;i<n;i++)if(deg[i]<=4&&!(ban&bit(i)))++qmax;
 qmax=min(8,qmax);
 // Sum (degree-5) over all 18 dual vertices equals 6.
 if(wt(forced)>8||ex>6+qmax)return;
 if(ds.empty()){if(n==18)finish(a,fs,wt(forced));return;}
 for(int i=0;i<n;i++)cap[i]=min(hi[i]-deg[i],max(0,5-deg[i])+6+qmax-ex);
 int J=-1,off=-1,score=100000;
 for(int j=0;j<(int)ds.size();j++){
  auto&c=ds[j];int l=c.size();
  for(int i=0;i<l;i++){int u=c[i],v=c[(i+1)%l];
   int sc=100*min(cap[u],cap[v])+3*l+min(15,cap[u]+cap[v]);
   if(sc<score){score=sc;J=j;off=i;}
  }
 }
 Cycle c=ds[J];rotate(c.begin(),c.begin()+off,c.end());int l=c.size(),u=c[0],v=c[1];
 Disks rest=ds;rest.erase(rest.begin()+J);
 for(int i=2;i<=l;i++){
  bool fresh=i==l;int z=fresh?n:c[i];if(fresh&&n==18)continue;
  bool uz=fresh||i!=l-1,vz=fresh||i!=2;
  if((uz&&!cap[u])||(vz&&!cap[v]))continue;
  if(!fresh&&((uz&&(a[u]&bit(z)))||(vz&&(a[v]&bit(z)))||cap[z]<int(uz)+int(vz)))continue;
  A g=a;if(uz)edge(g,u,z);if(vz)edge(g,v,z);
  Disks child=rest;
  if(fresh){auto h=c;h.insert(h.begin()+1,z);child.push_back(move(h));}
  else{
   if(i>2)child.emplace_back(c.begin()+1,c.begin()+i+1);
   if(i<l-1){Cycle h(c.begin()+i,c.end());h.push_back(u);child.push_back(move(h));}
  }
  fs.push_back({u,v,z});search(n+int(fresh),g,child,fs);fs.pop_back();
 }
}
int main(){
 try{for(D=17;D>=6;D--){
  calls=0;fill(leaves,leaves+9,0);types.clear();A a={};Cycle c;vector<T>fs;
  for(int i=1;i<=D;i++){int j=i%D+1;c.push_back(i);edge(a,0,i);edge(a,i,j);fs.push_back({0,j,i});}
  search(D+1,a,{c},fs);
  cout<<"DONE D="<<D<<" tight="<<types.size()<<" rooted counts q=0..8:";
  for(auto z:leaves)cout<<" "<<z;cout<<" seconds="<<sec()<<endl;
 }}catch(Stop&){cout<<"TIME D="<<D<<" seconds="<<sec()<<endl;}
}
'''
hosts=[]
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"dual.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    cp=subprocess.run([cc,"-std=c++17","-O3",str(path/"dual.cpp"),"-o",str(path/"dual")],
                      capture_output=True,text=True,timeout=40)
    if cp.returncode:
        raise RuntimeError(cp.stderr[-2000:])
    with subprocess.Popen([str(path/"dual")],stdout=subprocess.PIPE,text=True) as proc:
        for line in proc.stdout:
            s=line.split()
            if s[0]=="H":
                hosts.append((int(s[1]),int(s[2]),tuple(map(int,s[3:]))))
            else:
                print(line.strip(),flush=True)
        assert proc.wait()==0

def check(D,q,A):
    g=nx.empty_graph(32)
    g.add_edges_from((i,j) for i in g for j in range(i) if A[i]>>j&1)
    g6=nx.to_graph6_bytes(g,header=False).strip().decode()
    planar,emb=nx.check_planarity(g)
    assert planar and nx.node_connectivity(g)==3 and all(d==3 for _,d in g.degree())
    assert not any(nx.triangles(g).values())
    seen=set()
    faces=[emb.traverse_face(i,j,seen) for i in emb for j in emb[i] if (i,j) not in seen]
    assert sum(len(f)==4 for f in faces)==q and max(map(len,faces))==D
    sets=[sum(1<<v for v in c) for c in nx.find_cliques(nx.complement(g))]
    assert max(map(int.bit_count,sets))==12
    ms=[s for s in sets if s.bit_count()==12]
    M=((np.array(ms,dtype=np.uint64)[None,:]>>np.arange(32,dtype=np.uint64)[:,None])&1).astype(np.uint8)
    rows=[int.from_bytes(np.packbits(r,bitorder="little").tobytes(),"little") for r in M]
    def separate(w):
        aw=max(sum(z for i,z in enumerate(w) if s>>i&1) for s in sets)
        assert min(w)>=0 and 8*aw<3*sum(w)
        print("COUNTEREXAMPLE graph6",g6,"weights",w,"alpha_w",aw,
              "8 alpha_w",8*aw,"3 w(V)",3*sum(w),flush=True)
    with Solver(name="g3",bootstrap_with=CardEnc.atleast(list(range(1,33)),6).clauses) as sol:
        for i,j in combinations(range(32),2):
            c=rows[i]&rows[j]
            if c:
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
            print("balanced graph6",g6,"12-sets",len(ms),"eight masks",
                  *[f"{s:08x}" for s in c],flush=True)
            return True
    lp=linprog(np.zeros(len(ms)),A_eq=M,b_eq=[3/8]*32,method="highs-ds")
    if lp.success:
        import sympy as sp
        ix=np.flatnonzero(lp.x>1e-10)
        C=sp.Matrix(M[:,ix].tolist());rhs=sp.Matrix([sp.Rational(3,8)]*32)
        x,free=C.gauss_jordan_solve(rhs)
        assert not free.rows and min(x)>=0 and sum(x)==1 and C*x==rhs
        print("balanced graph6",g6,"rational distribution",
              [(f"{ms[i]:08x}",str(t)) for i,t in zip(ix,x)],flush=True)
        return True
    assert lp.status==2
    B=((np.array(sets,dtype=np.uint64)[:,None]>>np.arange(32,dtype=np.uint64)[None,:])&1)
    lp=linprog([0]*32+[1],A_ub=np.column_stack([B,-np.ones(len(sets))]),
               b_ub=np.zeros(len(sets)),A_eq=[[1]*32+[0]],b_eq=[1],method="highs-ds")
    assert lp.success
    separate([max(0,round(float(z)*10**12)) for z in lp.x[:32]])
    return False

print("tight polyhedral cubic hosts by (maximum face size, square count)",
      dict(Counter((d,q) for d,q,_ in hosts)),flush=True)
print("exact balance certified",sum(check(*h) for h in hosts),flush=True)
```
