```python
# Self-contained: enumerate the order-25 stratum with exactly one degree-two
# vertex. Do not rely on files from another run. All times are wall-clock.
import gzip
import hashlib
import itertools
import math
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

start = time.monotonic()
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using Tri=array<array<unsigned char,3>,24>;
using Perm=array<int,14>;
using B=uint64_t;
using Clock=chrono::steady_clock;
auto epoch=Clock::now();
double elapsed(){return chrono::duration<double>(Clock::now()-epoch).count();}
void ck(bool b){if(!b)throw runtime_error("invariant failed");}
struct Map{
 int n,deg[14]{},nb[14][14]{},rot[2][14][14]{},side[14][14]{};
 Map(int N,const Tri&t):n(N){
  for(int i=0;i<2*n-4;i++)for(int j=0;j<3;j++){
   int a=t[i][j],b=t[i][(j+1)%3],c=t[i][(j+2)%3];
   nb[a][deg[a]++]=b;rot[0][a][b]=c;rot[1][a][c]=b;side[a][b]=i;
  }
 }
 string key(vector<Perm>*lab=nullptr)const{
  int low=1000000,nf=0;array<array<int,3>,144> flags;
  for(int a=0;a<n;a++)for(int j=0;j<deg[a];j++)for(int r=0;r<2;r++){
   int b=nb[a][j],c=rot[r][a][b],d=rot[1-r][a][b];
   int z=((deg[a]*16+deg[b])*16+deg[c])*16+deg[d];
   if(z<low){low=z;nf=0;} if(z==low)flags[nf++]={a,b,r};
  }
  string best;
  for(int k=0;k<nf;k++){
   auto [a,b,r]=flags[k]; Perm id{};id.fill(-1);
   int q[14],p[14],tail=1,z=0;unsigned char buf[90];
   q[0]=a;p[0]=b;id[a]=0;
   for(int i=0;i<tail;i++){
    int u=q[i],v=p[i];
    do{
     if(id[v]<0){q[tail]=v;p[tail]=u;id[v]=tail++;}
     buf[z++]=id[v];v=rot[r][u][v];
    }while(v!=p[i]);buf[z++]=15;
   }
   ck(tail==n&&z==7*n-12);
   string s((const char*)buf,z);
   if(best.empty()||s<best){best=s;if(lab)lab->clear();}
   if(lab&&s==best)lab->push_back(id);
  }
  return best;
 }
};
vector<Tri> duals(){
 const int known[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595,49566,339722};
 Tri t{};t[0]={0,1,2};t[1]={0,3,1};t[2]={0,2,3};t[3]={1,3,2};
 vector<Tri> level{t};
 for(int n=4;n<14;n++){
  unordered_set<string> seen;seen.reserve(known[n+1]*5/4);
  vector<Tri> next;next.reserve(known[n+1]);
  for(const Tri &a:level){
   Map m(n,a);
   for(int v=0;v<n;v++)for(int j=0;j<m.deg[v];j++){
    int k[4]={m.nb[v][j]};for(int i=1;i<4;i++)k[i]=m.rot[0][v][k[i-1]];
    for(int l=2;l<=4&&l<=m.deg[v];l++){
     int b=k[0],e=k[l-1];bool ok=true;
     for(int i=0;i<n;i++)
      if(m.deg[i]+(i==v)*(3-l)+(i==b)+(i==e)<l+1){ok=false;break;}
     if(!ok)continue;
     Tri c=a;
     for(int h=0;h<l-1;h++)for(auto &u:c[m.side[v][k[h]]])if(u==v)u=n;
     c[2*n-4]={(unsigned char)v,(unsigned char)b,(unsigned char)n};
     c[2*n-3]={(unsigned char)v,(unsigned char)n,(unsigned char)e};
     if(seen.insert(Map(n+1,c).key()).second)next.push_back(c);
    }
   }
  }
  ck((int)next.size()==known[n+1]);level.swap(next);
  if(n>=11)cout<<"dual-order "<<n+1<<" count "<<level.size()<<" seconds "<<elapsed()<<endl;
 }
 return level;
}

B compat[56];int maskval[56],idx[256],nb[24][3],deg[24],colors[24],fuel;
int bit(int x){return __builtin_popcount((unsigned)x);}
int pc(B x){return __builtin_popcountll(x);}
struct Groups{int n=0,g[8]{};};
Groups refine(Groups s,int mask){
 int n=s.n;for(int j=0;j<n;j++){
  int a=s.g[j]&mask,b=s.g[j]&~mask;
  if(a&&b){s.g[j]=a;s.g[s.n++]=b;}
 }return s;
}
bool dfs(unsigned left,B *dom,Groups groups){
 if(!left)return true;
 if(--fuel<0)return false;
 int v=-1,small=57;
 for(unsigned l=left;l;l&=l-1){
  int i=__builtin_ctz(l),k=pc(dom[i]);if(k<small){small=k;v=i;if(k==1)break;}
 }
 left^=1u<<v;
 for(B choices=dom[v];choices&&fuel>=0;choices&=choices-1){
  int z=__builtin_ctzll(choices),m=maskval[z];bool ok=true;
  for(int j=0;j<groups.n;j++){
   int sel=groups.g[j]&m,miss=groups.g[j]&~m;
   if(miss&&sel>(miss&-miss)){ok=false;break;}
  }
  if(!ok)continue;
  B save[3];int changed[3],k=0;
  for(int j=0;j<deg[v];j++){
   int w=nb[v][j];if(!(left>>w&1))continue;
   save[k]=dom[w];changed[k++]=w;
   dom[w]&=compat[z];if(!dom[w]){ok=false;break;}
  }
  colors[v]=m;
  if(ok&&dfs(left,dom,refine(groups,m)))return true;
  while(k){--k;dom[changed[k]]=save[k];}
 }
 return false;
}
bool color(int u,int v,int h){
 int a=7,b=h==3?7:h==2?11:25;
 B dom[24];fill(dom,dom+24,(B(1)<<56)-1);
 dom[u]=B(1)<<idx[a];dom[v]=B(1)<<idx[b];
 Groups g;g.g[0]=255;g.n=1;fuel=4000;
 if(!dfs((1u<<24)-1,dom,refine(refine(g,a),b)))return false;
 ck(bit(colors[u]&colors[v])==h);
 for(int i=0;i<24;i++){
  ck(bit(colors[i])==3);for(int j=0;j<deg[i];j++)ck(!(colors[i]&colors[nb[i][j]]));
 }
 return true;
}
string g6(bool adj[25][25]){
 string s(1,char(25+63));int z=0,k=0;
 for(int j=1;j<25;j++)for(int i=0;i<j;i++){
  z=2*z+adj[i][j];if(++k==6){s+=char(63+z);z=k=0;}
 }
 if(k)s+=char(63+(z<<(6-k)));return s;
}
int main(){
 int z=0;for(int m=0;m<256;m++)if(bit(m)==3){maskval[z]=m;idx[m]=z++;}
 for(int i=0;i<56;i++)for(int j=0;j<56;j++)
  if(!(maskval[i]&maskval[j]))compat[i]|=B(1)<<j;
 auto level=duals();ofstream cert("cert"),pending("pending");
 int count=0,opt=0,passed=0,skipped=0,eligible=0;
 for(auto &t:level){
  Map m(14,t);int nt=count_if(m.deg,m.deg+14,[](int d){return d==3;});
  if(nt>2)continue;
  vector<Perm> labels;m.key(&labels);bool used[196]{},has=false;
  bool A[25][25]{};
  for(int a=0;a<14;a++)for(int j=0;j<m.deg[a];j++){
   int b=m.nb[a][j],u=m.side[a][b],v=m.side[b][a];A[u][v]=A[v][u]=1;
  }
  for(int a=0;a<14;a++)for(int j=0;j<m.deg[a];j++){
   int b=m.nb[a][j];if(a>b||(m.deg[a]==3)+(m.deg[b]==3)!=nt)continue;
   int key=196;
   for(auto &f:labels)key=min(key,14*min(f[a],f[b])+max(f[a],f[b]));
   if(used[key])continue;
   used[key]=true;has=true;count++;
   if(elapsed()>245){skipped++;continue;}
   int u=m.side[a][b],v=m.side[b][a];
   A[u][v]=A[v][u]=0;A[24][u]=A[u][24]=A[24][v]=A[v][24]=1;
   fill(deg,deg+24,0);
   for(int i=0;i<24;i++)for(int k=0;k<24;k++)if(A[i][k])nb[i][deg[i]++]=k;
   int upper=3;
   for(int i=0;i<deg[u];i++)for(int k=0;k<deg[v];k++)
    if(A[nb[u][i]][nb[v][k]])upper=2;
   int h=upper;while(h&&!color(u,v,h))--h;
   string graph=g6(A);
   if(h){passed++;cert<<graph<<" "<<u<<" "<<v<<" "<<h<<" "<<upper;
    for(int c=0;c<8;c++){int mask=0;for(int i=0;i<24;i++)if(colors[i]>>c&1)mask|=1<<i;
     cert<<" "<<hex<<mask<<dec;}cert<<"\n";
   }
   if(h==upper)opt++;else pending<<graph<<" "<<h<<" "<<upper<<"\n";
   A[u][v]=A[v][u]=1;A[24][u]=A[u][24]=A[24][v]=A[v][24]=0;
  }eligible+=has;
 }
 cert.close();pending.close();ck(cert.good()&&pending.good());
 cout<<"one-subdivision eligible kernels "<<eligible<<" candidates "<<count
     <<" exactly optimal "<<opt<<" certified pass "<<passed<<" untouched "<<skipped
     <<" seconds "<<elapsed()<<endl;
}
'''
with tempfile.TemporaryDirectory(prefix="one-subdivision-") as work:
    wd = Path(work)
    (wd / "c.cc").write_text(src)
    cc = shutil.which("c++") or shutil.which("g++")
    assert cc
    subprocess.run([cc, "-O3", "-std=c++17", "c.cc", "-o", "c"], cwd=wd, check=True)
    subprocess.run(["./c"], cwd=wd, timeout=260, check=True)
    hist, examples = Counter(), {}
    digest = hashlib.sha256()
    with (wd / "cert").open("rb") as f:
        for record in f:
            digest.update(record)
            row = record.decode().split()
            key = tuple(map(int, row[3:5]))
            hist[key] += 1
            examples.setdefault(key, record.decode().strip())
    print("(attained numerator, upper numerator)/8", dict(hist),
          "certificate SHA256", digest.hexdigest(), "examples", examples, flush=True)
    pending = (wd / "pending").read_text().splitlines()
    print("unresolved optima", len(pending), "first ten", pending[:10], flush=True)

    # Resolve residuals in this same run while time permits. All nonterminal
    # marginals may start above target; deletion to equality preserves the joint.
    if pending and time.monotonic()-start < 267:
        import networkx as nx
        import numpy as np
        from scipy.optimize import linprog
        from sympy import Matrix, Rational
        from functools import lru_cache

        def q(x):
            return Fraction(float(x)).limit_denominator(10**6)

        def lp(g6):
            G = nx.from_graph6_bytes(g6.encode())
            u, v = sorted(G[24])
            H = G.subgraph(range(24))
            masks = []
            for flags in range(4):
                fixed = [t for j,t in enumerate((u,v)) if flags >> j & 1]
                avail = set(H)-{u,v}
                for t in fixed:
                    avail.difference_update(H[t])
                base = sum(1<<t for t in fixed)
                for clique in (nx.find_cliques(nx.complement(H.subgraph(avail)))
                               if avail else [[]]):
                    masks.append(base + sum(1<<t for t in clique))
            oth = sorted(set(H)-{u,v})
            A = np.array([[(m>>i)&1 for m in masks] for i in [u,v]+oth], dtype=np.int8)
            J = A[0]*A[1]
            E = np.vstack([np.ones(len(masks), dtype=np.int8), A[:2]])
            B = -A[2:]
            res = linprog(-J, A_eq=E,b_eq=[1,3/8,3/8],A_ub=B,
                          b_ub=[-3/8]*22,bounds=(0,None),method="highs-ds")
            if not res.success:
                raise RuntimeError(res.message)
            xs = [(m,q(x)) for m,x in zip(masks,res.x) if x>1e-10]
            assert sum(x for m,x in xs)==1 and all(x>=0 for m,x in xs)
            marg = [sum(x for m,x in xs if m>>i&1) for i in range(24)]
            assert marg[u]==marg[v]==Fraction(3,8) and min(marg)>=Fraction(3,8)
            value = sum(x for m,x in xs if m>>u&m>>v&1)
            y = list(map(q,res.eqlin.marginals))
            z = list(map(q,res.ineqlin.marginals))
            assert max(z)<=0
            den = math.lcm(*(a.denominator for a in y+z))
            yi,zi = ([int(den*a) for a in s] for s in (y,z))
            assert all(yi[0]+yi[1]*(m>>u&1)+yi[2]*(m>>v&1)
                       -sum(k for i,k in zip(oth,zi) if m>>i&1)
                       <= -den*(m>>u&m>>v&1) for m in masks)
            assert -value==y[0]+Fraction(3,8)*(sum(y[1:])-sum(z))
            if value<Fraction(1,8):
                cliques = list(nx.find_cliques(nx.complement(G)))
                C = np.array([[int(i in c) for i in range(25)] for c in cliques],dtype=np.int8)
                sep = linprog(-np.ones(25), A_ub=C,b_ub=np.ones(len(C)),
                              bounds=(0,None),method="highs-ds")
                assert sep.success
                weights = list(map(q,sep.x));D=math.lcm(*(a.denominator for a in weights))
                w=[int(a*D) for a in weights];assert min(w)>=0
                N=[sum(1<<j for j in G[i]) for i in G]
                @lru_cache(None)
                def mwis(s):
                    if not s:return 0
                    b=s&-s;i=b.bit_length()-1;r=s^b
                    return max(mwis(r),w[i]+mwis(r&~N[i]))
                M=mwis((1<<25)-1);assert 8*M<3*sum(w)
                print("STRICT",g6,"weights",w,"M",M,"W",sum(w),flush=True)
            return str(value),[(hex(m),str(x)) for m,x in xs]

        exact = Counter()
        for row in pending:
            if time.monotonic()-start>282:
                break
            graph = row.split()[0]
            val, witness = lp(graph)
            if val not in exact:
                print("LP exact",val,graph,"support before nonterminal thinning",witness,flush=True)
            exact[val]+=1
        print("additional exact LP optima",dict(exact),flush=True)
```
