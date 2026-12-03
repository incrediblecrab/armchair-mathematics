```python
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"

import subprocess, tempfile, time
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from math import comb, factorial, gcd, lcm
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

start = time.monotonic()
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
constexpr int N=15,H=26;
using Tri=array<array<int,3>,H>;
using Ord=array<int,N>;
using U=uint32_t;
U bit(int i){return U(1)<<i;}
int lo(U s){return __builtin_ctz(s);}
struct Map{
 int n,h,rot[2][N][N]{},face[N][N]{},deg[N]{};
 Map(int n,const Tri&t):n(n),h(2*n-4){
  for(int f=0;f<h;f++)for(int j=0;j<3;j++){
   int u=t[f][j],v=t[f][(j+1)%3],w=t[f][(j+2)%3];
   assert(u!=v && v!=w && w!=u && !rot[0][u][v]);
   rot[0][u][v]=w+1;rot[1][u][w]=v+1;face[u][v]=f;deg[u]++;
  }
 }
 pair<string,int> canon(vector<Ord>* orders=nullptr)const{
  int peak=0;
  for(int u=0;u<n;u++)for(int v=0;v<n;v++)if(rot[0][u][v])
   peak=max(peak,(N*deg[u]+deg[v])*N+max(deg[rot[0][u][v]-1],deg[rot[1][u][v]-1]));
  string best,s;s.reserve(8*N);int aut=0;
  for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(rot[0][a][b])
   for(const auto&r:rot){
    if((N*deg[a]+deg[b])*N+deg[r[a][b]-1]!=peak)continue;
    int id[N]{},back[N],num=1;Ord ord{};ord[0]=a;back[a]=b;id[a]=1;s.clear();
    for(int j=0;j<num;j++){
     int u=ord[j],v=back[u];s.push_back(deg[u]);
     for(int k=0;k<deg[u];k++){
      if(!id[v]){ord[num]=v;id[v]=++num;back[v]=u;}
      s.push_back(id[v]);v=r[u][v]-1;
     }
     assert(v==back[u]);
    }
    assert(num==n);
    if(!aut || s<best){best=s;aut=0;if(orders)orders->clear();}
    if(s==best){aut++;if(orders)orders->push_back(ord);}
   }
  return {best,aut};
 }
};
vector<Tri> level[N+1];unordered_set<string> seen;long long mass;
void add(int n,const Tri&t){
 Map m(n,t);auto [s,a]=m.canon();
 if(seen.insert(s).second){
  assert(12*(n-2)%a==0);mass+=12*(n-2)/a;level[n].push_back(t);
 }
}
void grow(int n){
 seen.clear();mass=0;
 if(n==6){
  Tri t{};
  for(int i=2;i<n;i++){int j=i+1==n?2:i+1;
   t[2*(i-2)]={0,i,j};t[2*(i-2)+1]={1,j,i};}add(n,t);
 }
 for(const Tri&t:level[n-1]){
  int z=n-1;Map m(z,t);
  for(int u=0;u<z;u++){
   int ring[N],d=m.deg[u],v=0;while(!m.rot[0][u][v])v++;
   for(int i=0;i<d;i++){ring[i]=v;v=m.rot[0][u][v]-1;}
   for(int i=0;i<d;i++)for(int j=i+2;j<d && j-i<=d-2;j++){
    Tri s=t;
    for(int l=i;l<j;l++)for(int&x:s[m.face[u][ring[l]]])if(x==u)x=z;
    s[m.h]={u,ring[i],z};s[m.h+1]={z,ring[j],u};add(n,s);
   }
  }
 }
 for(const Tri&t:level[n-3]){
  int h=2*(n-3)-4;
  for(int f=0;f<h;f++){
   Tri s=t;int q=h;
   for(int mask=1;mask<8;mask++){
    auto a=t[f];for(int j=0;j<3;j++)if(mask&(1<<j))a[j]=n-3+j;
    if(__builtin_popcount(mask)%2==0)swap(a[1],a[2]);s[mask==1?f:q++]=a;
   }
   assert(q==2*n-4);add(n,s);
  }
 }
}
void bk(const U *closed,U R,U P,U X){
 if(!P){if(!X)cout<<" "<<R;return;}
 int u=lo(X?X:P);
 for(U c=P&closed[u];c;c&=c-1){
  int v=lo(c);U b=bit(v),ok=~closed[v];bk(closed,R|b,P&ok,X&ok);P^=b;X|=b;
 }
}
void emit(const Tri&t){
 Map m(N,t);vector<Ord> ord;int aut=m.canon(&ord).second;
 U nb[H]{},image[H]{},closed[H];bool edge[H][H]{};
 for(int f=0;f<H;f++)for(int j=0;j<3;j++){
  int v=m.face[t[f][(j+1)%3]][t[f][j]];nb[f]|=bit(v);edge[f][v]=true;
 }
 for(int f=0;f<H;f++){
  assert(__builtin_popcount(nb[f])==3 && !edge[f][f]);closed[f]=nb[f]|bit(f);
  for(U q=nb[f];q;q&=q-1){int v=lo(q);assert(edge[v][f] && !(nb[v]&nb[f]));}
 }
 string g(1,63+H);int used=0,val=0;
 for(int j=1;j<H;j++)for(int i=0;i<j;i++){
  val=2*val+edge[i][j];if(++used==6){g.push_back(63+val);val=used=0;}
 }
 if(used)g.push_back(63+(val<<(6-used)));
 for(const auto&o:ord){
  int p[N];for(int i=0;i<N;i++)p[ord[0][i]]=o[i];
  for(int f=0;f<H;f++){
   int a=p[t[f][0]],b=p[t[f][1]],c=p[t[f][2]];
   if(m.rot[0][a][b]!=c+1)swap(a,b);
   assert(m.rot[0][a][b]==c+1);image[f]|=bit(m.face[a][b]);
  }
 }
 cout<<g<<" "<<aut;
 U all=bit(H)-1;
 for(U free=all;free;){
  U o=image[lo(free)];assert(o && !(o&~free));
  for(U s=o;s;s&=s-1)assert(image[lo(s)]==o);
  cout<<" "<<o;free^=o;
 }
 cout<<" |";bk(closed,0,all,0);cout<<"\n";
}
int main(){
 ios::sync_with_stdio(false);
 for(int n=6;n<=N;n++)grow(n);
 cout<<level[N].size()<<" "<<mass<<"\n";
 for(const auto&t:level[N])emit(t);
}
'''

if hasattr(np, "bitwise_count"):
    pop = np.bitwise_count
else:
    lut = np.array([i.bit_count() for i in range(65536)], dtype=np.uint8)
    def pop(x):
        return lut[x & 65535] + lut[x >> 16]

def intvec(vals, cap):
    fr = [F(float(z)).limit_denominator(cap) for z in vals]
    den = lcm(*(x.denominator for x in fr))
    num = [x.numerator*(den//x.denominator) for x in fr]
    d = gcd(*num)
    if not d:
        return None
    return [x//d for x in num]

def graph_nb(g):
    nb = [0]*26
    k = 0
    for j in range(1,26):
        for i in range(j):
            if (g[1+k//6]-63) & (32 >> (k%6)):
                nb[i] |= 1<<j
                nb[j] |= 1<<i
            k += 1
    return nb

def exact_mwis(nb, weights):
    @lru_cache(None)
    def a(s):
        if not s:
            return 0
        b = s & -s
        v = b.bit_length()-1
        return max(a(s^b),weights[v]+a((s^b)&~nb[v]))
    return a((1<<len(nb))-1)

def certify(g, orb, masks, aut):
    k = len(orb)
    sz = np.array([o.bit_count() for o in orb], dtype=np.int64)
    ms = np.array(masks+[o & -o for o in orb],dtype=np.uint32)
    P = pop(ms[:,None] & np.array(orb,dtype=np.uint32)).astype(np.int64)
    card = P.sum(axis=1)
    alpha = int(card.max())
    Mf = P.astype(float)
    nb = graph_nb(g)
    for retry in range(3):
        if retry==0:
            active = (card>=alpha-2) | (card==1)
        else:
            active = np.ones(len(ms),dtype=bool)
        while True:
            keys = np.flatnonzero(active)
            if retry==2:
                keys = keys[::-1]
            lp = linprog(np.ones(len(keys)), A_ub=-Mf[keys].T, b_ub=-sz,
                         bounds=(0,None),method="highs-ds")
            assert lp.success, (g,lp.message)
            w = np.maximum(0.,-lp.ineqlin.marginals)
            value = np.einsum("ij,j->i",Mf,w)
            missed = np.flatnonzero((~active) & (value>1+1e-9))
            if not len(missed):
                break
            active[missed[np.argsort(value[missed])[-48:]]] = True
        supp = np.flatnonzero(lp.x>1e-11)
        idx = keys[supp]
        for cap in (100000,10000000):
            mult = intvec(lp.x[supp],cap)
            ow = intvec(w,cap)
            if mult is None or ow is None or not min(mult)>0:
                continue
            typ = np.int64 if max(sum(mult),sum(ow)) < 2**55 else object
            cov = np.asarray(mult,dtype=typ) @ P[idx]
            W = sum(x*int(n) for x,n in zip(ow,sz))
            A = int((P @ np.asarray(ow,dtype=typ)).max())
            total = sum(mult)
            if not A or min(cov)<=0:
                continue
            lower = F(W,A)
            upper = max(F(total*int(n),int(c)) for n,c in zip(sz,cov))
            if upper!=lower:
                continue
            law = [(int(ms[j]),a) for j,a in zip(idx,mult)]
            for s,z in law:
                m=s
                while m:
                    b=m&-m
                    assert not (nb[b.bit_length()-1] & s)
                    m ^= b
            weights = [next(x for o,x in zip(orb,ow) if o>>v&1) for v in range(26)]
            if 3*W>8*A:
                assert sum(weights)==W and exact_mwis(nb,weights)==A
                print("OBSTRUCTION:",g.decode(),weights,W,A,3*W-8*A,flush=True)
            return lower,alpha,(g.decode(),aut,orb,law,weights,W,A)
    return None

def short_law(row):
    import networkx as nx
    graph,aut,orb,oldlaw,weights,W,A = row
    G=nx.from_graph6_bytes(graph.encode())
    assert nx.check_planarity(G)[0] and nx.node_connectivity(G)==3
    assert exact_mwis(graph_nb(graph.encode()),weights)==A
    group=list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    assert len(group)==aut
    for o in orb:
        v=(o&-o).bit_length()-1
        assert {p[v] for p in group}=={i for i in G if o>>i&1}
    cols={}
    for I in nx.find_cliques(nx.complement(G)):
        if sum(weights[v] for v in I)!=A:
            continue
        s=sum(1<<v for v in I)
        cols.setdefault(tuple((s&o).bit_count() for o in orb),s)
    M=np.array(list(cols),dtype=np.int64).T
    sizes=np.array([o.bit_count() for o in orb],dtype=np.int64)
    law=oldlaw
    for total in range(1, min(80,sum(x for _,x in oldlaw))+1):
        need=(total*A*sizes+W-1)//W
        if sum(need)>total*max(map(sum,cols)):
            continue
        D=np.vstack([M,np.ones(len(cols),dtype=int)])
        res=milp(np.linspace(0,1,len(cols)),integrality=np.ones(len(cols)),
                 bounds=Bounds(0,total),constraints=LinearConstraint(
                 D,np.r_[need,total],np.r_[np.full(len(orb),np.inf),total]),
                 options={"time_limit":0.5})
        if res.x is None:
            continue
        z=np.rint(res.x).astype(int)
        if min(z)>=0 and sum(z)==total and all(M@z>=need):
            law=[(s,int(i)) for s,i in zip(cols.values(),z) if i]
            break
    cov=[0]*26
    for s,x in law:
        I=[v for v in G if s>>v&1]
        assert not G.subgraph(I).number_of_edges()
        for p in group:
            for v in I:
                cov[p[v]]+=x
    t=sum(x for _,x in law)
    assert F(min(cov),aut*t)==F(A,W)
    print("certificate:",dict(graph6=graph,aut=aut,W=W,A=A,w=weights,law=law,
          denominator_before_symmetrizing=t,
          marginals=dict(Counter(str(F(c,aut*t)) for c in cov))),flush=True)

with tempfile.TemporaryDirectory(prefix="ht26-recheck-") as tmp:
    path=Path(tmp)
    (path/"c.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"c.cpp"),"-o",str(path/"c")],
                   check=True,timeout=40)
    with (path/"census").open("wb") as out:
        subprocess.run([str(path/"c")],stdout=out,check=True,timeout=90)
    hist=Counter(); alph=Counter(); joint=Counter(); failures=[]; heads={}
    with (path/"census").open("rb") as f:
        c,mass=map(int,f.readline().split())
        def rooted(n):
            m=n-3
            return 2*factorial(4*m+1)//(factorial(m+1)*factorial(3*m+2))
        target=sum((-1)**k*F(13,13-k)*rooted(15-k)*comb(26-2*k,k)
                   for k in range(13) if k<=26-2*k)
        assert mass==target==1812281 and c==12400
        print("regenerated full census:",c,"rooted mass",mass,flush=True)
        for i,line in enumerate(f,1):
            left,right=line.split(b"|")
            graph,aut,*orbs=left.split()
            result=certify(graph,list(map(int,orbs)),list(map(int,right.split())),int(aut))
            if result is None:
                failures.append(graph.decode())
            else:
                q,a,row=result
                hist[q]+=1;alph[a]+=1;joint[a,q]+=1
                if q>=F(18,7):
                    heads.setdefault(q,[]).append(row)
            if i%3000==0:
                print("checked",i,"unresolved",len(failures),"seconds",
                      round(time.monotonic()-start,1),flush=True)
            if time.monotonic()-start>267:
                break
    print("processed",i,"of",c,"unresolved graph6",failures,flush=True)
    print("alpha histogram",dict(sorted(alph.items())),flush=True)
    print("exact chi_f histogram",{str(q):hist[q] for q in sorted(hist)},flush=True)
    print("joint cells above 5/2",
          {(a,str(q)):v for (a,q),v in sorted(joint.items()) if q>F(5,2)},flush=True)
    if heads:
        for row in heads[max(heads)][:3]:
            short_law(row)
        nonuniform=[(q,r) for q,rr in heads.items() for r in rr if len(set(r[4]))>1]
        if nonuniform:
            q=max(q for q,r in nonuniform)
            short_law(min((r for s,r in nonuniform if s==q),key=lambda r:len(r[3])))
print("elapsed",round(time.monotonic()-start,2),flush=True)
```
