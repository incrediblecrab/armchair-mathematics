```python
import os, time, shutil, subprocess, tempfile
from pathlib import Path
from math import comb
from fractions import Fraction
from functools import cache
from collections import Counter
import numpy as np

# t = projected corank, n = remaining kernel dimension. For a strict
# nontop superflat of rank gap g, (1-x)[g+1]_x H_w = H_w - x^d H_w(1/x).
# This makes it possible to aggregate all unshifted H_w in just one vector.
cpp=r'''
#include <gmpxx.h>
#include <vector>
#include <fstream>
#include <cstdlib>
#include <algorithm>
using Z=mpz_class;
using P=std::vector<Z>;
using namespace std;
void add(P &v,const P &w,const Z &m,int s){
 for(size_t i=0;i<w.size();++i)
  if(s>0) mpz_addmul(v[i].get_mpz_t(),w[i].get_mpz_t(),m.get_mpz_t());
  else mpz_submul(v[i].get_mpz_t(),w[i].get_mpz_t(),m.get_mpz_t());
}
int main(int argc,char**argv){
 int T=atoi(argv[1]),K=atoi(argv[2]); ofstream out(argv[3]);
 vector<vector<Z>> G(K+1,vector<Z>(K+1));
 for(int n=0;n<=K;++n){G[n][0]=G[n][n]=1;for(int j=1;j<n;++j)G[n][j]=G[n-1][j-1]+(G[n-1][j]<<j);}
 vector<vector<P>> H(T+1,vector<P>(K+1));
 for(int t=0;t<=T;++t){
  vector<P> W(K+1);
  for(int n=0;n<=K;++n){
   int d=t+n; W[n].resize(d+1);
   if(!d){H[t][n]={1};continue;}
   for(int s=0;s<t;++s)if(s||n){
    Z m=1;if(s)mpz_bin_uiui(m.get_mpz_t(),t+1,t-s);
    m<<=(t-s)*n;
    add(W[n],H[s][n],m,(t-s)%2?1:-1);
   }
   P V=W[n];
   for(int h=0;h<n;++h)add(V,W[h],G[n][h],(n-h)%2?-1:1);
   P p(d); Z run=d%2?1:-1;
   for(int i=0;i<=(d-1)/2;++i){run+=V[i]-V[d-i]; p[i]=p[d-1-i]=run;}
   if(t==T){
    for(auto &c:p)out<<c.get_str(16)<<" ";out<<"\n";
   }else{
    H[t][n]=p;
    for(int i=0;i<d;++i)W[n][i]-=p[i];
   }
  }
 }
}
'''
def half(h):
    if len(h)%2:return h
    q=[h[0]]
    for c in h[1:-1]:q.append(c-q[-1])
    assert q[-1]==h[-1]
    return q

def sign(p,s):
    a,b=s.numerator,s.denominator
    e=b.bit_length()-1
    v=p[-1]
    for i,c in enumerate(reversed(p[:-1]),1):
        v=(c<<(i*e))-a*v
    return (v>0)-(v<0)

def sep(h,old=None):
    p=half(h); n=(len(p)-1)//2
    if old and all(sign(p,s)==(-1)**i for i,s in enumerate(old)):return old
    e=max(1,max((c.bit_length()-p[0].bit_length()+j+2)//j for j,c in enumerate(p) if j))+1
    for level in (4,6,8,10):
        L=1<<level
        grid=[Fraction(0)]+[Fraction(L+i,L<<(j+1)) for j in reversed(range(e)) for i in range(L)]+[Fraction(1)]
        changes=[]; last=0
        for i,s in enumerate(grid):
            v=sign(p,s)
            if v and v!=last:changes.append(i);last=v
        if len(changes)==n+1:
            ss=[grid[0]]+[grid[(i+j-1)//2] for i,j in zip(changes[1:],changes[2:]+[len(grid)])]
            if not all(sign(p,s)==(-1)**i for i,s in enumerate(ss)):ss=[grid[i] for i in changes]
            return ss
    return None

@cache
def G(n,j):
    if j in (0,n):return 1
    return G(n-1,j-1)+(G(n-1,j)<<j)

def pg(h):
    return [(i,[(j,G(h-i,j-i)) for j in range(i+1,h+1)]) for i in range(h+1)]

def split(a,b):
    return [(i+j,[(u*(b+1)+v,G(a-i,u-i)*G(b-j,v-j))
                  for u in range(i,a+1) for v in range(j,b+1) if u+v>i+j])
            for i in range(a+1) for j in range(b+1)]

def lift(B,k):
    rows=[(0,0)]+[(u,j) for u in range(1,len(B)) for j in range(k+1)]
    return [(B[u][0]+j,[(1+(v-1)*(k+1)+e,a*G(k-j,e-j)<<((B[v][0]-B[u][0])*(k-e)))
                          for v,a in [(u,1)]+B[u][1] if v
                          for e in range(j,k+1) if (u,j)!=(v,e)]) for u,j in rows]

def seed(q):
    def ext(B,v):
        for b in B:v=min(v,v^b)
        return tuple(sorted([min(b,b^v) for b in B]+[v],reverse=True)) if v else B
    pts=[]
    for y in range(16):
        a,b,c,d=[(y>>i)&1 for i in range(4)]
        pts.append(1+2*y+32*a*b+64*a*c+128*(a*d if q==0 else b*c))
    spans={()}
    for v in pts:spans.update([ext(B,v) for B in spans])
    flats=sorted(((len(B),sum(1<<j for j,v in enumerate(pts) if ext(B,v)==B))
                  for B in spans),reverse=True)
    mask=np.array([m for r,m in flats],dtype=np.int64); typ=[]; kinds=[]; lut={}
    for i,(r,m) in enumerate(flats):
        key=(r,tuple(sorted(Counter(typ[t] for t in np.flatnonzero((mask[:i]&m)==m)).items())))
        if key not in lut:lut[key]=len(kinds);kinds.append(key)
        typ.append(lut[key])
    n=len(kinds)
    return [(r,[(n-1-i,m) for i,m in row]) for r,row in reversed(kinds)]

def decorate(E,k,D):
    Y=[None]*len(D)
    for i in reversed(range(len(D))):
        r,row=D[i]; p=E[k-r]; d=len(p)
        V=[0]*(d+1)
        for t,m in row:
            if not (D[t][0]-r)%2:m=-m
            for j,c in enumerate(Y[t]):V[j]+=m*c
        v=list(p); run=0
        for j in range((d+1)//2):
            run+=V[j]-V[d-j];v[j]=v[d-1-j]=p[j]+run
        assert min(v)>0
        Y[i]=v
    return Y[0]

with tempfile.TemporaryDirectory() as td:
    path=Path(td); cc=shutil.which("g++")
    print("C++:",cc,flush=True)
    (path/"solve.cpp").write_text(cpp)
    cmd=subprocess.run([cc,"-O3","-std=c++17",str(path/"solve.cpp"),"-lgmpxx","-lgmp","-o",str(path/"solve")],
                       capture_output=True,text=True)
    print("compiler status",cmd.returncode,cmd.stderr[:800],flush=True)
    if cmd.returncode:raise SystemExit
    ev=[seed(0),seed(1)]
    for T,k in [(3,0),(11,4),(11,48),(11,96),(11,192),(12,192),(191,12)]:
        start=time.monotonic()
        subprocess.run([str(path/"solve"),str(T),str(k),str(path/"out")],check=True)
        with (path/"out").open() as f:E=[[int(c,16) for c in line.split()] for line in f]
        h=E[k]
        if (T,k)==(3,0):assert h==[3,11,3]
        if (T,k)==(11,4):assert h[0]==12373563490883595
        print("projected rank, kernel dim, H degree, constant bit length, solver seconds:",
              T,k,len(h)-1,h[0].bit_length(),round(time.monotonic()-start,2),flush=True)
        ss=sep(h); assert ss is not None
        if k<12:continue
        fam=[("PG8-PG6",lift(pg(2),6)),("split 6+6",split(6,6)),("split 2+10",split(2,10)),
             ("PG12",pg(12))]+[(f"eval{q}+{a}",lift(ev[q],a)) for q in range(2) for a in (0,4)]
        common=0
        for label,D in fam:
            p=decorate(E,k,D); s=sep(p,ss)
            if s is None:
                print("INCONCLUSIVE",T,k,label,flush=True)
                break
            common+=s is ss
        print("empty plus",len(fam),"decorations; share empty separator",common,
              "of",len(fam),"total seconds",round(time.monotonic()-start,2),flush=True)
```
