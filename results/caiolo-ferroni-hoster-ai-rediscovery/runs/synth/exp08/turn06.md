```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time
import numpy as np

def seed(q):
    def ext(B,v):
        for b in B: v=min(v,v^b)
        return tuple(sorted([min(b,b^v) for b in B]+[v],reverse=True)) if v else B
    pts=[]
    for y in range(16):
        a,b,c,d=[(y>>i)&1 for i in range(4)]
        pts.append(1+2*y+32*a*b+64*a*c+128*(a*d if q==0 else b*c))
    spans={()}
    for v in pts: spans.update([ext(B,v) for B in spans])
    flats=sorted(((len(B),sum(1<<j for j,v in enumerate(pts) if ext(B,v)==B))
                  for B in spans),reverse=True)
    mask=np.array([m for r,m in flats],dtype=np.int64)
    typ=[]; lut={}; kinds=[]
    for i,(r,m) in enumerate(flats):
        key=(r,tuple(sorted(Counter(typ[t] for t in np.flatnonzero((mask[:i]&m)==m)).items())))
        if key not in lut: lut[key]=len(kinds); kinds.append(key)
        typ.append(lut[key])
    return kinds  # top first, bottom last

cpp=r'''
#include <gmpxx.h>
#include <vector>
#include <fstream>
using namespace std;
using Z=mpz_class; using P=vector<Z>;
void add(P &v,const P &w,const Z &m,int s){
 for(size_t i=0;i<w.size();++i)
  if(s>0)mpz_addmul(v[i].get_mpz_t(),w[i].get_mpz_t(),m.get_mpz_t());
  else mpz_submul(v[i].get_mpz_t(),w[i].get_mpz_t(),m.get_mpz_t());
}
void print(ofstream &out,P &p){for(auto &z:p)out<<z.get_str(16)<<" ";out<<"\n";}
int main(int argc,char**argv){
 ifstream in(argv[1]);ofstream out(argv[2]);int N,K;in>>N>>K;
 vector<int> r(N);vector<vector<pair<int,int>>> up(N);
 for(int u=0;u<N;++u){int l;in>>r[u]>>l;while(l--){int v,m;in>>v>>m;up[u].push_back({v,m});}}
 vector<vector<Z>> G(K+1,vector<Z>(K+1));
 for(int n=0;n<=K;++n){G[n][0]=G[n][n]=1;for(int j=1;j<n;++j)G[n][j]=G[n-1][j-1]+(G[n-1][j]<<j);}
 vector<P> F(K+1);F[0]={1};print(out,F[0]);
 for(int n=1;n<=K;++n){
  P v(n+2),p(n+1);for(int j=0;j<n;++j)add(v,F[j],G[n][j],(n-j)%2?1:-1);
  Z run=0;for(int i=0;i<=n/2;++i){run+=v[i]-v[n+1-i];p[i]=p[n-i]=run;}
  F[n]=p;print(out,p);
 }
 vector<vector<P>> H(N,vector<P>(K+1));
 for(int u=0;u<N;++u){
  vector<P> W(K+1);
  for(int n=0;n<=K;++n){
   int d=r[0]-r[u]+n;W[n].resize(d+1);
   if(!d){H[u][n]={1};continue;}
   for(auto [v,a]:up[u])if(v||n){
    int g=r[v]-r[u];Z m=Z(a)<<(g*n);add(W[n],H[v][n],m,g%2?1:-1);
   }
   P V=W[n];for(int h=0;h<n;++h)add(V,W[h],G[n][h],(n-h)%2?-1:1);
   P p(d);Z run=d%2?1:-1;
   for(int i=0;i<=(d-1)/2;++i){run+=V[i]-V[d-i];p[i]=p[d-1-i]=run;}
   if(u==N-1)print(out,p);
   else{H[u][n]=p;for(int i=0;i<d;++i)W[n][i]-=p[i];}
  }
 }
}
'''

@cache
def gaussian(n,j):
    if j in (0,n): return 1
    return gaussian(n-1,j-1)+(gaussian(n-1,j)<<j)

def gamma(p):
    d=len(p)-1; out=[]
    for i in range(d//2+1):
        out.append(p[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(out)))
    assert min(out)>=0
    return out

def value(p,a,b):
    # b^degree p(-a/b), exactly.
    e=b.bit_length()-1; assert b==1<<e
    v=p[-1]
    for i,c in enumerate(reversed(p[:-1]),1): v=(c<<(i*e))-a*v
    return v

def sep(p):
    n=(len(p)-1)//2
    e=max(1,max((c.bit_length()-p[0].bit_length()+j+2)//j for j,c in enumerate(p) if j))+1
    for level in (4,6,8,10):
        L=1<<level
        grid=[Fraction(0)]+[Fraction(L+i,L<<(j+1)) for j in reversed(range(e)) for i in range(L)]
        changes=[]; last=0
        for i,s in enumerate(grid):
            v=value(p,s.numerator,s.denominator); sg=(v>0)-(v<0)
            if sg and sg!=last: changes.append(i);last=sg
        if len(changes)==n+1:
            ss=[grid[0]]+[grid[(i+j-1)//2] for i,j in zip(changes[1:],changes[2:]+[len(grid)])]
            if all((-1)**i*value(p,s.numerator,s.denominator)>0 for i,s in enumerate(ss)): return ss
    raise ArithmeticError("no witnesses")

def uniform_bound(k,E,g):
    ss=sep(E[k]); worst=one=0; where=None
    for i,s in enumerate(ss):
        a,b=s.numerator,s.denominator
        es=[value(p,a,b) for p in E[:k+1]]; sig=(-1)**i; base=sig*es[k]; assert base>0
        ab=[1]; ba=[1]
        for j in range(k//2): ab.append(ab[-1]*a*b)
        for j in range(k): ba.append(ba[-1]*(b-a))
        total=badpart=0
        for j in range(1,k+1):
            t=es[k-j]*sig*gaussian(k,j)
            for l,z in enumerate(g[j]):
                term=t*z*ab[l]*ba[j-2*l]*(-1)**l
                total+=abs(term)
                if term<0: badpart-=term
        ppm=(total*1000000+base-1)//base
        one=max(one,(badpart*1000000+base-1)//base)
        if ppm>worst: worst=ppm;where=s
    return len(ss),worst,one,str(where)

def pg_vertical(E,F,k,a):
    h=list(E[k])
    for j in range(1,a+1):
        for i,c in enumerate(F[j]):
            m=c*gaussian(a,j)
            for l,z in enumerate(E[k-j]): h[i+l]+=m*z
    return h

with TemporaryDirectory() as td:
    path=Path(td); (path/"sol.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(path/"sol.cpp"),"-lgmpxx","-lgmp","-o",str(path/"sol")],check=True)
    for q in (0,1):
        tm=time.monotonic(); B=seed(q); K=192
        lines=[f"{len(B)} {K}"]+[" ".join(map(str,[r,len(row)]+[c for p in row for c in p])) for r,row in B]
        (path/"in").write_text("\n".join(lines))
        subprocess.run([str(path/"sol"),str(path/"in"),str(path/"out")],check=True)
        with (path/"out").open() as f: rows=[[int(z,16) for z in line.split()] for line in f]
        F,E=rows[:K+1],rows[K+1:]; assert len(E)==K+1
        g=[gamma(p) for p in F]
        for k in (4,12,48,96,192):
            print("Q, k, degree, (#witnesses, absolute ppm, adverse-sign ppm, absolute argmax), sec",
                  q,k,len(E[k])-1,uniform_bound(k,E,g),round(time.monotonic()-tm,2),flush=True)
            if k==4:
                h=pg_vertical(E,F,k,2)
                print("rank 12, 259 points, vertical PG(dim-vector 2); exact gamma",q,gamma(h),flush=True)
                print("witnesses",q,*map(str,sep(E[k])),flush=True)
```
