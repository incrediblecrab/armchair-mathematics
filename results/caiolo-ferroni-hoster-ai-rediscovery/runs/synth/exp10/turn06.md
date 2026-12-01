```python
from math import comb, prod
from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time

def input_table(p,q):
    def rk(s): return sum(i-1 for i in s)
    def sub(i):
        return [(u,comb(i,u)) for u in [0,*range(2,i+1)]]
    types=set()
    for P in [(p,q),(p+q,)]:
        for t in product(*(sub(i) for i in P)):
            types.add(tuple(sorted(u for u,m in t if u)))
    types=sorted(types,key=lambda s:(rk(s),s))
    out=[f"{len(types)} {types.index(tuple(sorted((p,q))))} {p} {q}"]
    for s in types:
        E=Counter()
        for t in product(*(sub(i) for i in s)):
            E[tuple(sorted(u for u,m in t if u))]+=prod(m for u,m in t)
        out.append(f"{rk(s)} {len(E)}")
        out.extend(f"{types.index(u)} {m}" for u,m in E.items())
    # Nonempty flats in the deletion (a cycle).
    E=[(types.index((i,) if i else ()),comb(p+q,i) if i else 1)
       for i in [0,*range(2,p+q)]]
    out.append(str(len(E)));out.extend(f"{u} {m}" for u,m in E)
    E=[(types.index(tuple(sorted((p-i,q-h)))),i+h,comb(p,i)*comb(q,h))
       for i in range(p-1) for h in range(q-1) if i+h]
    out.append(str(len(E)));out.extend(f"{u} {m} {z}" for u,m,z in E)
    return "\n".join(out)+"\n"

cpp=r'''
#include <gmpxx.h>
#include <vector>
#include <map>
#include <iostream>
#include <algorithm>
#include <array>
using namespace std;
using Z=mpz_class;
int B;
int bits(const Z&z){return z==0?0:mpz_sizeinbase(z.get_mpz_t(),2);}
int tri(int j){return j*(j-1)/2;}
int ex(int n){return B?max(0,n-B):0;}
struct P{
 vector<Z> c; Z err=0,mx=0; int e=0,mag=0;
 P(){}
 P(int n,int a):c(n),e(a){}
 void end(){mx=0;for(auto& x:c)if(mpz_cmpabs(x.get_mpz_t(),mx.get_mpz_t())>0)mx=abs(x);mag=bits(mx+err);}
};
void add(P&A,const P&C,const Z&n,int shift,int sg,int off=0){
 if(!C.mag || n==0)return;
 int sh=C.e-A.e+shift;
 if(sh+C.mag+bits(n)<=0){++A.err;return;}
 int l=mpz_scan1(n.get_mpz_t(),0), drop=max(l,B?bits(n)-B:0);
 Z m=n>>drop,t;sh+=drop;
 for(int i=0;i<(int)C.c.size();i++){
   if(m==1)t=C.c[i];else t=C.c[i]*m;
   if(sh<0)t>>=-sh;else if(sh)t<<=sh;
   if(sg==1)A.c[i+off]+=t;else A.c[i+off]-=t;
 }
 t=m*C.err;if(drop>l)t+=C.mx+C.err;
 if(sh>=0)t<<=sh;else {t>>=-sh;t+=2;} A.err+=t;
}
P mult(const P&A,const P&C){
 P h(A.c.size()+C.c.size()-1,A.e+C.e);
 for(int i=0;i<(int)A.c.size();i++)for(int j=0;j<(int)C.c.size();j++)
   mpz_addmul(h.c[i+j].get_mpz_t(),A.c[i].get_mpz_t(),C.c[j].get_mpz_t());
 h.err=(A.mx*C.err+C.mx*A.err+A.err*C.err)*min(A.c.size(),C.c.size());
 h.end();return h;
}
P sym(const P&S,int n){
 P f(n+1,S.e);Z v=0;
 for(int i=0;i<=n/2;i++){
   v+=S.c[i];if(i)v-=S.c[n+1-i];
   f.c[i]=f.c[n-i]=v;
 }
 f.err=(n+2)*S.err;f.end();return f;
}
int sgn(int g){return g%2?1:-1;}
using Pair=pair<int,int>;
int main(int argc,char**argv){
 int K=atoi(argv[1]);B=atoi(argv[2]);
 int N,ch,p,q;cin>>N>>ch>>p>>q;int R=K+p+q-1,M=p+q-4;
 vector<int> rk(N);vector<vector<Pair>> ed(N);
 for(int u=0;u<N;u++){int n;cin>>rk[u]>>n;while(n--){int v,b;cin>>v>>b;ed[u].push_back({v,b});}}
 vector<Pair> del;int n;cin>>n;while(n--){int v,b;cin>>v>>b;del.push_back({v,b});}
 vector<array<int,3>> mix;cin>>n;while(n--){int v,b,z;cin>>v>>b>>z;mix.push_back({v,b,z});}
 vector<vector<Z>> g(K+1,vector<Z>(K+1));
 for(int i=0;i<=K;i++){g[i][0]=g[i][i]=1;for(int a=1;a<i;a++)g[i][a]=g[i-1][a-1]+(g[i-1][a]<<a);}
 P one(1,0);one.c[0]=1;one.end();
 vector<vector<P>> H(K+1,vector<P>(N)),F(K+1,vector<P>(M+1)),L=F;
 vector<P> skip(K+1),C(K+1),A(K+1);
 for(int l=0;l<=K;l++){
   map<Pair,P> vert;
   for(int u=0;u<N;u++){
     int y=rk[u],r=y+l;
     if(!r){H[l][u]=one;continue;}
     P S(r,ex(tri(l)+l*y)),D;
     for(auto [v,b]:ed[u]){
       int h=rk[v],delta=y-h;auto id=Pair(v,delta);
       if(!vert.count(id)){
         // The same work scale can be used here as at the target, since y=h+delta.
         P T(r, S.e);
         for(int t=0;t<l;t++)add(T,H[t][v],g[l][t],t*delta,sgn(l-t+delta));
         T.end();vert.emplace(id,move(T));
       }
       if(v==u && u==ch)D=vert.at(id);
       add(S,vert.at(id),Z(b),0,1);
       if(v!=u)add(S,H[l][v],Z(b),l*delta,sgn(delta));
     }
     H[l][u]=sym(S,r-1);
     if(u==ch){
       // Remove steps to strictly larger flats projecting to the chord alone.
       add(S,D,Z(1),0,-1);
       skip[l]=sym(S,r-1);
     }
   }
 }
 P DS(R,ex(tri(K)+K*(p+q-1)));
 for(auto [v,b]:del){
   int y=p+q-1-rk[v];
   for(int l=0;l<=K;l++)add(DS,H[l][v],b*g[K][l],l*y,sgn(K-l+y));
 }
 P base=sym(DS,R-1);
 vector<vector<int>> bi(M+1,vector<int>(M+1));
 for(int i=0;i<=M;i++){bi[i][0]=bi[i][i]=1;for(int h=1;h<i;h++)bi[i][h]=bi[i-1][h]+bi[i-1][h-1];}
 for(int j=0;j<=K;j++){
   vector<P> V(M+1);
   for(int m=1;m<=M;m++){
     int r=j+m;P T(r+1,ex(tri(j)+j*m));
     for(int t=0;t<j;t++)add(T,F[t][m],g[j][t],(j-t)*m,sgn(j-t));
     T.end();V[m]=move(T);
     P S(r+1,ex(tri(j)+j*m));
     add(S,one,Z(1),0,sgn(r));
     for(int h=1;h<=m;h++){
       int z=(m-h)%2?-1:1;
       add(S,V[h],Z(bi[m][h]),0,z);
       if(h<m)add(S,F[j][h],Z(bi[m][h]),0,-z);
     }
     F[j][m]=sym(S,r);
     P h(r,S.e);
     for(int i=0;i<r;i++)h.c[i]=F[j][m].c[i+1]-S.c[i+1];
     h.err=F[j][m].err+S.err;h.end();L[j][m]=move(h);
   }
   int l=K-j;
   C[j]=mult(F[j][1],skip[l]);
   A[j]=P(R,ex(tri(j)+tri(l)+j*M+l*(p+q-2)));
   for(auto [v,m,z]:mix){
     P h=mult(L[j][m],H[l][v]);
     add(A[j],h,Z(z),l*m,1,1);
   }
   A[j].end();
 }
 for(int d=-1;d<=K;d++){
   P h=base;
   if(d>=0)for(int j=0;j<=K;j++){
     Z m=0;
     for(int a=max(0,j-K+d);a<=min(d,j);a++){
       Z z=g[d][a]*g[K-d][j-a];m+=z<<((d-a)*(j-a+1));
     }
     add(h,A[j],m,0,1);
     if(j<=d)add(h,C[j],g[d][j],d-j,1);
   }
   cout<<dec<<d<<" "<<hex<<h.e<<" "<<h.err;
   for(auto&z:h.c)cout<<" "<<z;
   cout<<endl;
 }
}
'''
def run(w,p,q,K,B):
    inp=input_table(p,q)
    proc=subprocess.Popen([str(w/"s"),str(K),str(B)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    proc.stdin.write(inp);proc.stdin.close()
    signsamples=None
    for ln in proc.stdout:
        d,e,E,*c=ln.split()
        d=int(d);e,E=int(e,16),int(E,16);H=[int(z,16) for z in c];n=len(H)-1
        if K==6 and (p,q)==(6,6):
            control={-1:26570808905750473003915275,0:27513467495906417914788900,5:56750159519267742048420900,6:86959010964274275285540900}
            if d in control: assert H[0]==control[d],(d,H[0],control[d])
        if E==0: assert H==H[::-1] and min(H)>0
        def sign(i):
            v=H[-1]
            for z in reversed(H[:-1]):
                v=z-((v*i*i)>>22)
            b=(n+1)*(E+1)
            return 1 if v>b else -1 if v<-b else 0
        if signsamples is None or any(sign(i)!=(-1)**h for h,i in enumerate(signsamples)):
            last=0; bands=[]
            for i in range(2049):
                s=sign(i)
                if not s: continue
                if s!=last: bands.append([i,i]);last=s
                else: bands[-1][1]=i
            signsamples=[(a+b)//2 for a,b in bands]
            assert len(signsamples)==1+n//2,(p,q,K,d,len(signsamples),n,min(H).bit_length()-E.bit_length())
            assert all(sign(i)==(-1)**h for h,i in enumerate(signsamples))
        if d in (-1,0,K//2,K-1,K):
            print((p,q),K,d,"negative half-count",len(signsamples)-1,"scale",e,"margin",min(H).bit_length()-E.bit_length(),"secs",round(time.monotonic()-start,1),flush=True)
    assert proc.wait()==0 and d==K
    print("ALL dimensions certified",p,q,K,flush=True)

start=time.monotonic()
with TemporaryDirectory(dir=".") as tmp:
    w=Path(tmp).resolve()
    (w/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3",str(w/"s.cpp"),"-lgmpxx","-lgmp","-o",str(w/"s")],check=True)
    run(w,6,6,6,0)
    run(w,6,6,192,1850)
```

