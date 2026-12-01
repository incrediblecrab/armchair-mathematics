```python
from itertools import product
from math import comb, prod, lcm
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time, zlib, base64

def table(P):
    def rank(s):
        return sum(s)-max(0,sum(i==p for i,p in zip(s,P))-1)
    flats=[s for s in product(*(range(p+1) for p in P)) if any(s) and not
           (any(i==p for i,p in zip(s,P)) and any(i==p-1 for i,p in zip(s,P)))]
    def key(s,v):
        b=tuple(s[:-1])+(s[-1] if v else 0,)
        c=tuple(sorted(p for i,p in zip(b,P) if i==p))
        return rank(b),int(v),(() if len(c)<2 else (sum(c),) if len(c)==2 else c),sum(b)
    def opt(s):
        return not s[-1] or any(i==p for i,p in zip(s[:-1],P[:-1]))
    rep={}
    for s in flats:
        if opt(s): rep[key(s,False)]=(s,False)
        if s[-1]: rep[key(s,True)]=(s,True)
    keys=sorted(rep)
    lines=[f"{len(keys)} {keys.index(key(P,False))} {keys.index(key(P,True))}"]
    for k in keys:
        s,v=rep[k]
        E=Counter()
        for u in flats:
            if not all(i<=j for i,j in zip(u,s)): continue
            n=prod(comb(j,i) for i,j in zip(u,s))
            if opt(u): E[0,keys.index(key(u,False))]+=n
            if u[-1] and v:
                E[1,keys.index(key(u,True))]+=n
                if opt(u): E[1,keys.index(key(u,False))]-=n
        ee=[(*e,m) for e,m in E.items() if m]
        lines.append(f"{k[0]} {k[1]} {int(k[1] and k[-1]==1)} {len(ee)}")
        lines.extend(f"{q} {c} {m}" for q,c,m in ee)
    return "\n".join(lines)+"\n"

cpp=r'''
#include <gmpxx.h>
#include <vector>
#include <array>
#include <algorithm>
#include <iostream>
#include <map>
#include <tuple>
#include <set>
#include <cstdlib>
using namespace std;
using Z=mpz_class;
int B;
int bits(const Z&z){return z==0?0:mpz_sizeinbase(z.get_mpz_t(),2);}
struct Ball{
 int e=0,mag=0;
 vector<Z> c;
 Z err=0,mx=0;
 bool sym=false;
 Ball(){}
 Ball(int n,int ex):e(ex),c(n){}
 void finish(){mx=0;for(auto &z:c)if(mpz_cmpabs(z.get_mpz_t(),mx.get_mpz_t())>0)mx=abs(z);mag=bits(mx+err);}
};
void add(Ball& A,const Ball& C,const Z& n,int sg){
 if(!C.mag || !sg || n==0)return;
 int sh=C.e-A.e;
 if(sh+C.mag+bits(n)<=0){++A.err;return;}
 int l=mpz_scan1(n.get_mpz_t(),0);
 int drop=max(l,B?bits(n)-B:0);
 Z m=n>>drop,t;
 sh+=drop;
 int L=C.c.size();
 for(int i=0;i<(C.sym?(L+1)/2:L);i++){
   if(m==1)t=C.c[i];else t=C.c[i]*m;
   if(sh<0)t>>=-sh;else if(sh)t<<=sh;
   if(sg==1){A.c[i]+=t;if(C.sym && 2*i!=L-1)A.c[L-1-i]+=t;}
   else {A.c[i]-=t;if(C.sym && 2*i!=L-1)A.c[L-1-i]-=t;}
 }
 t=m*C.err;
 if(drop>l)t+=C.mx+C.err;
 if(sh>=0)t<<=sh;else {t>>=-sh;t+=2;}
 A.err+=t;
}
struct Type{int y,marked,only; vector<array<int,3>> edges;};
int main(int argc,char**argv){
 int K=atoi(argv[1]); B=atoi(argv[2]);
 int N,del,top;cin>>N>>del>>top; vector<Type> ty(N);
 for(auto &u:ty){
   int l;cin>>u.y>>u.marked>>u.only>>l;
   while(l--){int q,c,m;cin>>q>>c>>m;u.edges.push_back({q,c,m});}
 }
 vector<vector<Z>> g(K+1,vector<Z>(K+1));
 for(int i=0;i<=K;i++){g[i][0]=g[i][i]=1;for(int t=1;t<i;t++)g[i][t]=g[i-1][t-1]+(g[i-1][t]<<t);}
 using Key=tuple<int,int,int>;
 map<Key,Ball> F;
 auto ex=[&](int j,int y){return B?max(0,j*(j-1)/2+j*y-B):0;};
 for(int j=0;j<=K;j++){
   map<Key,Ball> V;
   for(int a:set<int>{-1,0,max(0,j-1),j}){
    for(int u=0;u<N;u++){
     auto &U=ty[u];int y=U.y;
     if((a>=0)!=bool(U.marked) || (U.only && j!=a))continue;
     int r=j+y;
     Ball S(r+1,ex(j,y)),one(1,0);one.c[0]=one.mx=one.mag=1;
     add(S,one,Z(1),r%2?1:-1);
     for(auto [q,c,m]:U.edges){
       auto id=make_tuple(q?a:-1,q,c);
       int h=ty[c].y;
       if(!V.count(id)){
         Ball v(j+h+1,ex(j,h));
         for(int t=0;t<j;t++){
           auto term=[&](int b,const Z& n){
             auto it=F.find({t,ty[c].marked?b:-1,c});
             if(it!=F.end())add(v,it->second,n,(j-t)%2?1:-1);
           };
           if(!q)term(-1,g[j][t]<<((j-t)*h));
           else for(int b=max(0,t-j+a);b<=min(a,t);b++){
             if(ty[c].only && t!=b)continue;
             Z n=g[a][b]*g[j-a][t-b];
             n<<=(a-b)*(t-b)+(j-t)*(h-1)+a-b;
             term(b,n);
           }
         }
         v.finish();V.emplace(id,move(v));
       }
       int sg=(y-h)%2?-1:1;
       if(m<0)sg=-sg;
       add(S,V.at(id),Z(abs(m)),sg);
       if(h<y){
         auto it=F.find({j,ty[c].marked?a:-1,c});
         if(it!=F.end())add(S,it->second,Z(abs(m)),-sg);
       }
     }
     Ball f(r+1,S.e);Z val=0;
     for(int i=0;i<=r/2;i++){
       val+=S.c[i];if(i)val-=S.c[r+1-i];
       f.c[i]=f.c[r-i]=val;
     }
     f.err=(r+1)*S.err;f.sym=true;f.finish();
     if((j==K || j==6 || j==96) && ((u==top && a>=0)||(u==del && a==-1))){
       cout<<dec<<j<<" "<<a<<" "<<hex<<f.e<<" "<<f.err+S.err;
       for(int i=1;i<=r;i++)cout<<" "<<f.c[i]-S.c[i];
       cout<<endl;
     }
     F.emplace(Key(j,a,u),move(f));
    }
   }
 }
}
'''

def certify(H,E):
    n=len(H)-1
    den=lcm(*(comb(n,i) for i in range(n+1)))
    A=[]; R=[]
    for i in range(n+1):
        m=den//comb(n,i)
        A.append(m*sum((-1)**j*H[j]*comb(n-j,i-j) for j in range(i+1)))
        R.append(m*E*sum(comb(n-j,i-j) for j in range(i+1)))
    out=Counter()
    def rec(A,R,depth):
        signs=[1 if a>e else -1 if a< -e else 0 for a,e in zip(A,R)]
        v=sum(i!=j for i,j in zip(signs,signs[1:]))
        if all(signs) and v<=1:
            out[v]+=1
            return
        if depth==24 or not signs[0] or not signs[-1]:
            out["unresolved"]+=1
            return
        LA=[];LR=[];RA=[];RR=[]
        for i in range(n,-1,-1):
            LA.append(A[0]<<i); LR.append(R[0]<<i)
            RA.append(A[-1]<<i); RR.append(R[-1]<<i)
            A=[a+b for a,b in zip(A,A[1:])]
            R=[a+b for a,b in zip(R,R[1:])]
        rec(LA,LR,depth+1)
        rec(RA[::-1],RR[::-1],depth+1)
    rec(A,R,0)
    return dict(out)

def run(P,K,B):
    start=time.monotonic()
    p=subprocess.Popen([str(w/"s"),str(K),str(B)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    p.stdin.write(table(P));p.stdin.close()
    for line in p.stdout:
        k,d,e,err,*z=line.split()
        k,d=int(k),int(d)
        e,E=int(e,16),int(err,16)
        H=[int(s,16) for s in z]
        if P==(6,6,1) and k==6:
            assert e==E==0
            assert H[0]=={-1:26570808905750473003915275,0:27513467495906417914788900,5:56750159519267742048420900,6:86959010964274275285540900}[d],(d,H[0])
        print(P,k,d,"degree",len(H)-1,"scale",e,"margin_bits",min(H).bit_length()-E.bit_length(),
              "Bernstein_leaves",certify(H,E),"elapsed",round(time.monotonic()-start,1),flush=True)
    assert p.wait()==0

import inspect
lib="\n".join(inspect.getsource(f) for f in (table,certify,run))+"\ncpp="+repr(cpp)
print("reuse",base64.b85encode(zlib.compress(lib.encode(),9)).decode(),flush=True)
with TemporaryDirectory(dir=".") as tmp:
    w=Path(tmp).resolve()
    (w/"s.cpp").write_text(cpp)
    p=subprocess.run(["g++","-O3","-std=c++17",str(w/"s.cpp"),"-lgmpxx","-lgmp","-o",str(w/"s")],capture_output=True,text=True)
    if p.returncode: raise RuntimeError(p.stderr[:3000])
    run((6,6,1),192,3000)
```
