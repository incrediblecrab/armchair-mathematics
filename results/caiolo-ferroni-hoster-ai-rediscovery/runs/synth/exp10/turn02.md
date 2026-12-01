```python
from pathlib import Path
import sys, subprocess, shutil
w=Path("f10-98mxfsd4")
sys.path.insert(0,str(w.resolve()))
from core import *
print("gmp", subprocess.run(["g++","-x","c++","-","-lgmpxx","-lgmp","-o",str(w/"probe")],input="#include <gmpxx.h>\nint main(){mpz_class x(3);return x==4;}",text=True,capture_output=True).stderr,flush=True)
setup=r'''
from core import *
from pathlib import Path
import subprocess
w=Path(__file__).resolve().parent
def table(paths,partial):
    T=Theta(paths,partial)
    def key(s,v):
        b=list(s)
        if partial and not v: b[-1]=0
        complete=sorted(p for p,c in zip(paths,b) if p==c)
        cir=() if len(complete)<2 else (sum(complete),) if len(complete)==2 else tuple(complete)
        return (sum(b)-max(0,len(complete)-1),int(v),cir,sum(b))
    rep={}
    for s in T.V[1:]:
        if not T.chord(s) or T.optional(s): rep[key(s,False)]=(s,False)
        if T.chord(s): rep[key(s,True)]=(s,True)
    keys=sorted(rep)
    top=keys.index(key(paths,partial))
    lines=[f"{len(keys)} {top}"]
    for k in keys:
        s,v=rep[k]
        edges=defaultdict(int)
        for u,n in T.sub[s]:
            opt=not T.chord(u) or T.optional(u)
            if opt:
                edges[0,keys.index(key(u,False))]+=n
            if T.chord(u) and v:
                edges[1,keys.index(key(u,True))]+=n
                if opt: edges[1,keys.index(key(u,False))]-=n
        ee=[(q,c,m) for (q,c),m in edges.items() if m]
        lines.append(f"{k[0]} {k[1]} {int(k[1] and k[-1]==1)} {len(ee)}")
        lines.extend(f"{q} {c} {m}" for q,c,m in ee)
    return "\n".join(lines)+"\n"
def run(paths,k,d,B=1400,limit=250):
    part=0<=d<k
    name="_".join(map(str,paths))+f"-{k}-{d}-{B}"
    dest=w/(name+".dat")
    if not dest.exists():
        p=subprocess.run([str(w/"solver"),str(k),str(max(0,d) if part else 0),str(B)],input=table(paths,part),capture_output=True,text=True,timeout=limit)
        if p.returncode: raise RuntimeError(p.stderr[:2000])
        dest.write_text(p.stdout)
    z=[int(s,16) for s in dest.read_text().split()]
    return z[0],z[1],z[2:]
'''
(w/"setup10.py").write_text(setup)
cpp=r'''
#include <gmpxx.h>
#include <vector>
#include <array>
#include <algorithm>
#include <iostream>
#include <map>
#include <tuple>
#include <cstdlib>
using namespace std;
using Z=mpz_class;
int B;
struct Ball{
 int e=0;
 vector<Z> c;
 Z err=0,mx=0;
 Ball(){}
 Ball(int n,int ex):e(ex),c(n){}
 void finish(){mx=0; for(auto &x:c)if(cmpabs(x,mx)>0)mx=abs(x);}
};
void add(Ball& A,const Ball& C,const Z& n,int sg){
 if(C.c.empty() || (C.mx==0 && C.err==0) || n==0)return;
 int drop=B?max(0,(int)mpz_sizeinbase(n.get_mpz_t(),2)-B):0;
 Z m=n>>drop;
 int sh=C.e-A.e+drop;
 Z t;
 for(size_t i=0;i<C.c.size();i++){
    if(sh==0){
      if(sg==1)mpz_addmul(A.c[i].get_mpz_t(),C.c[i].get_mpz_t(),m.get_mpz_t());
      else mpz_submul(A.c[i].get_mpz_t(),C.c[i].get_mpz_t(),m.get_mpz_t());
    }else{
      t=C.c[i]*m;
      if(sh<0)t>>=-sh;else t<<=sh;
      if(sg==1)A.c[i]+=t;else A.c[i]-=t;
    }
 }
 t=m*C.err;
 if(drop)t+=C.mx+C.err;
 if(sh>=0)t<<=sh;else {t>>=-sh;t+=2;}
 A.err+=t;
}
struct Type{int y,marked,only; vector<array<int,3>> edges;};
int main(int argc,char**argv){
 int K=atoi(argv[1]),D=atoi(argv[2]);B=atoi(argv[3]);
 int N,top;cin>>N>>top; vector<Type> ty(N); vector<array<bool,2>> use(N,{false,false});
 for(auto &u:ty){
   int l;cin>>u.y>>u.marked>>u.only>>l;
   while(l--){int q,c,m;cin>>q>>c>>m;u.edges.push_back({q,c,m});use[c][q]=true;}
 }
 vector<vector<Z>> g(K+1,vector<Z>(K+1));
 for(int i=0;i<=K;i++){g[i][0]=g[i][i]=1;for(int t=1;t<i;t++)g[i][t]=g[i-1][t-1]+(g[i-1][t]<<t);}
 using Key=tuple<int,int,int>;
 map<Key,Ball> F;
 auto ex=[&](int j,int y){return B?max(0,j*(j-1)/2+j*y-B):0;};
 for(int j=0;j<=K;j++){
   map<tuple<int,int,int>,Ball> V;
   for(int a=-1;a<=min(j,D);a++){
    if(a>=0 && a<max(0,j-K+D))continue;
    for(int u=0;u<N;u++){
     auto &U=ty[u];int y=U.y;
     if((a>=0)!=bool(U.marked) || (U.only && j!=a))continue;
     int r=j+y;
     Ball S(r+1,ex(j,y)); Ball one(1,0);one.c[0]=one.mx=1;
     add(S,one,Z(1),r%2?1:-1);
     for(auto [q,c,m]:U.edges){
       int bkey=q?a:-1;auto id=make_tuple(bkey,q,c);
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
       int sg=(r-j-h)%2?-1:1;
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
     f.err=(r+1)*S.err;f.finish();
     if(j==K && u==top && (U.marked?a==D:a==-1)){
       cout<<hex<<f.e<<" "<<f.err+S.err;
       for(int i=1;i<=r;i++)cout<<" "<<f.c[i]-S.c[i];
       cout<<"\n";
     }
     F.emplace(Key(j,a,u),move(f));
    }
   }
 }
}
'''
(w/"solver.cpp").write_text(cpp)
subprocess.run(["g++","-std=c++17","-O3",str(w/"solver.cpp"),"-lgmpxx","-lgmp","-o",str(w/"solver")],check=True)
from setup10 import run
from time import monotonic
for d in (-1,0,5,6):
    p=(6,6) if d==-1 else (6,6,1)
    e,err,H=run(p,6,d)
    assert e==err==0 and H==Theta(p,0<=d<6).dual(6,d if 0<=d<6 else 0)
    print("verified",p,d,flush=True)
for p,d in [((6,6),-1),((6,6,1),192),((6,6,1),0),((6,6,1),191)]:
    start=monotonic()
    e,err,H=run(p,192,d)
    print(p,d,"degree",len(H)-1,"scale",e,"accuracy bits",max(H).bit_length()-err.bit_length(),"secs",round(monotonic()-start,1),flush=True)
```
