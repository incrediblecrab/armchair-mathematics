```python
from itertools import product
from math import comb, prod
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time

def tables(graphs):
    reps, tops = {}, {}
    for P,mark in graphs:
        V=[s for s in product(*(range(p+1) for p in P)) if any(s) and not
           (any(i==p for i,p in zip(s,P)) and any(i==p-1 for i,p in zip(s,P)))]
        def key(s,v):
            b=s[:-1]+(0,) if mark and not v else s
            c=tuple(sorted(p for i,p in zip(b,P) if i==p))
            return sum(b)-max(0,len(c)-1),int(v),sum(b),(() if len(c)<2 else (sum(c),) if len(c)==2 else c)
        def opt(s):
            return not mark or not s[-1] or any(i==p for i,p in zip(s[:-1],P[:-1]))
        for s in V:
            for v in (False,True):
                if not (mark and s[-1] if v else opt(s)): continue
                k=key(s,v)
                if s==P: tops.setdefault(k,[]).append((P,v))
                if k in reps: continue
                E=Counter()
                for u in V:
                    if not all(i<=j for i,j in zip(u,s)): continue
                    n=prod(comb(j,i) for i,j in zip(u,s))
                    if opt(u): E[0,key(u,False)]+=n
                    if v and u[-1]:
                        E[1,key(u,True)]+=n
                        if opt(u): E[1,key(u,False)]-=n
                reps[k]=E
    keys=sorted(reps)
    lines=[str(len(keys))]
    for k in keys:
        es=[(q,keys.index(c),m) for (q,c),m in reps[k].items() if m]
        lines.append(f"{k[0]} {k[1]} {int(k[1] and k[2]==1)} {int(k in tops)} {len(es)}")
        lines.extend(f"{q} {c} {m}" for q,c,m in es)
    return "\n".join(lines)+"\n",{keys.index(k):v for k,v in tops.items()}

cpp=r'''
#include <gmpxx.h>
#include <vector>
#include <array>
#include <algorithm>
#include <iostream>
#include <map>
#include <tuple>
#include <set>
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
 if(!C.mag || n==0)return;
 int sh=C.e-A.e;
 if(sh+C.mag+bits(n)<=0){++A.err;return;}
 int l=mpz_scan1(n.get_mpz_t(),0), drop=max(l,B?bits(n)-B:0);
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
struct Type{int y,marked,only,top; vector<array<int,3>> edges;};
int main(int argc,char**argv){
 int K=atoi(argv[1]); B=atoi(argv[2]);
 int N;cin>>N;vector<Type> ty(N);
 for(auto &u:ty){
   int l;cin>>u.y>>u.marked>>u.only>>u.top>>l;
   while(l--){int q,c,m;cin>>q>>c>>m;u.edges.push_back({q,c,m});}
 }
 vector<vector<Z>> g(K+1,vector<Z>(K+1));
 for(int i=0;i<=K;i++){g[i][0]=g[i][i]=1;for(int t=1;t<i;t++)g[i][t]=g[i-1][t-1]+(g[i-1][t]<<t);}
 using Key=tuple<int,int,int>;
 map<Key,Ball> F;
 auto ex=[&](int j,int y){return B?max(0,j*(j-1)/2+j*y-B):0;};
 for(int j=0;j<=K;j++){
   map<Key,Ball> V;
   set<int> aval={-1};
   for(int arg=3;arg<argc;arg++){
     int d=atoi(argv[arg]);
     for(int a=max(0,j-K+d);a<=min(d,j);a++)aval.insert(a);
   }
   for(int a:aval)for(int u=0;u<N;u++){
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
     if((j==K || j==6) && U.top){
       cout<<dec<<u<<" "<<j<<" "<<a<<" "<<hex<<f.e<<" "<<f.err+S.err;
       for(int i=1;i<=r;i++)cout<<" "<<f.c[i]-S.c[i];
       cout<<endl;
     }
     F.emplace(Key(j,a,u),move(f));
   }
 }
}
'''
def grid(H,E):
    n=len(H)-1
    bound=(n+1)*(E+1)
    for k in (8,10,12):
        last=0; transitions=[]
        for i in range((1<<k)+1):
            v=H[-1]
            for c in H[-2::-1]:
                v=c-((v*(i*i))>>(2*k))
            s=1 if v>bound else -1 if v<-bound else 0
            if s:
                if last and s!=last: transitions.append(i)
                last=s
        if len(transitions)==n//2: break
    return len(transitions),k,(transitions[:2],transitions[-2:])
def run(graphs,K,B,dims):
    tab,labels=tables(graphs)
    print("types",tab.splitlines()[0],flush=True)
    t=time.monotonic()
    p=subprocess.Popen([str(w/"s"),str(K),str(B),*map(str,dims)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    p.stdin.write(tab);p.stdin.close()
    small=0
    for line in p.stdout:
        u,k,a,e,E,*z=line.split()
        u,k,a=map(int,(u,k,a));e,E=int(e,16),int(E,16)
        H=[int(s,16) for s in z]
        if k==6:
            assert e==E==0 and H==H[::-1] and min(H)>0
            if ((6,6,1),bool(a>=0)) in labels[u]:
                assert H[0]=={-1:26570808905750473003915275,0:27513467495906417914788900,5:56750159519267742048420900,6:86959010964274275285540900}[a]
            small+=1
        else:
            print("labels",labels[u],"d",a,"count/k/grid indices",grid(H,E),"secs",round(time.monotonic()-t,1),flush=True)
    assert p.wait()==0
    print("small polynomials",small,flush=True)
with TemporaryDirectory(dir=".") as tmp:
    w=Path(tmp).resolve()
    (w/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(w/"s.cpp"),"-lgmpxx","-lgmp","-o",str(w/"s")],check=True)
    G=[((i,12-i,1),True) for i in range(2,7)]
    G += [((i,j,13-i-j),False) for i in range(2,5) for j in range(i,(13-i)//2+1)]
    run(G,192,1850,[0,191,192])
```
