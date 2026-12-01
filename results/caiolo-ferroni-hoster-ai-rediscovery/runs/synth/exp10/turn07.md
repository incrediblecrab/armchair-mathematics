```python
from math import comb, prod
from collections import Counter
from itertools import product
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time

splits=[(i,12-i) for i in range(2,7)]
def table():
    def opts(i): return [(u,comb(i,u)) for u in (0,*range(2,i+1))]
    def sub(s):
        for t in product(*(opts(i) for i in s)):
            yield tuple(sorted(u for u,m in t if u)),prod(m for u,m in t)
    def rk(s): return sum(i-1 for i in s)
    V=sorted({u for P in [*splits,(12,)] for u,m in sub(P)},key=lambda s:(rk(s),s))
    out=[f"{len(V)} {len(splits)}"]
    for s in V:
        E=Counter()
        for u,m in sub(s): E[V.index(u)]+=m
        out.append(f"{rk(s)} {len(E)}")
        out.extend(f"{u} {m}" for u,m in E.items())
    E=[(V.index((i,) if i else ()),comb(12,i)) for i in (0,*range(2,12))]
    out.append(str(len(E)));out.extend(f"{u} {m}" for u,m in E)
    for p,q in splits:
        E=[(V.index(tuple(sorted((p-i,q-h)))),i+h,comb(p,i)*comb(q,h))
           for i in range(p-1) for h in range(q-1) if i+h]
        out.append(f"{V.index((p,q))} {len(E)}")
        out.extend(f"{u} {m} {z}" for u,m,z in E)
    return "\n".join(out)+"\n"

@cache
def G(n,k):
    if k==0 or k==n: return 1
    return G(n-1,k-1)+(G(n-1,k)<<k)

@cache
def independent(p,q,K):
    P=(p,q,1)
    def rank(s): return sum(s)-max(0,sum(i==n for i,n in zip(s,P))-1)
    V=[s for s in product(*(range(n+1) for n in P)) if any(s) and not
       (any(i==n for i,n in zip(s,P)) and any(i==n-1 for i,n in zip(s,P)))]
    sub={s:[(u,prod(comb(i,b) for i,b in zip(s,u))) for u in V if all(b<=i for i,b in zip(s,u))] for s in V}
    @cache
    def solve(s,j,a,vis):
        r=rank(s)+j
        def terms():
            yield [1],1
            for u,n in sub[s]:
                y=rank(u)
                for t in range(j+1):
                    for b in range(max(0,t-j+a),min(a,t)+1):
                        if t+y==r: continue
                        k=n*G(a,b)*G(j-a,t-b)<<((a-b)*(t-b))
                        T=1<<((j-t)*y)
                        v=(1<<((j-t)*(y-1)+a-b)) if vis and u[-1] else 0
                        if v and (sum(u)>1 or t==b):
                            yield solve(u,t,b,True)[0],k*v
                        if T>v and (not u[-1] or u[0]==p or u[1]==q):
                            yield solve(u,t,b,False)[0],k*(T-v)
        F=[0]*(r+1);tail=[0]*(r+1)
        for f,n in terms():
            gap=r+1-len(f)
            m=n if gap%2 else -n
            for i,c in enumerate(f):
                v=m*c
                for h in range(gap+1): F[i+h]+=v
                tail[i+gap]-=v
        H=[u+v for u,v in zip(F,tail)]
        assert F==F[::-1] and H[-1]==0
        return F,H[:-1]
    return {d:solve(P,K,max(d,0),d>=0)[1] for d in range(-1,K+1)}

cpp=r'''
#include <gmpxx.h>
#include <vector>
#include <map>
#include <set>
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
 vector<Z> c; Z err=0,mx=0; int e=0,mag=0;bool pal=false;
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
 int L=C.c.size();
 for(int i=0;i<(C.pal?(L+1)/2:L);i++){
   if(m==1)t=C.c[i];else t=C.c[i]*m;
   if(sh<0)t>>=-sh;else if(sh)t<<=sh;
   if(sg==1){A.c[i+off]+=t;if(C.pal && 2*i+1!=L)A.c[L-1-i+off]+=t;}
   else{A.c[i+off]-=t;if(C.pal && 2*i+1!=L)A.c[L-1-i+off]-=t;}
 }
 t=m*C.err;if(drop>l)t+=C.mx+C.err;
 if(sh>=0)t<<=sh;else {t>>=-sh;t+=2;} A.err+=t;
}
P mult(const P&A,const P&C){
 P h(A.c.size()+C.c.size()-1,A.e+C.e);
 h.pal=A.pal && C.pal;
 int L=h.pal?(h.c.size()+1)/2:h.c.size();
 for(int i=0;i<min(L,(int)A.c.size());i++)for(int j=0;j<min((int)C.c.size(),L-i);j++)
   mpz_addmul(h.c[i+j].get_mpz_t(),A.c[i].get_mpz_t(),C.c[j].get_mpz_t());
 if(h.pal)for(int i=0;i<L;i++)h.c[h.c.size()-1-i]=h.c[i];
 h.err=(A.mx*C.err+C.mx*A.err+A.err*C.err)*min(A.c.size(),C.c.size());
 h.end();return h;
}
P sym(const P&S,int n){
 P f(n+1,S.e);Z v=0;
 for(int i=0;i<=n/2;i++){
   v+=S.c[i];if(i)v-=S.c[n+1-i];
   f.c[i]=f.c[n-i]=v;
 }
 f.err=(n+2)*S.err;f.pal=true;f.end();return f;
}
int sgn(int g){return g%2?1:-1;}
using Pair=pair<int,int>;
int main(int argc,char**argv){
 int K=atoi(argv[1]);B=atoi(argv[2]);
 int N,Q;cin>>N>>Q;int R=K+11,M=8;
 vector<int> rk(N);vector<vector<Pair>> ed(N);
 for(int u=0;u<N;u++){int n;cin>>rk[u]>>n;while(n--){int v,b;cin>>v>>b;ed[u].push_back({v,b});}}
 vector<Pair> del;int n;cin>>n;while(n--){int v,b;cin>>v>>b;del.push_back({v,b});}
 vector<vector<array<int,3>>> mix(Q);vector<int> ch(Q);set<int> special;
 for(int i=0;i<Q;i++){cin>>ch[i]>>n;special.insert(ch[i]);while(n--){int v,b,z;cin>>v>>b>>z;mix[i].push_back({v,b,z});}}
 vector<vector<Z>> g(K+1,vector<Z>(K+1));
 for(int i=0;i<=K;i++){g[i][0]=g[i][i]=1;for(int a=1;a<i;a++)g[i][a]=g[i-1][a-1]+(g[i-1][a]<<a);}
 P one(1,0);one.c[0]=1;one.pal=true;one.end();
 vector<vector<P>> H(K+1,vector<P>(N)),F(K+1,vector<P>(M+1)),skip(K+1,vector<P>(Q));
 vector<vector<P>> C(Q,vector<P>(K+1)),A=C;
 for(int l=0;l<=K;l++){
   map<Pair,P> vert;
   for(int u=0;u<N;u++){
     int y=rk[u],r=y+l;
     if(!r){H[l][u]=one;continue;}
     P S(r,ex(tri(l)+l*y));
     for(auto [v,b]:ed[u]){
       int h=rk[v],delta=y-h;auto id=Pair(v,delta);
       if(!vert.count(id)){
         P T(r,S.e);
         for(int t=0;t<l;t++)add(T,H[t][v],g[l][t],t*delta,sgn(l-t+delta));
         T.end();vert.emplace(id,move(T));
       }
       add(S,vert.at(id),Z(b),0,1);
       if(v!=u)add(S,H[l][v],Z(b),l*delta,sgn(delta));
     }
     H[l][u]=sym(S,r-1);
     if(special.count(u)){
       add(S,vert.at({u,0}),Z(1),0,-1);
       skip[l][find(ch.begin(),ch.end(),u)-ch.begin()]=sym(S,r-1);
     }
   }
 }
 P DS(R,ex(tri(K)+K*11));
 for(auto [v,b]:del){
   int y=11-rk[v];
   for(int l=0;l<=K;l++)add(DS,H[l][v],b*g[K][l],l*y,sgn(K-l+y));
 }
 P base=sym(DS,R-1);
 int bi[9][9]={};
 for(int i=0;i<=M;i++){bi[i][0]=bi[i][i]=1;for(int h=1;h<i;h++)bi[i][h]=bi[i-1][h]+bi[i-1][h-1];}
 for(int j=0;j<=K;j++){
   vector<P> V(M+1),L(M+1);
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
     for(int i=0;i<(r+1)/2;i++)h.c[r-1-i]=h.c[i]=F[j][m].c[i+1]-S.c[i+1];
     h.pal=true;h.err=F[j][m].err+S.err;h.end();L[m]=move(h);
   }
   int l=K-j;map<Pair,P> cache;
   for(int i=0;i<Q;i++){
     C[i][j]=mult(F[j][1],skip[l][i]);
     A[i][j]=P(R,ex(tri(j)+tri(l)+j*M+l*10));
     for(auto [v,m,z]:mix[i]){
       Pair key(v,m);
       if(!cache.count(key))cache.emplace(key,mult(L[m],H[l][v]));
       add(A[i][j],cache.at(key),Z(z),l*m,1,1);
     }
     A[i][j].pal=true;A[i][j].end();
   }
 }
 for(int d=-1;d<=K;d++){
   vector<P> h(Q,base);
   if(d>=0)for(int j=0;j<=K;j++){
     Z m=0;
     for(int a=max(0,j-K+d);a<=min(d,j);a++){
       Z z=g[d][a]*g[K-d][j-a];m+=z<<((d-a)*(j-a+1));
     }
     for(int i=0;i<Q;i++){
       add(h[i],A[i][j],m,0,1);
       if(j<=d)add(h[i],C[i][j],g[d][j],d-j,1);
     }
   }
   for(int i=0;i<Q;i++){
     cout<<dec<<i<<" "<<d<<" "<<hex<<h[i].e<<" "<<h[i].err;
     for(int j=0;j<(R+1)/2;j++)cout<<" "<<h[i].c[j];
     cout<<endl;
   }
 }
}
'''

def run(w,K,B):
    proc=subprocess.Popen([str(w/"s"),str(K),str(B)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    proc.stdin.write(table());proc.stdin.close()
    samples={};counts=Counter()
    for ln in proc.stdout:
        idx,d,e,err,*h=ln.split()
        P=splits[int(idx)];d=int(d);e=int(e,16);err=int(err,16)
        lo=[int(z,16) for z in h];n=K+10
        H=lo+lo[:(n+1)//2][::-1]
        assert len(H)==n+1
        if not B: assert e==err==0 and H==independent(*P,K)[d],(P,d,H[:3])
        # Drop only low bits, rounding the error bound outwards.
        sh=max(0,min(H).bit_length()-590)
        if sh:
            H=[c>>sh for c in H];err=(err>>sh)+2
        HR=H[-2::-1];bound=(n+1)*(err+1)
        def sign(i,power=22):
            v=H[-1];ii=i*i
            for z in HR: v=z-((v*ii)>>power)
            return 1 if v>bound else -1 if v< -bound else 0
        if P not in samples or any(sign(i)!=(-1)**h for h,i in enumerate(samples[P])):
            last=0;bands=[]
            for i in range(2049):
                s=sign(i)
                if not s: continue
                if s!=last: bands.append([i,i]);last=s
                else: bands[-1][1]=i
            samples[P]=[(i+j)//2 for i,j in bands]
            assert len(samples[P])==1+n//2,(P,d,len(samples[P]))
            assert all(sign(i)==(-1)**h for h,i in enumerate(samples[P]))
        counts[P]+=1
        if K==192 and d in (-1,0,96,191,192) and P==(6,6):
            a,b=(i<<9 for i in samples[P][:2])
            while b-a>1:
                m=(a+b)//2;s=sign(m,40)
                if s==1: a=m
                elif s==-1: b=m
                else: break
            print("balanced nearest-zero |x| bracket numerators squared / 2^40",d,a,b,flush=True)
        if P==(6,6) and d in (-1,K//2,K):
            print("progress",K,d,"seconds",round(time.monotonic()-start,1),flush=True)
    assert proc.wait()==0 and all(counts[P]==K+2 for P in splits)
    print("verified",dict(counts),"distinct negative roots per polynomial",n,flush=True)

start=time.monotonic()
with TemporaryDirectory(dir=".") as tmp:
    w=Path(tmp).resolve()
    (w/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3",str(w/"s.cpp"),"-lgmpxx","-lgmp","-o",str(w/"s")],check=True)
    run(w,4,0)
    run(w,192,1850)
```
