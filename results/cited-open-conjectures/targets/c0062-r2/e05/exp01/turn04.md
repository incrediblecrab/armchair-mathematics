```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import cache
from itertools import accumulate
from collections import Counter
from math import comb, factorial, prod
import numpy as np
import subprocess, hashlib, time

@cache
def parts(n,w):
    if not n: return ((),)
    return tuple((j,)+s for j in range(min(n,w),0,-1) for s in parts(n-j,j))
P=parts(13,13)
def dom(a,b):
    return all(x>=y for x,y in zip(accumulate(a+(0,)*len(b)),accumulate(b)))
def comp(a,w,N):
    return tuple(x for x in (w-j for j in reversed(a+(0,)*(N-len(a)))) if x)
old=set()
for n in range(1,13):
    for a in parts(n,n):
        for b in parts(n,n):
            if a[0]*len(b)==13+n and dom(a,b):
                old.add((comp(a,a[0],len(b)),comp(b,a[0],len(b))))
pref=sorted({a[:j] for a in P for j in range(len(a)+1)},key=lambda a:(sum(a),a))
ix={a:i for i,a in enumerate(pref)}
m=len(P)
def arm(a): return sum(comb(j,2) for j in a)
def stat(a): return sum(i*j for i,j in enumerate(a))

cpp=r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
struct Poly{int lo=0;vector<uint64_t> v;};
struct Edge{int to,shift;};
void hhl(int argc,char**argv){
 constexpr int n=13,U=1<<n;
 int row[n]={},col[n]={},attack[n]={},below[n]={},arm[n]={},leg[n]={};
 int z=0,R=argc-2,B=0,A=0;
 for(int i=0;i<R;i++){
   int w=stoi(argv[i+2]);B+=i*w;A+=w*(w-1)/2;
   for(int j=0;j<w;j++){row[z]=i;col[z++]=j;}
 }
 assert(z==n);
 for(int x=0;x<n;x++)for(int y=0;y<n;y++){
   int h=row[x]-row[y],d=col[y]-col[x];
   if((h==0&&d>0)||(h==1&&d<0))attack[x]|=1<<y;
   if(h==1&&d==0)below[x]=1<<y;
   arm[x]+=(h==0&&d>0);leg[x]+=(h<0&&d==0);
 }
 int stride=B+1;
 vector<vector<int>> masks(n+1);vector<int> rank(U);
 for(int s=0;s<U;s++){auto &v=masks[__builtin_popcount(s)];rank[s]=v.size();v.push_back(s);}
 int M;ifstream in("states");in>>M;assert(in);
 vector<int> par(M),num(M),sz(M),uses(M);
 for(int i=1;i<M;i++){in>>par[i]>>num[i];sz[i]=sz[par[i]]+num[i];uses[par[i]]++;}
 vector<vector<vector<Edge>>> edges(U,vector<vector<Edge>>(n+1));
 vector<vector<int>> delta(n,vector<int>(U));
 for(int x=0;x<n;x++)for(int t=0;t<U;t++)
  delta[x][t]=stride*__builtin_popcount(attack[x]&t)+((below[x]&t)?leg[x]+1-stride*arm[x]:0);
 for(int s=1;s<U;s++)for(int d=s;d;d=(d-1)&s){
   int t=s^d,shift=0;
   for(int v=d;v;v&=v-1)shift+=delta[__builtin_ctz(v)][t];
   edges[s][__builtin_popcount(d)].push_back({rank[t],shift});
 }
 vector<vector<Poly>> F(M);F[0].resize(1);F[0][0].v={1};
 for(int i=1;i<M;i++){
   auto &prev=F[par[i]],&dest=F[i];dest.resize(masks[sz[i]].size());
   for(int s:masks[sz[i]]){
     auto &out=dest[rank[s]];auto &ed=edges[s][num[i]];int lo=1<<29,hi=-(1<<29);
     for(auto e:ed){auto &p=prev[e.to];int b=p.lo+e.shift;lo=min(lo,b);hi=max(hi,b+(int)p.v.size());}
     out.lo=lo;out.v.assign(hi-lo,0);
     for(auto e:ed){auto &p=prev[e.to];auto *a=out.v.data()+(p.lo+e.shift-lo);
       for(size_t j=0;j<p.v.size();j++)a[j]+=p.v[j];}
   }
   if(--uses[par[i]]==0)vector<Poly>().swap(prev);
 }
 int i;
 while(in>>i){
   const auto &p=F[i][0];vector<uint64_t> v((A+1)*stride);
   for(int j=0;j<(int)p.v.size();j++)if(p.v[j]){
     int e=j+p.lo;assert(e>=0&&e<(int)v.size());v[(e/stride)*stride+B-e%stride]=p.v[j];
   }
   assert(fwrite(v.data(),8,v.size(),stdout)==v.size());
 }
}
using I=__int128;
inline I add(I a,I b){I v;if(__builtin_add_overflow(a,b,&v))abort();return v;}
inline I sub(I a,I b){I v;if(__builtin_sub_overflow(a,b,&v))abort();return v;}
string dec(I x){if(x<0)return "-"+dec(-x);if(x<10)return string(1,'0'+(int)x);return dec(x/10)+char('0'+(int)(x%10));}
struct Term{int64_t a,b,c;};
void cert(){
 ifstream f("nums",ios::binary);ofstream d2("d2"),d3("d3");
 long long finite=0,pairs=0,bands=0,gaps=0,negband=0,neggap=0,failed=0,negcoef=0;
 for(int i=0;i<101;i++)for(int j=0;j<101;j++){
   int64_t head[2];f.read((char*)head,sizeof head);assert(f&&head[0]>=0);
   vector<Term> terms(head[0]);f.read((char*)terms.data(),terms.size()*sizeof(Term));assert(f);
   if(terms.empty()){d2<<"\n";d3<<"\n";continue;}
   int A=0,B=0;for(auto e:terms){A=max(A,(int)e.a);B=max(B,(int)e.b);}
   bool test=head[1];pairs+=test;
   vector<vector<I>> samples(15);
   for(int k=test?1:2;k<=(test?B+15:3);k++){
     int D=k*A+B;
     vector<I> v(D+1);
     for(auto e:terms){int h=k*e.a+e.b;v[h]=add(v[h],e.c);}
     for(int l=0;l<13;l++)for(int h=1;h<=D;h++)v[h]=add(v[h],v[h-1]);
     for(int h=max(0,D-12);h<=D;h++)assert(v[h]==0);
     if(test&&k<=B+2)finite++;
     for(int h=0;h<=D;h++)if(v[h]<0){
       if(negcoef++<5)cout<<"ACTUAL NEGATIVE i,j,k,d,c "<<i<<" "<<j<<" "<<k<<" "<<h<<" "<<dec(v[h])<<endl;
     }
     if(k==2||k==3){
       auto &out=k==2?d2:d3;int h=D;while(h>=0&&!v[h])--h;
       for(int a=0;a<=h;a++){if(a)out<<',';out<<dec(v[a]);}out<<'\n';
     }
     if(test&&k>=B+1)samples[k-B-1].swap(v);
   }
   if(!test)continue;
   auto coeff=[&](int k,int d)->I{auto &v=samples[k-B-1];return d<(int)v.size()?v[d]:0;};
   bool bad=false;
   for(int a=0;a<=A;a++)for(int s=0;s<=B;s++){
     bands++;I x[13];for(int l=0;l<=12;l++){int k=B+3+l;x[l]=coeff(k,k*a+s);}
     for(int p=0;p<=12;p++){
       if(x[0]<0){if(negband++<5)cout<<"negative band difference i,j,a,s,p "<<i<<" "<<j<<" "<<a<<" "<<s<<" "<<p<<" "<<dec(x[0])<<endl;bad=true;}
       for(int l=0;l<12-p;l++)x[l]=sub(x[l+1],x[l]);
     }
   }
   for(int a=0;a<A;a++){
     gaps++;I x[13][13]={};
     for(int u=0;u<=12;u++)for(int v=0;u+v<=12;v++){
       int k=B+1+u+v;x[u][v]=coeff(k,k*a+B+u);
     }
     for(int p=0;p<=12;p++){
       I y[13];for(int h=0;h<=12-p;h++)y[h]=x[0][h];
       for(int h=0;h<=12-p;h++){
         if(y[0]<0){if(neggap++<5)cout<<"negative gap difference i,j,a,p,h "<<i<<" "<<j<<" "<<a<<" "<<p<<" "<<h<<" "<<dec(y[0])<<endl;bad=true;}
         for(int l=0;l<12-p-h;l++)y[l]=sub(y[l+1],y[l]);
       }
       for(int u=0;u<12-p;u++)for(int v=0;u+v<12-p;v++)x[u][v]=sub(x[u+1][v],x[u][v]);
     }
   }
   failed+=bad;
 }
 cout<<"uncovered, finite divisions k<=B+2, bands, gaps, negative differences (bands,gaps), inconclusive pairs, actual negatives "<<pairs<<" "<<finite<<" "<<bands<<" "<<gaps<<" "<<negband<<" "<<neggap<<" "<<failed<<" "<<negcoef<<endl;
}
int main(int argc,char**argv){if(argc>1)hhl(argc,argv);else cert();}
'''
start=time.monotonic()
def elapsed():return round(time.monotonic()-start,1)
with TemporaryDirectory(prefix="size13-",dir=".") as name:
    r=Path(name).resolve()
    (r/"s.cpp").write_text(cpp)
    (r/"states").write_text(str(len(pref))+"\n"+"\n".join(f"{ix[a[:-1]]} {a[-1]}" for a in pref[1:])+"\n"+" ".join(str(ix[a]) for a in P))
    subprocess.run(["c++","-std=c++17","-O3","s.cpp","-o","s"],cwd=r,check=True)
    counts=np.array([factorial(13)//prod(factorial(s) for s in a) for a in P],dtype=np.uint64)
    def read(i):
        a=P[i]
        return np.fromfile(r/f"h{i}",dtype="<u8").reshape(m,arm(a)+1,stat(a)+1)
    for i,a in enumerate(P):
        with (r/f"h{i}").open("wb") as out:
            subprocess.run([str(r/"s"),"h",*map(str,a)],cwd=r,stdout=out,check=True)
        assert np.array_equal(read(i).sum(axis=(1,2)),counts)
        if i%25==0:print("HHL columns",i+1,"seconds",elapsed(),flush=True)
    T=1<<128
    def packed(v):
        arr=np.zeros((len(v),2),dtype="<u8");arr[:,0]=v
        return int.from_bytes(arr.tobytes(),"little")
    O=[[0]*m for j in P];K=[[0]*m for j in P]
    for j in range(m):
        v=read(j)[:,0,:]
        for i in range(m):
            O[i][j]=int(v[i,0]);K[i][j]=packed(v[i])
    assert all(O[i][i]==1 and not any(O[i][i+1:]) for i in range(m))
    L=[[(j,x) for j,x in enumerate(row[:i]) if x] for i,row in enumerate(O)]
    for i in range(m):
        for j,c in L[i]:
            K[i]=[x-c*y for x,y in zip(K[i],K[j])]
    assert all(K[i][i]==1 and not any(K[i][:i]) for i in range(m))
    U=[[(j,row[j]) for j in range(i+1,m) if row[j]] for i,row in enumerate(K)]
    print("q=0 Schur triangularity verified; seconds",elapsed(),flush=True)
    mask=T-1
    maxV=terms=nonempty=0;digest=hashlib.sha256()
    def unpack(x):
        out=[]
        while x:
            c=x&mask
            if c>=T//2:c-=T
            out.append(c);x=(x-c)>>128
        return out
    with (r/"nums").open("wb") as out:
        for i,a in enumerate(P):
            g=read(i);nq=g.shape[1];nt=stat(a)+78+92
            V=np.zeros((m,nq,nt),dtype="<i8")
            buf=np.zeros(g.shape+(2,),dtype="<u8");buf[:,:,:,0]=g
            for q in range(nq):
                v=[int.from_bytes(w.tobytes(),"little") for w in buf[:,q]]
                for j in range(m):v[j]-=sum(c*v[h] for h,c in L[j] if v[h])
                for j in reversed(range(m)):v[j]-=sum(c*v[h] for h,c in U[j] if v[h])
                for j,x in enumerate(v):
                    if x:
                        w=unpack(x);assert len(w)<=nt-91
                        V[j,q,:len(w)]=w
            h=int(np.max(np.abs(V)));maxV=max(maxV,h)
            # Kmon(0,t)*V=Hmon(q,t) at T by both triangular solves.
            # The coefficient bound also certifies that identity as polynomials.
            assert (1+m*h)*factorial(13)<T//2 and (h<<13)<2**62
            for j,b in enumerate(P):
                mat=V[j]
                for mult in Counter(b).values():
                    for l in range(1,mult+1):
                        mat[:,l:]-=mat[:,:-l].copy()
                aa,bb=np.nonzero(mat);cnt=len(aa)
                assert bool(cnt)==dom(a,b)
                head=np.array([cnt,len(a)<len(b) and (a,b) not in old],dtype="<i8").tobytes()
                data=np.column_stack((aa,bb,mat[aa,bb])).astype("<i8").tobytes()
                out.write(head);out.write(data);digest.update(head);digest.update(data)
                terms+=cnt;nonempty+=bool(cnt)
            if i%25==0:print("numerator columns",i+1,"seconds",elapsed(),flush=True)
    print("nonzero entries, numerator monomials, largest abs V coefficient, SHA256:",nonempty,terms,maxV,digest.hexdigest(),flush=True)
    subprocess.run([str(r/"s")],cwd=r,check=True)
    expected=["37fb36a7d653df33b647def4f6cf67f70fb1609b879dd84660af097be6e035db","02e97e04b500e788dbf6328a5f3da55a792a1e57ece466edbdf316f637ad6ac4"]
    for k,e in zip((2,3),expected):
        h=hashlib.sha256((r/f"d{k}").read_bytes()).hexdigest()
        print("Gram digest cross-check k=",k,h,h==e,flush=True)
        assert h==e
    print("total seconds",elapsed())
```
