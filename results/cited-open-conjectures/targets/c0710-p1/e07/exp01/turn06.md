```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd,isqrt
from fractions import Fraction as F
import os, tempfile, subprocess, shutil

def norm(J):
    t=min(J); d=gcd(*(i-t for i in J))
    return tuple(sorted((i-t)//d for i in J))
def rev(I): return tuple(I[-1]-i for i in I[::-1])
def canon(J):
    I=norm(J)
    return min(I,rev(I))
@lru_cache(None)
def sf(v):
    for k in range(2,isqrt(abs(v))+1):
        while v%(k*k)==0:v//=k*k
    return v
def biq(I):
    for T in combinations(I,3):
        A,B=({sf((x-a)*(x-b)) for a,b in combinations(T,2)} for x in set(I)-set(T))
        if 1 in A or 1 in B or A&B:return False
    return True
seeds=[(0,1,2,6,10),(0,3,5,6,10),(0,2,4,5,11),(0,2,5,7,11),(0,1,5,8,11),(0,1,6,8,11),
       (0,1,2,7,12,15),(0,1,6,8,11,19,23),(0,1,3,11,17,22,23,30),
       (0,2,4,13,14,19,30,33,41),(0,2,7,14,17,24,37,40,43,48)]
named={canon(J) for S in seeds for J in combinations(S,5)}
P={canon((0,)+s) for s in combinations(range(1,19),4)}
B={I for I in P if biq(I)}
allowed=B|(named&P)

src=r'''
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <numeric>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <chrono>
using U=uint64_t;
struct Sieve{int p;U bits[65][65];};
static Sieve sieve[13];
const int mods[]={64,9,5,7,11,13,17,19,23,29,31,37,41};
int mod(int64_t x,int p){int r=x%p;return r<0?r+p:r;}
bool point(int a,int b,int M,int N){
  int A=a*a,B=b*b,ab=a*b;
  std::vector<int> ds;
  for(int d=1;d<=ab;d++)if(ab%d==0){
    bool ok=true;for(int p=2;p*p<=d;p++)if(d%(p*p)==0){ok=false;break;}
    if(ok){ds.push_back(d);ds.push_back(-d);}
  }
  for(int d:ds){
    int c=ab*ab/d;bool local=true;
    for(int i=0;i<13;i++){
      auto &s=sieve[i];int p=s.p=mods[i];bool qr[65]={},any=false;
      for(int u=0;u<p;u++)qr[u*u%p]=true;
      for(int n=0;n<p;n++){
        bool ok[65];U w=0;
        for(int m=0;m<p;m++){
          int64_t v=(int64_t)d*m*m*m*m+(int64_t)(A+B)*m*m*n*n+(int64_t)c*n*n*n*n;
          ok[m]=std::gcd(std::gcd(m,n),p)==1 && qr[mod(v,p)];
          any|=ok[m];
        }
        for(int j=63;j>=0;j--)w=(w<<1)|ok[j%p];
        for(int j=0;j<p;j++){
          s.bits[n][j]=w;w=(w>>1)|(U(ok[(j+64)%p])<<63);
        }
      }
      if(!any){local=false;break;}
    }
    if(!local)continue;
    for(int n=1;n<=N;n++){
      const U* rows[13];int r[13]={};
      for(int i=0;i<13;i++)rows[i]=sieve[i].bits[n%mods[i]];
      int64_t nn=(int64_t)n*n;
      for(int lo=0;lo<=M;lo+=64){
        U w=~U(0);
        for(int i=0;i<13;i++){
          w&=rows[i][r[i]];
          r[i]+=64%mods[i];if(r[i]>=mods[i])r[i]-=mods[i];
        }
        while(w){
          int m=lo+__builtin_ctzll(w);w&=w-1;
          if(m==0 || m>M || std::gcd(m,n)!=1)continue;
          int64_t mm=(int64_t)m*m,xx=d*mm;
          if(xx==-A*nn||xx==-B*nn||std::abs(xx)==ab*nn)continue;
          __int128 v=(__int128)d*mm*mm+(__int128)(A+B)*mm*nn+(__int128)c*nn*nn;
          if(v<=0)continue;
          int64_t z=(int64_t)sqrtl((long double)v);
          while((__int128)z*z>v)--z;
          while((__int128)(z+1)*(z+1)<=v)++z;
          if((__int128)z*z!=v)continue;
          // The only primitive pair with possible extra 8-torsion below 57
          // is (9,16); let Python check any point on that curve.
          printf("%d %d %d %d %d %lld\n",a,b,d,m,n,(long long)z);return true;
        }
      }
    }
  }
  return false;
}
int main(){
 int a,b,M,N;
 while(scanf("%d%d%d%d",&a,&b,&M,&N)==4)point(a,b,M,N);
}
'''
dfs=r'''
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <chrono>
using U=uint64_t;
const int B=1<<19,F=B-1;
U E3[31000],soft[31000],E4[400000],win[256],full=(1ULL<<57)-1;
int C[58][5],pos[57],ord[57],sel[13],mx[256],ni,budget,lim,quota;
unsigned char bad[B],cap[B];
bool strong,stop;long long nodes,found;
std::chrono::steady_clock::time_point start;
int pc(U x){return __builtin_popcountll(x);}
int bound(U v){return cap[v&F]+cap[(v>>19)&F]+cap[(v>>38)&F];}
void dfs(int k,U S,U V,U warn,int left){
 ++nodes;
 if((nodes&131071)==0 && std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>lim){stop=true;return;}
 if(k==13){
   if(strong)for(int j=0;j<ni;j++)if(pc(S&win[j])>mx[j])return;
   printf("M %llu\n",(unsigned long long)S);
   if(++found==quota)stop=true;
   return;
 }
 if(!left)V&=~warn;
 while(V){
   if(pc(V)<13-k || bound(V)<13-k || bound(V|S)<13)return;
   if(strong){
     U all=S|V;
     for(int t=0;t<=6;t++)if(pc(all&(full^(((1ULL<<51)-1)<<t)))<3)return;
   }
   int p=__builtin_ctzll(V),r=63-__builtin_clzll(V);
   if(pos[r]<pos[p])p=r;
   int n=pos[p];U bit=1ULL<<p;V^=bit;U no=0,Y=warn;
   for(int j=1;j<k;j++){
     int v=sel[j];int t=C[v][2]+C[n][3];
     for(int i=0;i<j;i++){int g=sel[i]+t;no|=E3[g];Y|=soft[g];}
     int u=C[v][3]+C[n][4];
     for(int h=1;h<j;h++){
       int f=C[sel[h]][2]+u;
       for(int i=0;i<h;i++)no|=E4[sel[i]+f];
     }
   }
   sel[k]=n;dfs(k+1,S|bit,V&~no,Y,left-!!(warn&bit));if(stop)return;
 }
}
int main(int argc,char**argv){
 strong=atoi(argv[1]);budget=atoi(argv[2]);lim=atoi(argv[3]);quota=atoi(argv[4]);
 C[0][0]=1;
 for(int i=1;i<=57;i++){C[i][0]=1;for(int j=1;j<=4;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];}
 for(int n=0;n<57;n++){int p=(n%2)?56-n/2:n/2;pos[p]=n;ord[n]=p;}
 int typ,J[5];
 while(scanf("%d",&typ)==1){
   int m=typ==6?4:typ;for(int i=0;i<m;i++)if(scanf("%d",J+i)!=1)return 2;
   for(int d=1;d*J[m-1]<=56;d++)for(int t=0;t+d*J[m-1]<=56;t++){
     int v[5];U w=0;
     for(int i=0;i<m;i++){int p=t+d*J[i];v[i]=pos[p];w|=1ULL<<p;}
     if(w<B && typ!=6)bad[w]=1;
     std::sort(v,v+m);
     int z=0;for(int i=0;i<m-1;i++)z+=C[v[i]][i+1];
     (typ==6?soft:typ==4?E3:E4)[z]|=1ULL<<ord[v[m-1]];
   }
 }
 for(int b=1;b<B;b*=2)for(int z=0;z<B;z+=2*b)for(int i=0;i<b;i++)bad[z+b+i]|=bad[z+i];
 for(int z=1;z<B;z++)if(!bad[z])cap[z]=pc(z);else for(int v=z;v;v&=v-1)cap[z]=std::max(cap[z],cap[z^(v&-v)]);
 const int L[]={15,22,26,35,40,51,52}, M[]={5,6,7,8,9,10,11};
 for(int i=0;i<7;i++)for(int t=0;t+L[i]<=57;t++){win[ni]=((1ULL<<L[i])-1)<<t;mx[ni++]=M[i];}
 start=std::chrono::steady_clock::now();sel[0]=0;dfs(1,1,full^1,0,budget);
 printf("END %lld %lld %s\n",nodes,found,stop?"limited":"exhaustive");
}
'''
def verify(a,b,d,m,n,z):
    x=F(d*m*m,n*n);y=F(d*m*z,n**3);A,B=a*a,b*b
    assert y*y==x*(x+A)*(x+B)
    for i in range(2):
        if not y:return False
        t=(3*x*x+2*(A+B)*x+A*B)/(2*y)
        u=t*t-A-B-2*x
        x,y=u,t*(x-u)-y
    return bool(y)
def run(exe,args,data,timeout):
    return subprocess.run([exe,*map(str,args)],input=data,text=True,capture_output=True,
                          timeout=timeout,check=True).stdout.splitlines()
sym={(0,a,c-a,c) for c in range(3,57) for a in range(1,(c+1)//2) if gcd(a,c)==1}
prop5={(0,1,2,3),(0,1,3,4),(0,1,4,5),(0,2,3,5),(0,1,5,6)}
exc=set()
for a,b in combinations(range(1,8),2):
    if (a+b)**2<=56 and gcd(a,b)==1:
        I=(0,a*a,b*b,(a+b)**2);exc.update((I,rev(I)))
pts={}
with tempfile.TemporaryDirectory() as td:
    point=os.path.join(td,'point');search=os.path.join(td,'search')
    for exe,code in [(point,src),(search,dfs)]:
        subprocess.run([shutil.which('g++') or 'clang++','-x','c++','-std=c++17','-O3','-march=native','-o',exe,'-'],
                       input=code,text=True,check=True)
    for M,N in [(64,12),(1600,320)]:
        missing=sorted(sym-prop5-pts.keys())
        lines=run(point,[],''.join(f'{a} {b} {M} {N}\n' for _,a,b,c in missing),100)
        for row in lines:
            a,b,d,m,n,z=map(int,row.split())
            if verify(a,b,d,m,n,z):pts[0,a,b,a+b]=(d,m,n,z)
        print("positive rank symmetric",M,N,len(pts),"/",len(sym),flush=True)
    qmiss=sym-pts.keys()-prop5
    lines=[(4,*I) for I in prop5|exc]+[(6,*I) for I in qmiss]
    for I in P-allowed:lines.extend((5,*J) for J in {I,rev(I)})
    data=''.join(' '.join(map(str,row))+'\n' for row in sorted(lines))
    for strong,budget in [(1,0),(0,0),(1,1),(0,1),(1,2)]:
        out=run(search,[strong,budget,18,500],data,25)
        print("table2",strong,"uncertified quartet closing-vertex budget",budget,out[-1],flush=True)
        if len(out)==1:continue
        grades=[]
        for row in out[:-1]:
            w=int(row.split()[1]);S=tuple(i for i in range(57) if w>>i&1)
            Q=Counter(norm(J) for J in combinations(S,4))
            assert not Q.keys()&(prop5|exc)
            missing=tuple(sorted(Q.keys()&qmiss))
            U=Counter(canon(J) for J in combinations(S,5) if norm(J)[-1]<=18)
            assert U.keys()<=allowed
            grades.append((len(missing),sum(Q[I] for I in missing),len(U),S,missing,tuple(sorted(U.items()))))
        seen=set()
        for g in sorted(grades):
            if g[4] in seen:continue
            print("MASK",g,flush=True);seen.add(g[4])
            if len(seen)==8:break
        if not min(grades)[0]:
            S=min(grades)[3]
            print("verified symmetric witnesses (d,m,n,z):",[(I,pts[I]) for I in sorted({norm(J) for J in combinations(S,4)}&sym)])
            break
```
