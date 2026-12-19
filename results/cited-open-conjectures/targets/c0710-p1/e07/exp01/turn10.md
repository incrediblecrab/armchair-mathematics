```python
from itertools import combinations
from collections import defaultdict, Counter
from fractions import Fraction
from math import gcd, isqrt
import os, shutil, subprocess, tempfile

# Enumerate actual five-hit slopes as lower bounds, never as complete lists.
# Two distinct signed projective slopes certify that a diameter <=18 class
# was not among the paper's successful five-point classifications (section 6/7).
src = r'''
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <numeric>
#include <algorithm>
using Z=int64_t; using L=__int128; using U=uint32_t;
const int primes[]={13,17,19,23,29,31,37,41,43,47,53,59};
const int K=sizeof(primes)/sizeof(int);
U tab[K][61][61];
int red(Z v,int p){int z=v%p;return z<0?z+p:z;}
bool sq(L v){
 if(v<0)return false;
 Z s=(Z)sqrtl((long double)v);
 while((L)s*s>v)--s;
 while((L)(s+1)*(s+1)<=v)++s;
 return (L)s*s==v;
}
int main(int argc,char**argv){
 int H=atoi(argv[1]);
 for(int b=2;b<=16;b++)for(int a=1;a<b;a++){
  U tail=((1U<<19)-1)^((1U<<(b+1))-1);
  for(int k=0;k<K;k++){
   int p=primes[k];bool qr[61]={};
   for(int j=0;j<p;j++)qr[j*j%p]=1;
   for(int n=0;n<p;n++)for(int m=0;m<p;m++){
    Z u=(Z)b*n*n-2*b*n*m+(b-a)*m*m;
    Z v=(Z)b*n*n-2*(b-a)*n*m+(b-a)*m*m;
    int A=red((Z)a*a*(u%p)*(u%p),p);
    int Q=red(a*((v%p)*(v%p)-(u%p)*(u%p)),p);
    U mask=0;
    for(int j=b+1;j<=18;j++)if(qr[(A+j*Q)%p])mask|=1U<<j;
    tab[k][n][m]=mask;
   }
  }
  for(int n=1;n<=H;n++){
   const U* row[K];
   for(int k=0;k<K;k++)row[k]=tab[k][n%primes[k]];
   for(int m=1;m<n;m++){
    U v=tail;
    for(int k=0;k<K;k++){
     v&=row[k][m%primes[k]];
     if(!(v&(v-1)))break;
    }
    if(!(v&(v-1)) || std::gcd(m,n)!=1)continue;
    Z u=(Z)b*n*n-2LL*b*n*m+(Z)(b-a)*m*m;
    Z w=(Z)b*n*n-2LL*(b-a)*n*m+(Z)(b-a)*m*m;
    Z A=(Z)a*u*u,Q=w*w-u*u;
    if(Q<=0)continue;
    U hits=0;
    while(v){
     int j=__builtin_ctz(v);v&=v-1;
     if(sq((L)a*(A+(L)j*Q)))hits|=1U<<j;
    }
    if(!(hits&(hits-1)))continue;
    Z g=std::gcd(A,Q);
    printf("%d %d %u %lld %lld\n",a,b,hits,(long long)(Q/g),(long long)(A/g));
   }
  }
 }
}
'''
def norm(J):
    m=min(J);g=gcd(*(i-m for i in J))
    return tuple(sorted((i-m)//g for i in J)),g
def rev(I):return tuple(I[-1]-x for x in I[::-1])
def reduce(q,a):
    g=gcd(q,a)
    return (q//g,a//g)
def isratiosquare(a,b):
    if b==0:return False
    f=Fraction(a,b)
    return f>=0 and all(isqrt(z)**2==z for z in (f.numerator,f.denominator))
cat=defaultdict(set)
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,'slopes')
    subprocess.run([shutil.which('g++') or 'clang++','-x','c++','-std=c++17',
                    '-O3','-march=native','-o',exe,'-'],input=src,text=True,check=True)
    res=subprocess.run([exe,'1450'],capture_output=True,text=True,check=True,timeout=185)
for line in res.stdout.splitlines():
    a,b,w,q,c=map(int,line.split())
    for i,j in combinations([s for s in range(b+1,19) if w>>s&1],2):
        J,g=norm((0,a,b,i,j))
        Q,A=reduce(q*g,c)
        den=next(A+Q*h for h in J if A+Q*h)
        assert all(isratiosquare(A+Q*h,den) for h in J)
        cat[J].add((Q,A));cat[rev(J)].add(reduce(-Q,A+Q*J[-1]))
P={min(I,rev(I)) for j in combinations(range(1,19),4) for I,g in [norm((0,)+j)]}
multi={I for I in P if len(cat[I])>1}
hi={(I,q,a) for I in set(cat) for q,a in cat[I] if q>1048576}
print("normalized reflection classes",len(P),"witness multiplicity histogram",
      sorted(Counter(len(cat[I]) for I in P).items()))
print("orientations with a witnessed positive reduced numerator > cutoff",len({I for I,_,_ in hi}))
for I,q,a in sorted(hi):
    print("HIGH",I,q,a)
for I in sorted(multi):
    print("MULTIPLE",I,sorted(cat[I]))
for S in [(0,1,2,7,15,23,24,34,38,45,52,53,55),
          (0,1,2,5,15,22,29,34,45,46,51,53,56),
          (0,2,4,11,22,23,24,29,37,45,46,48,56)]:
    print("MASK",S)
    for J in combinations(S,5):
        I,g=norm(J)
        if I[-1]<=18:print("  ",J,I,sorted(cat[I]))
```
