```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from itertools import combinations
from functools import reduce, lru_cache
from operator import xor
from math import gcd, prod, isqrt
from collections import Counter, defaultdict
from fractions import Fraction as F

# Search the SAME 98,280 sextics simultaneously at denominators above the
# previous cutoff. This is a bounded point search, not a completeness proof.
# If gcd(a,q)=1 and prod(a+h*q) is square, every odd-valuation prime of
# a+h*q divides another factor, hence divides a nonzero offset difference
# <=28. So each factor is a signed square times a product of primes <=23.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using ll=long long;
constexpr int A=500000, Q=500000, L=A+28*Q, missing=65535;
vector<unsigned short> cls(A+L+1,missing);
vector<int> by[29][29], anchors;
vector<unsigned> masks(Q+1);
ll candidatePairs=0, found=0, examined=0;
int md(int a,int h){int r=a%h;return r<0?r+h:r;}
void init(){
 int P[]={2,3,5,7,11,13,17,19,23};
 for(int m=0;m<512;m++){
  int d=1;for(int j=0;j<9;j++)if(m>>j&1)d*=P[j];
  for(int i=1;(ll)d*i*i<=L;i++){
   int z=(ll)d*i*i;
   assert(cls[A+z]==missing);cls[A+z]=m;
   if(z<=A){cls[A-z]=m|512;anchors.push_back(z);}
  }
 }
 sort(anchors.begin(),anchors.end());
 for(int n=-A;n<=L;n++)if(cls[A+n]!=missing){
  for(int h=1;h<=28;h++){
   int r=md(n,h);by[h][r].push_back((n-r)/h);
  }
 }
}
void subsets(char tag,int a,int q,unsigned avail,int left,unsigned chosen,int parity){
 if(!left){
  if(!parity){cout<<tag<<' '<<a<<' '<<q<<' '<<chosen<<'\n';if(tag=='R')++found;}
  return;
 }
 while(__builtin_popcount(avail)>=left){
  int i=__builtin_ctz(avail);avail&=avail-1;
  int c=cls[A+a+i*q];assert(c!=missing);
  subsets(tag,a,q,avail,left-1,chosen|(1u<<i),parity^c);
 }
}
void search(int a,int lo,int hi,char tag){
 assert(cls[A+a]!=missing);
 fill(masks.begin()+lo,masks.begin()+hi+1,0u);
 for(int h=1;h<=28;h++){
  int r=md(a,h),v=(a-r)/h;
  const auto &arr=by[h][r];
  auto stop=upper_bound(arr.begin(),arr.end(),v+hi);
  unsigned bit=1u<<h;
  for(auto it=lower_bound(arr.begin(),stop,v+lo);it!=stop;++it)
   masks[*it-v]|=bit;
 }
 for(int q=lo;q<=hi;q++)if(__builtin_popcount(masks[q])>=5 && gcd(abs(a),q)==1){
  if(tag=='R')++candidatePairs;
  subsets(tag,a,q,masks[q],5,1,cls[A+a]);
 }
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 auto start=chrono::steady_clock::now();init();
 search(1,24,24,'C');search(-7,8,8,'C');search(-12,7,7,'C');
 int bound=0;
 for(int a:anchors){
  if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>195)break;
  search(a,10001,Q,'R');search(-a,10001,Q,'R');examined+=2;bound=a;
 }
 if(bound==anchors.back())bound=A;
 cout<<"S "<<bound<<' '<<Q<<' '<<examined<<' '<<candidatePairs<<' '<<found<<'\n';
}
'''
with TemporaryDirectory(prefix="sextic_points_") as w:
    src=Path(w)/"points.cpp"; exe=Path(w)/"points"
    src.write_text(cpp)
    run(["g++","-O3","-march=native","-std=c++17",str(src),"-o",str(exe)],check=True)
    lines=run([str(exe)],check=True,capture_output=True,text=True,timeout=225).stdout.splitlines()
controls=defaultdict(set); found=defaultdict(set)
for line in lines:
    s=line.split()
    if s[0]=="S":
        bound,Q,na,ncand,nfound=map(int,s[1:]);continue
    a,q,m=map(int,s[1:]); H=tuple(i for i in range(29) if m>>i&1)
    z=prod(a+q*h for h in H)
    assert len(H)==6 and H[0]==0 and gcd(a,q)==1 and z>0 and isqrt(z)**2==z
    (controls if s[0]=="C" else found)[a,q].add(H)
assert nfound==sum(map(len,found.values()))
for a,q in ((1,24),(-7,8),(-12,7)):
    brute=set()
    for r in combinations(range(1,29),5):
        H=(0,)+r; z=prod(a+q*h for h in H)
        if z>0 and isqrt(z)**2==z: brute.add(H)
    assert controls[a,q]==brute
print("Direct bigint controls (a,q,number of sextics):",
      [(a,q,len(controls[a,q])) for a,q in controls])
print("Exhaustive rectangle on ALL translated sextics: |numerator| <=",bound,
      "and 10001 <= denominator <=",Q)
print("Supported nonzero signed anchors examined, primitive pairs with >=6 supported terms, actual sextic incidences:",
      na,ncand,nfound)
print("Distinct rational parameters, distinct translated sextics:",
      len(found),len({H for v in found.values() for H in v}))
print("First raw points (a,q,H,integer square root of product):",
      [(a,q,H,isqrt(prod(a+h*q for h in H))) for a,q in sorted(found)
       for H in sorted(found[a,q])][:12])

# Transport the newly found points to all isomorphic sextics, preserving
# the quadratic twist. Include frame ties (rational branch automorphisms).
@lru_cache(None)
def char(n):
    assert n
    s=int(n<0);n=abs(n)
    for i,p in enumerate((2,3,5,7,11,13,17,19,23),1):
        while n%p==0:s^=1<<i;n//=p
    assert n==1
    return s
def rat(a,b):
    g=gcd(a,b)*(1 if b>0 else -1)
    return a//g,b//g
@lru_cache(None)
def model(H):
    best=None; mats=[]
    for A0 in (H,H[::-1]):
        for i in range(6):
            J=A0[i:]+A0[:i]; a,b,c=J[:3]; u=b-c; v=b-a
            twist=char(u)^char(a-c)^char(v)^reduce(xor,(char(h-c) for h in H if h!=c))
            k=tuple(rat(u*(h-a),v*(h-c)) for h in J[3:])+(twist,)
            if best is None or k<best: best=k;mats=[]
            if k==best:mats.append((u,-u*a,v,-v*c))
    return best,mats
def affine(S):
    lo,hi=S[0],S[-1]; g=gcd(*(h-lo for h in S))
    K=tuple((h-lo)//g for h in S); R=tuple((hi-h)//g for h in reversed(S))
    return (K,lo,g) if K<=R else (R,hi,-g)
def mob(M,z):
    a,b,c,d=M
    if z is None:return F(a,c) if c else None
    return F(a*z+b,c*z+d) if c*z+d else None
def inv(M):
    a,b,c,d=M
    return d,-b,-c,a
pts=defaultdict(set)
for (a,q),sets in found.items():
    for S in sets:
        H,b,d=affine(S); k,Ms=model(H)
        z=-(F(a,q)+b)/d
        pts[k].update(mob(M,z) for M in Ms)
def hits(a,q):
    return tuple(i for i in range(57) if (z:=a+i*q)>=0 and isqrt(z)**2==z)
W=set(); den=Counter(); genuine=[]; maxq=0
if pts:
    for r in combinations(range(1,29),5):
        S=(0,)+r; H,b,d=affine(S); k,Ms=model(H)
        if k not in pts:continue
        for z in {mob(inv(M),t) for M in Ms for t in pts[k]}:
            if z is None:continue
            t=-d*z-b; a,q=t.numerator,t.denominator
            n=prod(a+h*q for h in S)
            assert n>=0 and isqrt(n)**2==n
            maxq=max(maxq,q)
            if q>10000:den[q]+=1
            ok=all((v:=a+h*q)>=0 and isqrt(v)**2==v for h in S)
            if ok:genuine.append((a,q,S))
            if q>10000 or ok:
                W.update((a+j*q,q) for j in range(S[-1]-56,1))
counts=Counter();wins=[]
for a,q in sorted(W):
    I=hits(a,q);counts[len(I)]+=1
    if len(I)>12:wins.append((a,q,I))
print("Transported projective classes, largest listed q, distinct q>10000, high-q incidences:",
      len(pts),maxq,len(den),sum(den.values()))
print("Individual-six-square incidences:",len(genuine),genuine[:10])
print("All containing 57-term windows of listed q>10000 or six genuine squares:",
      len(W),"count histogram",sorted(counts.items()))
print("Benchmark, strict wins:",hits(1,24),wins)
```
