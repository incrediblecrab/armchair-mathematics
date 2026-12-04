```python
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd,isqrt
import subprocess, time, os

# Each run is fresh. Reconstruct the census and use it in this same run.
def sq(n): return n>=0 and isqrt(n)**2==n
@lru_cache(None)
def sp(n):
    return next(s for s in range(isqrt(n),0,-1) if n%(s*s)==0)
def add(P,Q,u,v):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z:
        if y==-w: return None
        m=F(3*x*x-2*(u+v)*x+u*v,2*y)
    else: m=F(w-y,z-x)
    h=m*m+u+v-x-z
    return h,m*(x-h)-y
@lru_cache(None)
def primes(n):
    n=abs(n); p=2; r=[]
    while p*p<=n:
        if n%p==0:
            r.append(p)
            while n%p==0:n//=p
        p+=1
    return tuple(r+([n] if n>1 else []))
@lru_cache(None)
def tab(p,k):
    M=p**k
    sqr={i*i%M for i in range(M//2+1)}
    z=[(i*i%M,pow(i,4,M)) for i in range(M//2+1)]
    return M,sqr,z,z[::p]
def possible(d,A,B,p,k):
    M,S,Z,V=tab(p,k)
    a,b,c=d%M,A%M,(B//d)%M
    return (any((a*y+b*x+c)%M in S for x,y in Z) or
            any((c*y+b*x+a)%M in S for x,y in V))
@lru_cache(None)
def sel(A,B):
    D=[1]
    for p in primes(B):D += [p*x for x in D]
    D += [-x for x in D]
    bad=primes(2*B*(A*A-4*B))
    keep=[]
    for d in D:
        if d<0 and B//d<0 and (A<=0 or A*A<4*B):continue
        if all(possible(d,A,B,p,k) for p in bad for k in (
                (3,5,7,9,11) if p==2 else (1,2,3) if p<=17 else (1,2))):
            keep.append(d)
    return tuple(sorted(keep))
@lru_cache(None)
def rk(u,v):
    best=None
    for e in (0,u,v):
        b,c=[z for z in (0,u,v) if z!=e]
        A=3*e-u-v;B=(e-b)*(e-c)
        S=sel(A,B); D=sel(-2*A,A*A-4*B)
        row=(len(S)*len(D),e,S,D)
        if best is None or row<best:best=row
        if row[0]==4:break
    return best
def fsqrt(x):
    return F(isqrt(x.numerator),isqrt(x.denominator)) if sq(x.numerator) and sq(x.denominator) else None
def tors(P,o,u,v):
    R=None; pts=set()
    for _ in range(o):
        pts.update(add(R,T,u,v) for T in (None,(0,0),(u,0),(v,0)))
        R=add(R,P,u,v)
    if len(pts)==8:
        for Q in list(pts):
            if Q is None or not Q[1]:continue
            rr=[fsqrt(Q[0]-e) for e in (0,u,v)]
            if None in rr:continue
            a,b,c=rr
            if a*b*c!=-Q[1]:c=-c
            w=a*b+b*c+c*a; H=(Q[0]+w,-Q[1]-(a+b+c)*w)
            assert add(H,H,u,v)==Q
            pts.update(add(H,T,u,v) for T in list(pts))
            break
    return pts

cuts=[]; models={}; counts=Counter()
for i,j,k in combinations(range(1,57),3):
    s=sp(gcd(k*(j-i),j*(k-i))); s2=s*s
    u,v=k*(j-i)//s2,j*(k-i)//s2
    P=F(j*k,s2),F(-i*j*k,s**3)
    models[i,j,k]=(u,v)
    R=P; o=0
    for n in range(2,9):
        R=add(R,P,u,v)
        if R is None:
            o=n;break
        if R[0].denominator!=1:break
    if not o or rk(u,v)[0]!=4:continue
    for Q in tors(P,o,u,v):
        if Q is None:t=F(0)
        elif s2*Q[0]==j*k:continue
        else:t=F(i*j*k,j*k-s2*Q[0])
        z=[x*t.denominator-t.numerator for x in (0,i,j,k)]
        if min(z)>=0 and all(sq(max(z)*w) for w in z):break
    else:
        cuts.append((i,j,k));counts['placements']+=57-k
print("Certified four-cut shapes and placements:",len(cuts),counts,flush=True)

# Count *all* four-cut survivors by diameter in one DFS; save a bounded,
# deterministically selected cohort for exact pair ranking.
cpp=r'''
#include<cstdio>
#include<cstdint>
#include<cstdlib>
#include<algorithm>
using M=uint64_t;
M ban[57][57][57], mask; int sel[13],D;
unsigned long long num[57]; M sample[57][40];
inline int pop(M x){return __builtin_popcountll(x);}
void dfs(int d,M cand){
 int need=13-d,cnt=pop(cand);
 if(need==1){
   while(cand){
     int n=__builtin_ctzll(cand);cand&=cand-1;
     if(num[n]<40)sample[n][num[n]]=mask|(M(1)<<n);
     ++num[n];
   }return;
 }
 while(cnt>=need){
   M b=cand&-cand; int n=__builtin_ctzll(b);cand^=b;--cnt;
   M c=cand;
   for(int j=1;j<d && c;++j)
     for(int i=0;i<j;++i)c&=~ban[sel[i]][sel[j]][n];
   if(pop(c)>=need-1){
     sel[d]=n;mask^=b;dfs(d+1,c);mask^=b;
   }
 }
}
int main(int argc,char**argv){
 D=atoi(argv[1]);int i,j,k;
 while(scanf("%d %d %d",&i,&j,&k)==3)
    for(int a=0;a+k<=D;++a)ban[a][a+i][a+j]|=M(1)<<(a+k);
 mask=1;sel[0]=0;dfs(1,(M(1)<<(D+1))-2);
 for(int n=12;n<=D;++n)if(num[n]){
  printf("%d %llu",n,num[n]);
  for(int j=0;j<std::min(40ULL,num[n]);++j)printf(" %llu",(unsigned long long)sample[n][j]);
  puts("");
 }
}
'''
open("m.cpp","w").write(cpp)
subprocess.run(["g++","-O3","-mpopcnt","m.cpp","-o","m"],check=True)
raw="".join("%d %d %d\n"%c for c in cuts); rows=[]
for D,limit in [(44,20),(50,40),(56,125)]:
    try:
        r=subprocess.run(["./m",str(D)],input=raw,text=True,capture_output=True,check=True,timeout=limit)
    except subprocess.TimeoutExpired:
        print("Diameter cutoff timed out:",D,flush=True);break
    rows=[list(map(int,l.split())) for l in r.stdout.splitlines()]
    print("All anchored four-cut survivors through diameter",D,[(z[0],z[1]) for z in rows],flush=True)

# Rank pairs in the exact cohort defined by the first <=40 lexicographic
# survivors at each completed diameter. Count a set only once per pair
# up to simultaneous translation. Do not equate x-twists.
freq=Counter(); example={}; samples=0
for diam,tot,*masks in rows:
    for m in masks:
        I=tuple(i for i in range(57) if m>>i&1)
        buckets=defaultdict(list)
        for A in combinations(I,4):
            i,j,k=[z-A[0] for z in A[1:]]
            buckets[models[i,j,k]].append(A)
        seen=set()
        for uv,ls in buckets.items():
            for A,B in combinations(ls,2):
                h=A[0]
                key=(uv,tuple(x-h for x in A),tuple(x-h for x in B))
                seen.add(key)
                if key not in example:example[key]=I
        freq.update(seen);samples+=1
print("Ranked cohort size:",samples,"distinct translate-normalized pair keys:",len(freq))
found=0
for key,n in freq.most_common():
    uv,A,B=key
    r=rk(*uv)
    if r[0]!=8:continue
    # Rank lower bound: an infinite-order point at infinity on either cover.
    infinite=False
    for C in (A,B):
        i,j,k=[z-C[0] for z in C[1:]];s=isqrt(k*(j-i)//uv[0])
        P=F(j*k,s*s),F(-i*j*k,s**3);R=P
        for ell in range(2,9):
            R=add(R,P,*uv)
            if R is None:break
        else:infinite=True;break
    if not infinite:continue
    print("Rank-one pair/support/model/2-descent/witness set:",(A,B),n,uv,r,example[key],flush=True)
    found+=1
    if found==8:break
```
