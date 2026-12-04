```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, isqrt, comb
from pathlib import Path
import subprocess, base64, zlib, struct

@lru_cache(None)
def primes(n):
    ps=[]; p=2
    while p*p<=n:
        if n%p==0:
            ps.append(p)
            while n%p==0: n//=p
        p+=1
    return tuple(ps+([n] if n>1 else []))

def insert(D,x):
    while x:
        k=x.bit_length()-1
        if k not in D: D[k]=x; return
        x^=D[k]

@lru_cache(None)
def sym(x,p):
    assert x
    v=0
    while x%p==0: x//=p; v^=1
    return v|((x%8//2 if p==2 else int(pow(x%p,(p-1)//2,p)!=1))<<1)

@lru_cache(None)
def dual(rows,w):
    return tuple(m for m in range(1,1<<w) if all(not ((r&m).bit_count()&1) for r in rows))

def local(A,B,p):
    w=3 if p==2 else 2
    R=(0,4*A,4*B) if p==2 else (0,A,B)
    D={}
    for x,y in [(A*B,-A),(A,A*(A-B))]: insert(D,sym(x,p)|(sym(y,p)<<w))
    power=1
    while len(D)<w:
        for root in R:
            for u in ((1,3,5,7) if p==2 else range(1,p)):
                a=root+power*u; b=a-R[1]; c=a-R[2]
                if a and b and c:
                    s,t=sym(a,p),sym(b,p)
                    if s^t==sym(c,p): insert(D,s|(t<<w))
                    if len(D)==w: break
            if len(D)==w: break
        power*=p
        assert power<=16*p*p*(1+max(R)) or len(D)==w
    return dual(tuple(sorted(D.values())),2*w)

def selmer(A,B):
    ps=sorted(set((2,)+primes(A)+primes(B)+primes(B-A)))
    gs=[(p,0) for p in ps if not A*B%p]+[(-1,1)]+[(p,1) for p in ps if not A*(B-A)%p]
    eq={}
    for p in ps:
        w=3 if p==2 else 2
        cols=[sym(g,p)<<(w*k) for g,k in gs]
        for m in local(A,B,p): insert(eq,sum((((m&c).bit_count()&1)<<j) for j,c in enumerate(cols)))
    return len(gs)-len(eq)-2

def tors(A,B):
    T=0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59):
        if A*B*(A-B)%p:
            n=1+sum(1 if z==0 else 2 if z==1 else 0 for x in range(p)
                    for z in [pow(x*(x-A)*(x-B)%p,(p-1)//2,p)])
            T=gcd(T,n)
            if T==4: break
    return T

def sqrtq(x):
    if x<0: return None
    h=isqrt(x.numerator*x.denominator)
    return F(h,x.denominator) if h*h==x.numerator*x.denominator else None

def add(A,B,P,Q):
    x,y=P; z,w=Q
    if x==z and y==-w: return None
    m=(3*x*x-2*(A+B)*x+A*B)/(2*y) if x==z else (w-y)/(z-x)
    u=m*m+A+B-x-z
    return u,m*(x-u)-y

sq=[1]*(57*57)
for h in range(2,57):
    for k in range(h*h,len(sq),h*h): sq[k]=h
by=defaultdict(list)
for b,c,d in combinations(range(1,57),3):
    A,B=d*(c-b),c*(d-b)
    h=sq[gcd(A,B)]
    by[A//h**2,B//h**2].append((b,c,d,h))

stats=Counter(); exceptions=[]; placed0=0; primzero=set()
with open("catalog","w") as f:
    for cid,((A,B),sh) in enumerate(by.items()):
        r=selmer(A,B)
        n=sum(57-d for b,c,d,h in sh)
        if r==1:
            for prop,flag in [('all',True),('tors-bound-4',tors(A,B)==4),
                              ('multiple-oriented-shapes',len(sh)>1),
                              ('multiple-placements',n>1)]:
                if flag: stats[prop,'models']+=1; stats[prop,'pairs']+=comb(n,2)
        T=tors(A,B) if r==0 else None
        for b,c,d,h in sh:
            if r==0:
                assert T in (8,12,16)
                # The four normalized squares put the image in P+2E.
                # This coset is negation-stable, contains +/-P, and a
                # third point if alone must be 2-torsion (not x>B).
                # For T=16, 2E can additionally contain halves of B.
                if T==16:
                    x0=F(c*d,h*h); P=x0,F(b*c*d,h**3)
                    H=[(F(B),F(0))]
                    rt=sqrtq(F(B*(B-A)))
                    if rt is not None:
                        for x in (B-rt,B+rt):
                            y=sqrtq(x*(x-A)*(x-B))
                            if y is not None: H.extend([(x,y),(x,-y)])
                    slopes=set()
                    for Q in H:
                        R=add(A,B,P,Q)
                        if R and R[0]>B:
                            s=(R[0]/x0-1)/b
                            if s and all(sqrtq(1+i*s)!=None for i in (0,b,c,d)): slopes.add(s)
                    for s in sorted(slopes):
                        best=max(sum(sqrtq(1+i*s)!=None for i in range(lo,lo+57))
                                 for lo in range(d-56,1))
                        exceptions.append(((b,c,d),str(s),best))
                        assert best<13
                placed0+=57-d
                g=gcd(b,gcd(c,d))
                primzero.add(min((b//g,c//g,d//g),((d-c)//g,(d-b)//g,d//g)))
            print(b,c,d,cid,r,file=f)
print("Rank-zero four-cut placements:",placed0,"primitive shapes modulo reflection:",len(primzero),
      "exceptional nonconstant slopes/window maxima:",exceptions,flush=True)
print("Rank-one upper-bound diagnostics:",sorted(stats.items()),flush=True)
print("Rebuildable primitive four-cut list (b,c,d as three bytes, base85/zlib):",
      base64.b85encode(zlib.compress(bytes(v for s in sorted(primzero) for v in s),9)).decode(),flush=True)

cpp=r'''
#include <cstdio>
#include <cstdint>
#include <algorithm>
using U=uint64_t;
U ban[57][57][57],cat[3][114],hist[3][8][2],weights[3][8],pool,serial;
int id[57][57][57],rk[28000],cnt[3],ix[13]; U seen[28000];FILE *out;
void seed(int h,const int*s,int n){
 int span=s[n-1];
 for(int r=0;r<2;r++)for(int t=0;t+span<57;t++){
  U m=0;for(int j=0;j<n;j++)m|=1ULL<<(t+(r?span-s[j]:s[j]));
  cat[h][cnt[h]++]=m;
 }
}
void leaf(U mask){
 int span=ix[12]; U rev=0;
 for(int j=0;j<13;j++)rev|=1ULL<<(span-ix[j]);
 if(mask>rev)return;
 ++pool;++serial;int dup=0;
 for(int i=0;i<10&&dup<2;i++)for(int j=i+1;j<11&&dup<2;j++)
 for(int k=j+1;k<12&&dup<2;k++)for(int l=k+1;l<13&&dup<2;l++){
   int c=id[ix[j]-ix[i]][ix[k]-ix[i]][ix[l]-ix[i]];
   if(seen[c]==serial)dup=std::max(dup,rk[c]==1?2:1);
   seen[c]=serial;
 }
 int cut=0;
 for(int h=0;h<3;h++)for(int j=0;j<cnt[h];j++)
   if((mask&cat[h][j])==cat[h][j]){cut|=1<<h;break;}
 hist[dup][cut][mask==rev]++;weights[dup][cut]+=(57-span)*(1+(mask!=rev));
 if(dup<2)fwrite(&mask,8,1,out);
}
void dfs(int k,U mask,U avail){
 if(k==13){leaf(mask);return;}
 while(__builtin_popcountll(avail)>=13-k){
   int v=__builtin_ctzll(avail);avail&=avail-1;
   U w=avail;
   for(int i=0;i<k-1;i++)for(int j=i+1;j<k;j++)w&=~ban[ix[i]][ix[j]][v];
   ix[k]=v;
   if(__builtin_popcountll(w)>=12-k)dfs(k+1,mask|(1ULL<<v),w);
 }
}
int main(){
 FILE *f=fopen("catalog","r");int b,c,d,cl,r;
 while(fscanf(f,"%d%d%d%d%d",&b,&c,&d,&cl,&r)==5){
   id[b][c][d]=cl;rk[cl]=r;
   if(!r)for(int a=0;a+d<57;a++)ban[a][a+b][a+c]|=1ULL<<(a+d);
 }
 fclose(f);out=fopen("strongsurv","wb");
 int s0[]={0,1,3,11,22,25,32,36},s1[]={0,1,2,11,17,35},s2[]={0,1,11,13,30,45};
 seed(0,s0,8);seed(1,s1,6);seed(2,s2,6);dfs(1,1,(1ULL<<57)-2);fclose(out);
 printf("canonical pool %llu\n",(unsigned long long)pool);
 puts("dup (0 none, 1 higher-bound only, 2 bound-one present), named-cut mask, asymmetric, symmetric, translated placements");
 for(int i=0;i<3;i++)for(int j=0;j<8;j++)if(weights[i][j])
 printf("%d %d %llu %llu %llu\n",i,j,(unsigned long long)hist[i][j][0],(unsigned long long)hist[i][j][1],(unsigned long long)weights[i][j]);
}
'''
Path("driver.cpp").write_text(cpp)
subprocess.run(["g++","-O3","-mpopcnt","driver.cpp","-o","driver"],check=True)
subprocess.run(["./driver"],check=True)
data=Path("strongsurv").read_bytes()
print("No repeated Selmer-bound-one model: canonical survivors",len(data)//8)
if len(data)<=12000:
    print("Survivor masks (little-endian uint64, base85/zlib):",
          base64.b85encode(zlib.compress(data,9)).decode())
```
