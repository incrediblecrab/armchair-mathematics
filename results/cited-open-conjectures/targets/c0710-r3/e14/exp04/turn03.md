```python
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import subprocess, array
from overlap57 import *

by=make_shapes()
ranks={(A,B):r for A,B,r in (map(int,s.split()) for s in Path("selmer57.txt").read_text().splitlines())}

def sqrtq(x):
    if x<0: return None
    h=isqrt(x.numerator*x.denominator)
    return F(h,x.denominator) if h*h==x.numerator*x.denominator else None

def add(A,B,P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z and y==-w: return None
    m=(3*x*x-2*(A+B)*x+A*B)/(2*y) if x==z else (w-y)/(z-x)
    u=m*m+A+B-x-z
    return u,m*(x-u)-y

cuts=[]; exc=[]; tors=Counter()
for (A,B),sh in by.items():
    if ranks[A,B]: continue
    T=tors_bound(A,B)
    tors[T]+=len(sh)
    assert T in (8,12,16)
    for b,c,d in sh:
        h=isqrt(d*(c-b)//A)
        x0=F(c*d,h*h); P=x0,F(b*c*d,h**3)
        assert P[1]**2==x0*(x0-A)*(x0-B)
        # All positive four-hit points lie in P+2E(Q). For T=8 or 12
        # this has size <=2 or <=3 and is stable under negation.
        # It contains ±P. Any third point is infinity or a branch point.
        slopes=set()
        if T==16:
            # E(Q)[2] is full; order divides 16 and rational 4-torsion
            # is not full (Weil pairing). The only rationally divisible
            # branch point is B. Thus 2E lies among O,B,and the halves of B.
            double_image=[(F(B),F(0))]
            rt=sqrtq(F(B*(B-A)))
            if rt is not None:
                for x in (B+rt,B-rt):
                    y=sqrtq(x*(x-A)*(x-B))
                    if y is not None:
                        double_image.extend([(x,y),(x,-y)])
            for Q in double_image:
                R=add(A,B,P,Q)
                if R and R[0]>B:
                    s=(R[0]/x0-1)/b
                    if s and all(sqrtq(1+i*s)!=None for i in (0,b,c,d)):
                        slopes.add(s)
        best=0
        for s in slopes:
            for lo in range(d-56,1):
                best=max(best,sum(sqrtq(1+i*s)!=None for i in range(lo,lo+57)))
        if slopes: exc.append(((b,c,d),tuple(map(str,sorted(slopes))),best))
        assert best<13
        cuts.append((b,c,d))
print("Rank-zero models' oriented shapes by torsion upper bound",tors,
      "nonconstant positive-root exceptions, maximum in a full window",exc,flush=True)
print("Rank-zero win cuts, anchored/placed:",len(cuts),sum(57-d for b,c,d in cuts),flush=True)
Path("zero57.txt").write_text("".join(f"{b} {c} {d}\n" for b,c,d in cuts))

cpp=r'''
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
using U=uint64_t;
U ban[57][57][57],nodes[15],placements[2],patterns[2];
int ix[13]; FILE *file;
void dfs(int k,U mask,U avail){
 ++nodes[k];
 if(k==13){
   int span=ix[12]; U rev=0;
   for(int j=0;j<13;j++)rev|=1ULL<<(span-ix[j]);
   if(mask>rev)return;
   fwrite(&mask,8,1,file);
   ++patterns[mask==rev];placements[mask==rev]+=(57-span)*(1+(mask!=rev));return;
 }
 while(__builtin_popcountll(avail)>=13-k){
   int v=__builtin_ctzll(avail);avail&=avail-1;
   U w=avail;
   for(int i=0;i<k-1;i++)for(int j=i+1;j<k;j++)
     w&=~ban[ix[i]][ix[j]][v];
   ix[k]=v;
   if(__builtin_popcountll(w)>=12-k)dfs(k+1,mask|(1ULL<<v),w);
 }
}
int main(){
 FILE *f=fopen("zero57.txt","r");int b,c,d;
 while(fscanf(f,"%d%d%d",&b,&c,&d)==3)
    for(int a=0;a+d<57;a++)ban[a][a+b][a+c]|=1ULL<<(a+d);
 fclose(f);file=fopen("pool57.bin","wb");
 dfs(1,1,((1ULL<<57)-2));fclose(file);
 printf("canonical nonsymmetric/symmetric: %llu/%llu; placements %llu; depth-12 nodes %llu\n",
 (unsigned long long)patterns[0],(unsigned long long)patterns[1],(unsigned long long)(placements[0]+placements[1]),(unsigned long long)nodes[12]);
}'''
Path("pool57.cpp").write_text(cpp)
subprocess.run(["g++","-O3","-mpopcnt","pool57.cpp","-o","pool57"],check=True)
subprocess.run(["./pool57"],check=True)

def norm(S):
    lo=min(S)
    return tuple(i-lo for i in sorted(S))
def copies(S):
    return {sum(1<<(i+t) for i in u) for u in (norm(S),norm([-i for i in S]))
            for t in range(57-max(u))}
def contains(m,patterns):
    return any(m&t==t for t in patterns)
seeds=[(0,1,3,11,22,25,32,36),(0,1,2,11,17,35),(0,1,11,13,30,45)]
catalog=[copies(s) for s in seeds]
pool=array.array("Q");pool.frombytes(Path("pool57.bin").read_bytes())
counts=Counter()
for m in pool:
    span=m.bit_length()-1
    rev=sum(1<<(span-j) for j in range(span+1) if m>>j&1)
    key=sum(1<<j for j,s in enumerate(catalog) if contains(m,s))
    counts[key]+=(57-span)*(1+(rev!=m))
print("Three named historical cuts: exact placement Venn histogram on rank-zero survivors (bits 1,2,4):",sorted(counts.items()))
```
