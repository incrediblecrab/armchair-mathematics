```python
from itertools import combinations
from functools import lru_cache
from math import gcd,prod
from collections import Counter
import tempfile,subprocess,shutil
from pathlib import Path

def can(S):
    g=gcd(*(i-S[0] for i in S))
    t=tuple((i-S[0])//g for i in S)
    return min(t,tuple(t[-1]-i for i in reversed(t)))
def ins(B,v):
    while v:
        k=v.bit_length()-1
        if k not in B:B[k]=v;return True
        v^=B[k]
def add(P,Q,e,p):
    if P is None:return Q
    if Q is None:return P
    x,y=P;z,w=Q
    if x==z:
        if not (y+w)%p:return None
        m=sum((x-e[i])*(x-e[(i+1)%3]) for i in range(3))*pow(2*y,-1,p)%p
    else:m=(w-y)*pow(z-x,-1,p)%p
    a=(m*m+sum(e)-x-z)%p
    return a,(m*(x-a)-y)%p
def m24(P,e,p):
    A=add(add(P,P,e,p),P,e,p)
    for _ in range(3):A=add(A,A,e,p)
    return A
@lru_cache(None)
def fac(n):
    n=abs(n);p=2;a=[]
    while p*p<=n:
        if n%p==0:
            a.append(p)
            while n%p==0:n//=p
        p+=1 if p==2 else 2
    return tuple(a+([n] if n>1 else []))
def sc(x,p):
    if not p:return int(x<0)
    v=0
    while x%p==0:x//=p;v^=1
    if p==2:return 4*v+int(x%8 in (3,7))+2*int(x%8 in (3,5))
    return 2*v+int(pow(x%p,(p-1)//2,p)!=1)
def dual(c,p):
    if not p:return c
    if p==2:return c&1|(c&2)<<1|(c&4)>>1
    v=c>>1
    return v+2*((c&1)^(v*(p%4==3)))
def desc(e):
    P=sorted({2}.union(*(fac(a-b) for a,b in combinations(e,2))))
    G=[-1]+P;w=len(G);B={}
    for p in [0]+P:
        gs=[sc(a,p) for a in G];A={};target=1 if not p else 3 if p==2 else 2
        def addc(c):
            if not ins(A,sum(v<<(3*i) for i,v in enumerate(c))):return
            ds=[dual(v^c[2],p) for v in c[:2]]
            ins(B,sum((((s&d).bit_count()&1)<<(j+i*w)) for i,d in enumerate(ds) for j,s in enumerate(gs)))
        for j,b in enumerate(e):
            c=[sc(b-a,p) if a!=b else 0 for a in e];c[j]=c[(j+1)%3]^c[(j+2)%3];addc(c)
        if len(A)==target:continue
        for k in range(-2,32):
            if len(A)==target:break
            d=p**max(0,-2*k);u0=p**abs(k)
            for b in e:
                if len(A)==target:break
                for u in range(1,16 if p==2 else 2*p):
                    if u%p==0:continue
                    a=[(b-z)*d+u0*u for z in e]
                    if 0 in a:continue
                    c=[sc(i,p) for i in a]
                    if not(c[0]^c[1]^c[2]):addc(c)
                    if len(A)==target:break
    return 2*(w-1)-len(B)

F=[]
for S in sorted({can((0,)+s) for s in combinations(range(1,57),3)}):
    L=prod(S[1:]);e=tuple(-L//i for i in S[1:])
    if any(m24((0,L%p),e,p) is not None for p in (59,61,67,71)):continue
    if desc(e)==0:F.append(S)
five={can((0,)+s) for s in combinations(range(1,19),4)}
Fs=set(F)
print("Finite quartet classes:",len(F),"short five classes covered:",sum(any(can(I) in Fs for I in combinations(S,4)) for S in five))
import base64,zlib
print("Primitive finite quartets, packed unsigned-byte triples:",base64.b85encode(zlib.compress(bytes(v for S in F for v in S[1:]),9)).decode(),flush=True)
exe=shutil.which("g++") or shutil.which("clang++")
if not exe:raise SystemExit("No C++ compiler")
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
using namespace std;
using U=uint64_t;
U bad[57][57][57]; int t[13],span[]={0,0,1,2,4,7,12,15,22,26,35,40,52,54};
long long n,nr,nnew,nnewr,n6,n6r;
int S[]={0,3,4,10,13};
int jet[][6]={{0,1,3,6,11,12},{0,1,5,10,11,13},{0,1,3,12,13,16},{0,1,10,11,12,16},{0,3,4,6,8,16},{0,3,4,8,13,16},{0,3,6,8,12,16},{0,4,5,6,8,16},{0,4,5,8,10,16},{0,1,5,9,11,17},{0,2,4,5,8,17},{0,2,4,5,13,17},{0,2,4,12,13,17},{0,1,2,10,13,18},{0,1,2,12,13,18},{0,1,3,5,9,18},{0,1,3,12,13,18},{0,1,5,10,16,18},{0,1,9,12,13,18},{0,1,10,13,16,18},{0,2,3,12,13,18},{0,2,5,6,10,18},{0,2,6,10,15,18}};
U extra[500],sx[15000];int ne,ns;
void put(int *s,int k,U *out,int &len){
 int D=s[k-1];
 for(int g=1;D*g<=56;g++)for(int a=0;a+D*g<=56;a++)for(int r=0;r<2;r++){
 U m=0;for(int j=0;j<k;j++)m|=1ULL<<(a+g*(r?D-s[j]:s[j]));out[len++]=m;
 }}
U range(int a,int b){return a>b?0:((1ULL<<(b+1))-(1ULL<<a));}
void dfs(int d,U m,U avail){
 if(d==13){
 n++;bool refl=false,win=false,six=false;
 for(int i=0;i<13;i++){int v=t[i]-(56-t[12-i]);if(v){refl=v<0;break;}if(i==12)refl=true;}
 nr+=refl;
 for(int j=0;j<ne&&!win;j++)win=(m&extra[j])==extra[j];
 if(win){nnew++;nnewr+=refl;return;}
 for(int j=0;j<ns&&!six;j++)six=(m&sx[j])==sx[j];
 if(six){n6++;n6r+=refl;}return;
 }
 static int idx[]={0,12,1,11,2,10,3,9,4,8,5,7,6};
 int k=idx[d],l=0,h=56;
 for(int j=0;j<d;j++){
 int i=idx[j];if(i<k)l=max(l,t[i]+span[k-i+1]);else h=min(h,t[i]-span[i-k+1]);
 }
 if(l>h)return;
 U b=avail&range(l,h);
 while(b){int x=__builtin_ctzll(b);b&=b-1;U a=avail&~(1ULL<<x);
 for(int j=0;j<d;j++)for(int i=0;i<j;i++)a&=~bad[x][t[idx[j]]][t[idx[i]]];
 t[k]=x;dfs(d+1,m|(1ULL<<x),a);
 }}
int main(){
 int s[4]={};while(scanf("%d%d%d",&s[1],&s[2],&s[3])==3){
 for(int g=1;g*s[3]<=56;g++)for(int a=0;a+g*s[3]<=56;a++)for(int r=0;r<2;r++){
 array<int,4> v;for(int i=0;i<4;i++)v[i]=a+g*(r?s[3]-s[i]:s[i]);sort(v.begin(),v.end());
 do{bad[v[0]][v[1]][v[2]]|=1ULL<<v[3];}while(next_permutation(v.begin(),v.end()));
 }}
 put(S,5,extra,ne);for(auto &u:jet)put(u,6,sx,ns);
 dfs(0,0,range(0,56));
 printf("quartet-only conditional superset: %lld (%lld reflection reps); containing new five: %lld (%lld); other masks covered by short successful sixes: %lld (%lld)\n",n,nr,nnew,nnewr,n6,n6r);
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d);(p/"mask.cpp").write_text(cpp)
    subprocess.run([exe,"-O3","-std=c++17",str(p/"mask.cpp"),"-o",str(p/"mask")],check=True)
    subprocess.run([str(p/"mask")],input="".join("%d %d %d\n"%S[1:] for S in F),text=True,timeout=240,check=True)
```
