```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
from math import gcd,isqrt
from ctypes.util import find_library
from importlib.util import find_spec
import tempfile,subprocess,shutil,os

def norm(J):
    m=min(J);g=gcd(*(i-m for i in J))
    return tuple(sorted((i-m)//g for i in J))
def rev(I):return tuple(I[-1]-x for x in I[::-1])
def canon(J):
    I=norm(J)
    return min(I,rev(I))
@lru_cache(None)
def sf(v):
    for p in range(2,isqrt(abs(v))+1):
        while v%(p*p)==0:v//=p*p
    return v
def biq(I):
    for J in combinations(I,3):
        A,B=({sf((x-a)*(x-b)) for a,b in combinations(J,2)} for x in set(I)-set(J))
        if 1 in A or 1 in B or A&B:return False
    return True
seeds=[(0,1,2,6,10),(0,3,5,6,10),(0,2,4,5,11),(0,2,5,7,11),(0,1,5,8,11),(0,1,6,8,11),
       (0,1,2,7,12,15),(0,1,6,8,11,19,23),(0,1,3,11,17,22,23,30),
       (0,2,4,13,14,19,30,33,41),(0,2,7,14,17,24,37,40,43,48)]
named={canon(J) for S in seeds for J in combinations(S,5)}
ranktext="""1 2 11 15;1 3 6 13;1 3 7 18;1 6 11 13;1 10 12 15;1 12 15 18;1 13 15 18;
2 3 10 14;2 4 12 17;2 4 14 17;3 6 11 18;3 6 13 18;3 7 8 13;3 9 10 14;4 5 11 17;4 6 11 18;5 6 7 17;5 6 10 17;
1 2 7 13;1 5 6 18;1 5 12 13;1 5 12 15;1 6 17 18;2 3 7 17;2 3 9 15;2 4 5 17;2 4 11 15;2 6 13 15;2 9 11 15;
3 5 10 17;3 6 10 17;3 7 14 18;4 7 14 18;5 6 12 17;5 10 11 17;1 3 5 13;1 3 8 13;2 4 12 15;2 6 9 15;3 7 8 14;3 7 11 15;
1 2 7 14;1 3 14 15;1 5 14 15;2 5 10 17;2 9 10 15;3 5 7 14;1 2 12 13;1 2 15 18;1 3 11 15;
2 3 7 15;2 4 5 12;2 8 11 15;1 5 7 15;5 6 10 18;1 8 13 16"""
rankblocked={(0,*map(int,line.split())) for line in ranktext.split(';')}
P={canon((0,)+s) for s in combinations(range(1,19),4)}
free={I for I in P if I in named or biq(I)}
def point(a,b):
    A,B=a*a,b*b
    for h in (1,2,3,4):
        H=h*h
        for X in range(-B*H,min(2200,B*H+501)):
            if X in (0,-A*H,-B*H,a*b*H,-a*b*H) or gcd(X,h)>1:continue
            v=X*(X+A*H)*(X+B*H)
            if v<=0 or (Y:=isqrt(v))**2!=v:continue
            x,y=F(X,H),F(Y,h**3)
            for _ in range(2):
                if not y:break
                m=(3*x*x+2*(A+B)*x+A*B)/(2*y)
                z=m*m-A-B-2*x;x,y=z,m*(x-z)-y
            else:
                if y:return X,Y,h
@lru_cache(None)
def factors(n):
    v=set()
    for i in range(2,isqrt(n)+1):
        if n%i==0:
            v.add(i)
            while n%i==0:n//=i
    if n>1:v.add(n)
    return v
def odd_sign(a,b):
    ab=a*b;diff=b*b-a*a
    alpha=len(factors(ab)-{2})+sum(p%4==1 for p in factors(diff))
    mu=0 if ab%8==4 or (ab%2 and diff%16==8) else 1
    return alpha%2==mu
pts={(0,a,c-a,c):point(a,c-a) for c in range(3,57) for a in range(1,(c+1)//2) if gcd(a,c)==1}
pos={I for I in pts if pts[I]}
odd={I for I in pts if odd_sign(I[1],I[2])}
exceptional=set()
for a,b in combinations(range(1,8),2):
    if (a+b)**2<=56 and gcd(a,b)==1:
        I=(0,a*a,b*b,(a+b)**2);exceptional.update((I,rev(I)))
p5={(0,1,2,3),(0,1,3,4),(0,1,4,5),(0,2,3,5),(0,1,5,6)}
print("quartets: witnessed; root number -1; -1 not witnessed; remaining",
      len(pos),len(odd),len(odd-pos),len(pts.keys()-pos-odd),flush=True)
print("locally available algebra libraries",[(s,find_library(s)) for s in ['pari','ec','flint']],
      [(s,find_spec(s) is not None) for s in ['cypari2','flint','sage']],flush=True)

src=r'''
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
#include <chrono>
using U=uint64_t;
const int B=1<<19,F=B-1;
U E3[31000], E4[400000],full=(1ULL<<57)-1,win[300],outside[300];
int C[58][5],pos[57],ord[57],sel[13],mx[300],ni,lim,quota,strong;
unsigned char bad[B],cap[B];
bool stop;long long nodes,found;
std::chrono::steady_clock::time_point start;
int pc(U x){return __builtin_popcountll(x);}
int bound(U v){return cap[v&F]+cap[(v>>19)&F]+cap[(v>>38)&F];}
void dfs(int k,U S,U V){
 ++nodes;
 if((nodes&131071)==0 && std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>lim){stop=true;return;}
 if(k==13){
   if(strong)for(int j=0;j<ni;j++)if(pc(S&win[j])>mx[j])return;
   printf("M %llu\n",(unsigned long long)S);if(++found==quota)stop=true;return;
 }
 while(V){
   if(pc(V)<13-k || bound(V)<13-k || bound(V|S)<13)return;
   if(strong){
     U all=S|V;
     for(int j=0;j<13;j++)if(pc(all&outside[j])<13-mx[j])return;
     if(k>=4 && k<=10 && (k%2==0))
       for(int j=13;j<ni;j++)if(pc(all&outside[j])<13-mx[j])return;
   }
   int p=__builtin_ctzll(V),r=63-__builtin_clzll(V);if(pos[r]<pos[p])p=r;
   int n=pos[p];U bit=1ULL<<p;V^=bit;U no=0;
   for(int j=1;j<k;j++){
     int v=sel[j];int t=C[v][2]+C[n][3];
     for(int i=0;i<j;i++)no|=E3[sel[i]+t];
     int u=C[v][3]+C[n][4];
     for(int h=1;h<j;h++){
       int f=C[sel[h]][2]+u;
       for(int i=0;i<h;i++)no|=E4[sel[i]+f];
     }
   }
   sel[k]=n;dfs(k+1,S|bit,V&~no);if(stop)return;
 }
}
int main(int argc,char**argv){
 strong=atoi(argv[1]);lim=atoi(argv[2]);quota=atoi(argv[3]);
 C[0][0]=1;
 for(int i=1;i<=57;i++){C[i][0]=1;for(int j=1;j<=4;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];}
 for(int n=0;n<57;n++){int p=(n%2)?56-n/2:n/2;pos[p]=n;ord[n]=p;}
 int m,J[5];
 while(scanf("%d",&m)==1){
   for(int i=0;i<m;i++)if(scanf("%d",J+i)!=1)return 2;
   for(int d=1;d*J[m-1]<=56;d++)for(int t=0;t+d*J[m-1]<=56;t++){
     int v[5];U w=0;
     for(int i=0;i<m;i++){int p=t+d*J[i];v[i]=pos[p];w|=1ULL<<p;}
     if(w<B)bad[w]=1;
     std::sort(v,v+m);
     int z=0;for(int i=0;i<m-1;i++)z+=C[v[i]][i+1];
     (m==4?E3:E4)[z]|=1ULL<<ord[v[m-1]];
   }
 }
 for(int b=1;b<B;b*=2)for(int z=0;z<B;z+=2*b)for(int i=0;i<b;i++)bad[z+b+i]|=bad[z+i];
 for(int z=1;z<B;z++)if(!bad[z])cap[z]=pc(z);else for(int v=z;v;v&=v-1)cap[z]=std::max(cap[z],cap[z^(v&-v)]);
 const int len[]={52,51,40,35,26,22,15,12}, M[]={11,10,9,8,7,6,5,5};
 for(int i=0;i<8;i++)for(int t=0;t+len[i]<=57;t++){win[ni]=((1ULL<<len[i])-1)<<t;outside[ni]=full^win[ni];mx[ni++]=M[i];}
 start=std::chrono::steady_clock::now();sel[0]=0;dfs(1,1,full^1);
 printf("END %lld %lld %s\n",nodes,found,stop?"limited":"exhaustive");
}
'''
def run(exe,strong,extra,relax):
    # Sign -1 is only a way of prioritizing candidates, not a rank certificate.
    ban=exceptional|p5|(set() if relax else pts.keys()-pos-odd)
    for I in P-free-extra:ban.update((I,rev(I)))
    data=''.join(' '.join(map(str,(len(I),*I)))+'\n' for I in sorted(ban))
    out=subprocess.run([exe,str(strong),'26','35000'],input=data,text=True,
                       capture_output=True,check=True,timeout=34).stdout.splitlines()
    scores=[]
    def grade(S):
        Q={norm(J) for J in combinations(S,4)}&pts.keys()
        U=Counter(canon(J) for J in combinations(S,5) if norm(J)[-1]<=18)
        assert not Q&ban and U.keys()<=free|extra
        miss=sorted(Q-pos);r=sorted(U.keys()&rankblocked)
        return len(Q-pos-odd),len(miss),len(r),len(U),S,miss,r,sorted(U.items())
    # If requested to scan many masks, first rank by their hard quartet gaps.
    hardq=pts.keys()-pos-odd
    def copies(I):
        for d in range(1,56//I[-1]+1):
            w=sum(1<<(d*j) for j in I)
            for t in range(57-d*I[-1]):yield w<<t
    import numpy as np
    W=np.array([int(row.split()[1]) for row in out[:-1]],dtype=np.uint64)
    def tally(t):
        A=np.zeros(len(W),dtype=np.int16)
        for I in t:
            anycopy=np.zeros(len(W),dtype=bool)
            for v in copies(I):anycopy|=(W & np.uint64(v))==np.uint64(v)
            A+=anycopy
        return A
    if len(W):
        h=tally(hardq) if relax else np.zeros(len(W),dtype=np.int16)
        keep=np.flatnonzero(h==min(h))
        W=W[keep];m=tally(odd-pos)
        W=W[np.flatnonzero(m==min(m))][:100]
        for w in W:
            S=tuple(j for j in range(57) if int(w)>>j&1);scores.append(grade(S))
    print("table2",strong,"allow rank-blocked",bool(extra),"allow unknown + signs",relax,out[-1],flush=True)
    seen=set()
    for e in sorted(scores):
        key=tuple(e[5]),tuple(e[6])
        if key in seen:continue
        print("BEST",e,flush=True);seen.add(key)
        if len(seen)==4:break
    return scores
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,'search')
    subprocess.run([shutil.which('g++') or 'clang++','-x','c++','-std=c++17','-O3','-march=native','-o',exe,'-'],
                   input=src,text=True,check=True)
    ok=False
    for s in [1,0]:
        for e in [set(),rankblocked]:
            if run(exe,s,e,False):
                ok=True;break
        if ok:break
    if not ok:
        run(exe,1,set(),True)
        run(exe,1,rankblocked,True)
```
