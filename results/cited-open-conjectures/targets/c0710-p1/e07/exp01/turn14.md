```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter
from math import gcd,isqrt
import os,subprocess,tempfile,shutil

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
def optcount(I):
    n=0
    for J in combinations(I,3):
        A,B=([sf((x-a)*(x-b)) for a,b in combinations(J,2)] for x in set(I)-set(J))
        n+=sum(a==1 or b==1 or a==b for a in A for b in B)
    return n
seeds=[(0,1,2,6,10),(0,3,5,6,10),(0,2,4,5,11),(0,2,5,7,11),(0,1,5,8,11),(0,1,6,8,11),
       (0,1,2,7,12,15),(0,1,6,8,11,19,23),(0,1,3,11,17,22,23,30),
       (0,2,4,13,14,19,30,33,41),(0,2,7,14,17,24,37,40,43,48)]
named={canon(J) for S in seeds for J in combinations(S,5)}
ranktext="""1 2 11 15;1 3 6 13;1 3 7 18;1 6 11 13;1 10 12 15;1 12 15 18;1 13 15 18;
2 3 10 14;2 4 12 17;2 4 14 17;3 6 11 18;3 6 13 18;3 7 8 13;3 9 10 14;4 5 11 17;4 6 11 18;5 6 7 17;5 6 10 17;
1 2 7 13;1 5 6 18;1 5 12 13;1 5 12 15;1 6 17 18;2 3 7 17;2 3 9 15;2 4 5 17;2 4 11 15;2 6 13 15;2 9 11 15;
3 5 10 17;3 6 10 17;3 7 14 18;4 7 14 18;5 6 12 17;5 10 11 17;1 3 5 13;1 3 8 13;2 4 12 15;2 6 9 15;3 7 8 14;3 7 11 15;
1 2 7 14;1 3 14 15;1 5 14 15;2 5 10 17;2 9 10 15;3 5 7 14;1 2 12 13;1 2 15 18;1 3 11 15;
2 3 7 15;2 4 5 12;2 8 11 15;1 5 7 15;5 6 10 18;1 8 13 16;
1 3 7 13;1 6 11 14;1 10 12 14;3 10 11 16;3 7 9 14;1 2 7 12;1 2 7 15;1 5 6 13;3 6 11 14;3 4 5 14;2 4 11 18"""
rankblocked={(0,*map(int,line.split())) for line in ranktext.split(';')}
P={canon((0,)+s) for s in combinations(range(1,19),4)}
opts={I:optcount(I) for I in P}
free={I for I in P if I in named or not opts[I]}
def double(P,A,B):
    if P is None or not P[1]:return None
    x,y=P;k=(3*x*x+2*(A+B)*x+A*B)/(2*y)
    z=k*k-A-B-2*x
    return z,k*(x-z)-y
def pospoint(I,ex):
    _,a,b,c=I
    if ex:A,B=a*(c-b),b*(c-a)
    else:A,B=a*a,b*b
    for h in (1,2,3,4,5,6,7,8):
        H=h*h
        for X in range(max(-B*H,-40000), min(8000,B*H+1400)+1):
            if gcd(X,h)>1:continue
            u=X*(X+A*H)*(X+B*H)
            if u<=0 or (Y:=isqrt(u))**2!=u:continue
            x,y=F(X,H),F(Y,h**3)
            T=double((x,y),A,B)
            if T is None:continue
            W=double(T,A,B)
            if W is None:continue
            if ex:
                # The exceptional family has rational torsion Z/2 x Z/6.
                # A non-2-torsion point with [4]P != +/-[2]P has order not dividing 6.
                if W[0]==T[0]:continue
            elif not W[1]:continue
            return X,Y,h
sym={(0,a,c-a,c) for c in range(3,57) for a in range(1,(c+1)//2) if gcd(a,c)==1}
exc=set()
for a,b in combinations(range(1,8),2):
    if (a+b)**2<=56 and gcd(a,b)==1:
        I=(0,a*a,b*b,(a+b)**2);exc.update((I,rev(I)))
pts={I:pospoint(I,False) for I in sym}
ep={I:pospoint(I,True) for I in exc}
qban={J for J in sym if not pts[J]}|{J for J in exc if not ep[J]}
print("quartets with verified positive-rank points, symmetric and exceptional",
      sum(bool(t) for t in pts.values()),sum(bool(t) for t in ep.values()),flush=True)
print("new exceptional witnesses",[(I,w) for I,w in sorted(ep.items()) if w],flush=True)

src=r'''
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
#include <chrono>
using U=uint64_t;
const int B=1<<19,F=B-1;
U E3[31000], E4[400000],soft[400000],full=(1ULL<<57)-1,win[300],outside[300];
int C[58][5],pos[57],ord[57],sel[13],mx[300],ni,lim,quota,budget,strong;
unsigned char bad[B],cap[B];bool stop;long long nodes,found;
std::chrono::steady_clock::time_point start;
int pc(U x){return __builtin_popcountll(x);}
int bound(U v){return cap[v&F]+cap[(v>>19)&F]+cap[(v>>38)&F];}
struct Counts{U a=0,b=0,c=0,d=0;
 void add(U u){U v=a&u;a^=u;u=b&v;b^=v;v=c&u;c^=u;d|=v;}
 int count(U x){return !!(a&x)+2*!!(b&x)+4*!!(c&x)+8*!!(d&x);}
 U over(int z){U w=(z&1)?0:a;w=(z&2)?(w&b):(w|b);w=(z&4)?(w&c):(w|c);return w|d;}
};
void dfs(int k,U S,U V,Counts ct,int left){
 ++nodes;
 if((nodes&131071)==0 && std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>lim){stop=true;return;}
 if(k==13){
   if(strong)for(int j=0;j<ni;j++)if(pc(S&win[j])>mx[j])return;
   printf("M %llu %d\n",(unsigned long long)S,budget-left);if(++found==quota)stop=true;return;
 }
 V&=~ct.over(left);
 while(V){
   if(pc(V)<13-k || bound(V)+left<13-k || bound(V|S)+budget<13)return;
   if(strong){
     U all=S|V;
     for(int j=0;j<13;j++)if(pc(all&outside[j])<13-mx[j])return;
     if(k>=4 && k<=10 && (k%2==0))
       for(int j=13;j<ni;j++)if(pc(all&outside[j])<13-mx[j])return;
   }
   int p=__builtin_ctzll(V),r=63-__builtin_clzll(V);if(pos[r]<pos[p])p=r;
   int n=pos[p];U bit=1ULL<<p;V^=bit;int rem=left-ct.count(bit);
   U no=0; Counts next=ct;
   for(int j=1;j<k;j++){
     int v=sel[j];int t=C[v][2]+C[n][3];
     for(int i=0;i<j;i++)no|=E3[sel[i]+t];
     int u=C[v][3]+C[n][4];
     for(int h=1;h<j;h++){
       int f=C[sel[h]][2]+u;
       for(int i=0;i<h;i++){int g=sel[i]+f;no|=E4[g];if(soft[g]&V)next.add(soft[g]);}
     }
   }
   sel[k]=n;dfs(k+1,S|bit,V&~no,next,rem);if(stop)return;
 }
}
int main(int argc,char**argv){
 strong=atoi(argv[1]);budget=atoi(argv[2]);lim=atoi(argv[3]);quota=atoi(argv[4]);
 C[0][0]=1;
 for(int i=1;i<=57;i++){C[i][0]=1;for(int j=1;j<=4;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];}
 for(int n=0;n<57;n++){int p=(n%2)?56-n/2:n/2;pos[p]=n;ord[n]=p;}
 int typ,J[5];
 while(scanf("%d",&typ)==1){
   int m=std::min(5,typ);for(int i=0;i<m;i++)if(scanf("%d",J+i)!=1)return 2;
   for(int d=1;d*J[m-1]<=56;d++)for(int t=0;t+d*J[m-1]<=56;t++){
     int v[5];U w=0;
     for(int i=0;i<m;i++){int p=t+d*J[i];v[i]=pos[p];w|=1ULL<<p;}
     if(w<B)bad[w]=1;
     std::sort(v,v+m);
     int z=0;for(int i=0;i<m-1;i++)z+=C[v[i]][i+1];
     (typ==6?soft:typ==4?E3:E4)[z]|=1ULL<<ord[v[m-1]];
   }
 }
 for(int b=1;b<B;b*=2)for(int z=0;z<B;z+=2*b)for(int i=0;i<b;i++)bad[z+b+i]|=bad[z+i];
 for(int z=1;z<B;z++)if(!bad[z])cap[z]=pc(z);else for(int v=z;v;v&=v-1)cap[z]=std::max(cap[z],cap[z^(v&-v)]);
 const int len[]={52,51,40,35,26,22,15,12}, M[]={11,10,9,8,7,6,5,5};
 for(int i=0;i<8;i++)for(int t=0;t+len[i]<=57;t++){win[ni]=((1ULL<<len[i])-1)<<t;outside[ni]=full^win[ni];mx[ni++]=M[i];}
 start=std::chrono::steady_clock::now();sel[0]=0;dfs(1,1,full^1,Counts(),budget);
 printf("END %lld %lld %s\n",nodes,found,stop?"limited":"exhaustive");
}
'''
def run(exe,strong,bgt,allow):
    data=[(4,*I) for I in qban]
    for I in P-allow:
        typ=5 if I[-1]<=11 else 6
        data.extend((typ,*J) for J in {I,rev(I)})
    out=subprocess.run([exe,str(strong),str(bgt),'23','200'],
                       input=''.join(' '.join(map(str,row))+'\n' for row in sorted(data)),
                       text=True,capture_output=True,check=True,timeout=30).stdout.splitlines()
    scores=[]
    for row in out[:-1]:
        _,w,c=row.split();w=int(w)
        S=tuple(j for j in range(57) if w>>j&1)
        assert not {norm(J) for J in combinations(S,4)}&qban
        U=Counter(canon(J) for J in combinations(S,5) if norm(J)[-1]<=18)
        non=sorted(U.keys()-allow); rank=sorted((U.keys()&allow)-free)
        assert sum(U[I] for I in non)==int(c)
        scores.append((len(non),sum(opts[I] for I in non),len(rank),len(U),S,non,rank,sorted(U.items())))
    print("search",strong,bgt,len(allow),out[-1],flush=True)
    seen=set()
    for g in sorted(scores):
        key=tuple(g[5]),tuple(g[6])
        if key in seen:continue
        print("BEST",g,flush=True);seen.add(key)
        if len(seen)==6:break
    return scores
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,'opt')
    subprocess.run([shutil.which('g++') or 'clang++','-x','c++','-std=c++17','-O3','-march=native','-o',exe,'-'],
                   input=src,text=True,check=True)
    for strong,b,allow in [(1,0,free),(1,0,free|rankblocked),(1,1,free|rankblocked),
                           (0,0,free|rankblocked),(0,1,free|rankblocked),(1,2,free|rankblocked)]:
        Q=run(exe,strong,b,allow)
        if Q and (strong or b==0):break
```
