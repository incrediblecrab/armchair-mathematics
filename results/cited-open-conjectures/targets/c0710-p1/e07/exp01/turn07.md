```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd,isqrt
from fractions import Fraction
import tempfile,subprocess,shutil,os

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
def optcount(I):
    s=0
    for J in combinations(I,3):
        A,B=([sf((x-a)*(x-b)) for a,b in combinations(J,2)] for x in set(I)-set(J))
        s+=sum(a==1 or b==1 or a==b for a in A for b in B)
    return s
ex=[(0,1,2,6,10),(0,3,5,6,10),(0,2,4,5,11),(0,2,5,7,11),(0,1,5,8,11),(0,1,6,8,11)]
seeds=ex+[(0,1,2,7,12,15),(0,1,6,8,11,19,23),(0,1,3,11,17,22,23,30),
          (0,2,4,13,14,19,30,33,41),(0,2,7,14,17,24,37,40,43,48)]
named={canon(J) for S in seeds for J in combinations(S,5)}
P={canon((0,)+s) for s in combinations(range(1,19),4)}
opts={I:optcount(I) for I in P}
known_unresolved={I for I in P if I in named or not opts[I]}

def sympoint(a,b):
    A,B=a*a,b*b
    for h in (1,2,3,4):
        H=h*h
        for X in range(-B*H,min(2200,B*H+501)):
            if gcd(X,h)>1 or X in (0,-A*H,-B*H,a*b*H,-a*b*H): continue
            v=X*(X+A*H)*(X+B*H)
            if v<=0 or (Y:=isqrt(v))**2!=v:continue
            x,y=Fraction(X,H),Fraction(Y,h**3)
            for _ in range(2):
                if not y:break
                m=(3*x*x+2*(A+B)*x+A*B)/(2*y)
                z=m*m-A-B-2*x
                x,y=z,m*(x-z)-y
            else:
                if y:return (X,Y,h)
sym={(0,a,c-a,c):sympoint(a,c-a) for c in range(3,57) for a in range(1,(c+1)//2) if gcd(a,c)==1}
qban={J for J,pt in sym.items() if not pt}
for a,b in combinations(range(1,8),2):
    if (a+b)**2<=56 and gcd(a,b)==1:
        K=(0,a*a,b*b,(a+b)**2);qban.update((K,rev(K)))

src=r'''
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
#include <chrono>
using U=uint64_t;
const int B=1<<19,F=B-1;
U E3[31000], E4[400000],soft[400000],one[57],full=(1ULL<<57)-1,win[300],otherwise[300];
int C[58][5],pos[57],ord[57],sel[13],mx[300],ni,lim,quota,nodes,budget;
unsigned char bad[B],cap[B];
bool stop;
long long found;
std::chrono::steady_clock::time_point start;
int pc(U x){return __builtin_popcountll(x);}
int bound(U v){return cap[v&F]+cap[(v>>19)&F]+cap[(v>>38)&F];}
struct Counts{U a=0,b=0,c=0,d=0;
 void add(U u){U v=a&u;a^=u;u=b&v;b^=v;v=c&u;c^=u;d|=v;}
 int count(U x){return !!(a&x)+2*!!(b&x)+4*!!(c&x)+8*!!(d&x);}
 U over(int bgt){
  U w=0;if(!(bgt&1))w=a;
  w=(bgt&2)?(w&b):(w|b);
  w=(bgt&4)?(w&c):(w|c);return w|d;
 }
};
void dfs(int k,U S,U V,Counts ct,int left){
 ++nodes;
 if((nodes&131071)==0 && std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>lim){stop=true;return;}
 if(k==13){
   for(int j=0;j<ni;j++)if(pc(S&win[j])>mx[j])return;
   printf("M %llu %d\n",(unsigned long long)S,budget-left);if(++found==quota)stop=true;return;
 }
 V&=~ct.over(left);
 while(V){
   if(pc(V)<13-k || bound(V)+left<13-k || bound(V|S)+budget<13)return;
   U all=S|V;
   for(int j=0;j<6;j++)if(pc(all&otherwise[j])<2)return;
   for(int j=6;j<13;j++)if(pc(all&otherwise[j])<3)return;
   if(k>=4 && k<=10 && (k%2==0)){
     for(int j=13;j<ni;j++)if(pc(all&otherwise[j])<13-mx[j])return;
   }
   int p=__builtin_ctzll(V),r=63-__builtin_clzll(V);
   if(pos[r]<pos[p])p=r;
   int n=pos[p];U bit=one[p];V^=bit;int rem=left-ct.count(bit);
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
 budget=atoi(argv[1]);lim=atoi(argv[2]);quota=atoi(argv[3]);
 C[0][0]=1;
 for(int i=1;i<=57;i++){C[i][0]=1;for(int j=1;j<=4;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];}
 for(int n=0;n<57;n++){int p=(n%2)?56-n/2:n/2;pos[p]=n;ord[n]=p;one[p]=1ULL<<p;}
 int typ,J[5];
 while(scanf("%d",&typ)==1){
   int m=std::min(5,typ);for(int i=0;i<m;i++)if(scanf("%d",J+i)!=1)return 2;
   for(int d=1;d*J[m-1]<=56;d++)for(int t=0;t+d*J[m-1]<=56;t++){
     int v[5];U w=0;
     for(int i=0;i<m;i++){int p=t+d*J[i];v[i]=pos[p];w|=one[p];}
     if(w<B)bad[w]=1;
     std::sort(v,v+m);
     int z=0;for(int i=0;i<m-1;i++)z+=C[v[i]][i+1];
     (typ==6?soft:typ==4?E3:E4)[z]|=one[ord[v[m-1]]];
   }
 }
 for(int b=1;b<B;b*=2)for(int z=0;z<B;z+=2*b)for(int i=0;i<b;i++)bad[z+b+i]|=bad[z+i];
 for(int z=1;z<B;z++)if(!bad[z])cap[z]=pc(z);else for(int v=z;v;v&=v-1)cap[z]=std::max(cap[z],cap[z^(v&-v)]);
 const int L[]={52,51,40,35,26,22,15,12}, M[]={11,10,9,8,7,6,5,5};
 for(int i=0;i<8;i++)for(int t=0;t+L[i]<=57;t++){win[ni]=((1ULL<<L[i])-1)<<t;otherwise[ni]=full^win[ni];mx[ni++]=M[i];}
 start=std::chrono::steady_clock::now();sel[0]=0;dfs(1,1,full^1,Counts(),budget);
 printf("END %d %lld %s\n",nodes,found,stop?"limited":"exhaustive");
}
'''
lines=[(4,*I) for I in qban]
for I in P-known_unresolved:
    lines.extend((5 if I[-1]<=11 else 6,*J) for J in {I,rev(I)})
data=''.join(' '.join(map(str,row))+'\n' for row in sorted(lines))
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,'opt')
    subprocess.run([shutil.which('g++') or 'clang++','-x','c++','-std=c++17','-O3','-march=native','-o',exe,'-'],
                   input=src,text=True,check=True)
    for budget in (1,2,3,4,5,6,7):
        out=subprocess.run([exe,str(budget),'28','1000'],input=data,text=True,capture_output=True,check=True,timeout=34).stdout.splitlines()
        print("budget",budget,out[-1],flush=True)
        scores=[]
        for row in out[:-1]:
            _,w,c=row.split();w=int(w)
            S=tuple(j for j in range(57) if w>>j&1)
            assert all(norm(J) not in qban for J in combinations(S,4))
            U=Counter(canon(J) for J in combinations(S,5) if norm(J)[-1]<=18)
            X=sorted(U.keys()-known_unresolved)
            assert sum(U[I] for I in X)==int(c)
            scores.append((len(X),sum(opts[I] for I in X),len(U),S,[(I,U[I],opts[I]) for I in X],tuple(sorted(U.items()))))
        seen=set()
        for score in sorted(scores):
            key=tuple(i for i,_,_ in score[4])
            if key in seen:continue
            print("FRONT",score,flush=True);seen.add(key)
            if len(seen)==8:break
        if scores:break
```
