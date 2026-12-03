```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd,isqrt
from fractions import Fraction
import subprocess, tempfile, shutil, os

def norm(J):
    m=min(J); g=gcd(*(j-m for j in J))
    return tuple(sorted((j-m)//g for j in J))
def rev(I): return tuple(I[-1]-j for j in I[::-1])
def canon(J):
    I=norm(J)
    return min(I,rev(I))
@lru_cache(None)
def sf(v):
    for k in range(2,isqrt(abs(v))+1):
        while v%(k*k)==0: v//=k*k
    return v
def optcount(I):
    n=0
    for J in combinations(I,3):
        A,B=([sf((x-a)*(x-b)) for a,b in combinations(J,2)] for x in set(I)-set(J))
        n+=sum(a==1 or b==1 or a==b for a in A for b in B)
    return n

ex=[(0,1,2,6,10),(0,3,5,6,10),(0,2,4,5,11),(0,2,5,7,11),(0,1,5,8,11),(0,1,6,8,11)]
seeds=ex+[(0,1,2,7,12,15),(0,1,6,8,11,19,23),(0,1,3,11,17,22,23,30),
          (0,2,4,13,14,19,30,33,41),(0,2,7,14,17,24,37,40,43,48)]
named={canon(J) for S in seeds for J in combinations(S,5)}
P={canon((0,)+s) for s in combinations(range(1,19),4)}
opts={I:optcount(I) for I in P}
cost={I:(0 if I in named else 999 if I[-1]<=11 else opts[I]) for I in P}

def pt(a,b):
    A,B=a*a,b*b
    for h in (1,2,3,4):
        H=h*h
        for X in range(-B*H,min(2200,B*H+501)):
            if gcd(X,h)>1 or X in (0,-A*H,-B*H,a*b*H,-a*b*H): continue
            v=X*(X+A*H)*(X+B*H)
            if v<=0 or (Y:=isqrt(v))**2!=v: continue
            x,y=Fraction(X,H),Fraction(Y,h**3)
            for _ in range(2):
                if not y: break
                m=(3*x*x+2*(A+B)*x+A*B)/(2*y)
                z=m*m-A-B-2*x
                x,y=z,m*(x-z)-y
            else:
                if y: return (X,Y,h)
sym={(0,a,c-a,c):pt(a,c-a) for c in range(3,57) for a in range(1,(c+1)//2) if gcd(a,c)==1}
qban={J for J,P0 in sym.items() if not P0}
for a,b in combinations(range(1,8),2):
    if (a+b)**2<=56 and gcd(a,b)==1:
        K=(0,a*a,b*b,(a+b)**2); qban.update((K,rev(K)))
prop5={(0,1,2,3),(0,1,3,4),(0,1,4,5),(0,2,3,5),(0,1,5,6)}
assert prop5<=qban
src=r'''
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
#include <chrono>
using W=uint64_t;
const int B=1<<19,F=B-1;
W E3[31000], E4[400000],one[57],full=(1ULL<<57)-1,win[256];
int C[58][6],pos[57],ord[57],sel[13],mx[256],ni,limit,many;
unsigned char bad[B],cap[B];
long long nodes,found;
bool stop,strong;
std::chrono::steady_clock::time_point start;
int pc(W x){return __builtin_popcountll(x);}
int bound(W v){return cap[v&F]+cap[(v>>19)&F]+cap[(v>>38)&F];}
void dfs(int k,W S,W V){
    ++nodes;
    if((nodes&131071)==0 && std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>limit){stop=true;return;}
    if(k==13){
        if(strong)for(int j=0;j<ni;j++)if(pc(S&win[j])>mx[j])return;
        printf("M %llu\n",(unsigned long long)S);
        if(++found==many)stop=true;
        return;
    }
    while(V){
        if(pc(V)<13-k || bound(V)<13-k || bound(V|S)<13)return;
        if(strong){
            W all=S|V;
            for(int t=0;t<=6;t++) if(pc(all & (full ^ (((1ULL<<51)-1)<<t)))<3)return;
        }
        int p=__builtin_ctzll(V),r=63-__builtin_clzll(V);
        if(pos[r]<pos[p])p=r;
        int n=pos[p];W bit=one[p];V^=bit;W no=0;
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
    strong=atoi(argv[1]);limit=atoi(argv[2]);many=atoi(argv[3]);
    C[0][0]=1;
    for(int i=1;i<=57;i++){
        C[i][0]=1;for(int j=1;j<=5;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];
    }
    for(int n=0;n<57;n++){int p=(n%2)?56-n/2:n/2;pos[p]=n;ord[n]=p;one[p]=1ULL<<p;}
    int m,J[5];
    while(scanf("%d",&m)==1){
        for(int i=0;i<m;i++)if(scanf("%d",J+i)!=1)return 2;
        for(int d=1;d*J[m-1]<=56;d++)for(int t=0;t+d*J[m-1]<=56;t++){
            int v[5];W w=0;
            for(int i=0;i<m;i++){int p=t+d*J[i];v[i]=pos[p];w|=one[p];}
            if(w<B)bad[w]=1;
            std::sort(v,v+m);
            for(int h=0;h<m;h++){
                int z=0,j=1;for(int i=0;i<m;i++)if(i!=h)z+=C[v[i]][j++];
                (m==4?E3:E4)[z]|=one[ord[v[h]]];
            }
        }
    }
    for(int b=1;b<B;b*=2)for(int z=0;z<B;z+=2*b)for(int i=0;i<b;i++)bad[z+b+i]|=bad[z+i];
    for(int z=1;z<B;z++)if(!bad[z])cap[z]=pc(z);else for(int v=z;v;v&=v-1)cap[z]=std::max(cap[z],cap[z^(v&-v)]);
    const int L[]={15,22,26,35,40,51,52}, M[]={5,6,7,8,9,10,11};
    for(int i=0;i<7;i++)for(int t=0;t+L[i]<=57;t++){win[ni]=((1ULL<<L[i])-1)<<t;mx[ni++]=M[i];}
    start=std::chrono::steady_clock::now();sel[0]=0;dfs(1,1,full^1);
    printf("END %lld %lld %s\n",nodes,found,stop?"limited":"exhaustive");
}
'''
def grade(S):
    U=Counter(canon(J) for J in combinations(S,5) if norm(J)[-1]<=18)
    Q=sorted({norm(J) for J in combinations(S,4) if norm(J) in qban})
    unknown=sorted(I for I in U if cost[I])
    return len(Q),len(unknown),sum(cost[I] for I in unknown),len(U),S,Q,[(I,U[I],cost[I]) for I in unknown]
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,'opt')
    subprocess.run([shutil.which('g++') or 'clang++','-x','c++','-std=c++17','-O3','-march=native','-o',exe,'-'],
                   input=src,text=True,check=True)
    for strong,strict,threshold in [(1,False,0),(0,False,0),(1,True,1),(1,True,2),
                                    (1,True,3),(1,True,4),(1,True,5),(1,True,8),(1,True,98)]:
        holes=qban if strict else prop5
        K=set(holes)
        for I,c in cost.items():
            if c>threshold:K.update((I,rev(I)))
        data=''.join(' '.join(map(str,(len(J),*J)))+'\n' for J in sorted(K))
        out=subprocess.run([exe,str(strong),'17','220'],input=data,text=True,capture_output=True,check=True,timeout=22).stdout.splitlines()
        G=[]
        for row in out[:-1]:
            w=int(row.split()[1]); S=tuple(j for j in range(57) if w>>j&1)
            G.append(grade(S))
        print("table2",strong,"rigorous positive-rank quartets required",strict,"max field options",threshold,out[-1],flush=True)
        for g in sorted(G)[:2]:print("BEST",g,flush=True)
        if G and strong and strict:
            S=min(G)[4]
            print("ALL SHORT",[(I,n,"named" if I in named else opts[I]) for I,n in sorted(Counter(canon(J) for J in combinations(S,5) if norm(J)[-1]<=18).items())])
            break
```
