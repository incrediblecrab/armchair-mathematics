```python
from itertools import combinations
from functools import lru_cache
from math import gcd, isqrt
from collections import Counter
import os, shutil, subprocess, tempfile

def norm(J):
    J = sorted(J)
    g = gcd(*(j-J[0] for j in J))
    return tuple((j-J[0])//g for j in J)

def rev(J):
    return tuple(J[-1]-j for j in J[::-1])

def canon(J):
    J = norm(J)
    return min(J, rev(J))

@lru_cache(None)
def sf(v):
    for k in range(2, isqrt(abs(v))+1):
        while v % (k*k) == 0:
            v //= k*k
    return v

def biquadratic(I):
    for T in combinations(I,3):
        x,y = set(I)-set(T)
        A,B = [{sf((z-a)*(z-b)) for a,b in combinations(T,2)} for z in (x,y)]
        if 1 in A or 1 in B or A & B:
            return False
    return True

seeds = [
    (0,1,2,6,10), (0,3,5,6,10), (0,2,4,5,11), (0,2,5,7,11),
    (0,1,5,8,11), (0,1,6,8,11), (0,1,2,7,12,15),
    (0,1,6,8,11,19,23), (0,1,3,11,17,22,23,30),
    (0,2,4,13,14,19,30,33,41), (0,2,7,14,17,24,37,40,43,48)]
named = {canon(J) for S in seeds for J in combinations(S,5)}
patterns = {canon((0,)+s) for s in combinations(range(1,19),4)}
biq = {I for I in patterns if biquadratic(I)}
allowed = (named & patterns) | biq

def sympoint(a,b):
    # Mazur: with full rational 2-torsion and a point of order 4
    # every torsion point has order dividing 8.  [4]P must not be 2-torsion.
    A,B=a*a,b*b
    from fractions import Fraction as F
    for h in (1,2,3,4):
        H=h*h
        for X in range(-B*H,min(2200,B*H+501)):
            if gcd(X,h)>1 or X in (0,-A*H,-B*H,a*b*H,-a*b*H):
                continue
            v=X*(X+A*H)*(X+B*H)
            if v<=0 or (Y:=isqrt(v))**2!=v: continue
            x,y=F(X,H),F(Y,h**3)
            for _ in range(2):
                if not y: break
                m=(3*x*x+2*(A+B)*x+A*B)/(2*y)
                z=m*m-A-B-2*x
                x,y=z,m*(x-z)-y
            else:
                if y: return (X,Y,h)

sym = {(0,a,c-a,c):sympoint(a,c-a) for c in range(3,57)
       for a in range(1,(c+1)//2) if gcd(a,c)==1}
qban = {I for I,P in sym.items() if P is None}
for a,b in combinations(range(1,8),2):
    if gcd(a,b)==1 and (a+b)**2<=56:
        I=(0,a*a,b*b,(a+b)**2)
        qban.update([I,rev(I)])
ban = set(qban)
for I in patterns-allowed:
    ban.update([I,rev(I)])
data = ''.join(str(len(I))+' '+' '.join(map(str,I))+'\n' for I in sorted(ban))

src = r'''
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <chrono>
#include <algorithm>
using W=uint64_t;
const int B=1<<19,F=B-1;
W E3[31000], E4[400000], one[57], full=(1ULL<<57)-1;
int C[58][6],pos[57],ord[57],sel[13];
unsigned char bad[B],cap[B];
int pc(W x){return __builtin_popcountll(x);}
W intervals[256]; int need[256],ni;
long long nodes;
bool strong,stop; int seconds_limit;
std::chrono::steady_clock::time_point start;
int bound(W v){
    return cap[v&F]+cap[(v>>19)&F]+cap[(v>>38)&F];
}
bool spans(W w){
    for(int i=0;i<ni;i++) if(pc(w&intervals[i])<need[i])return false;
    return true;
}
bool dfs(int k,W S,W V){
    ++nodes;
    if((nodes&262143)==0 && std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>seconds_limit){stop=true;return false;}
    if(k==13){
        if(strong && !spans(S))return false;
        printf("FOUND %llu\n",(unsigned long long)S);return true;
    }
    while(V){
        if(pc(V)<13-k || bound(V)<13-k || bound(V|S)<13)return false;
        if(strong){
            W all=V|S;
            // Each consecutive 51-term interval can contain at most 10.
            for(int t=0;t<=6;t++) if(pc(all & (full ^ (((1ULL<<51)-1)<<t)))<3)return false;
        }
        // Visit the available points in outside-in order.
        int l=__builtin_ctzll(V),r=63-__builtin_clzll(V);
        int p=pos[l]<pos[r]?l:r, n=pos[p];
        W bit=one[p];V^=bit;
        W no=0;
        for(int j=1;j<k;j++){
            int v=sel[j]; int t=C[v][2]+C[n][3];
            for(int i=0;i<j;i++)no|=E3[sel[i]+t];
            int u=C[v][3]+C[n][4];
            for(int h=1;h<j;h++){
                int f=C[sel[h]][2]+u;
                for(int i=0;i<h;i++)no|=E4[sel[i]+f];
            }
        }
        sel[k]=n;
        if(dfs(k+1,S|bit,V&~no))return true;
        if(stop)return false;
    }
    return false;
}
int main(){
    C[0][0]=1;
    for(int i=1;i<=57;i++){
        C[i][0]=1;
        for(int j=1;j<=5;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];
    }
    for(int n=0;n<57;n++){int p=(n%2)?56-n/2:n/2;pos[p]=n;ord[n]=p;one[p]=1ULL<<p;}
    int m,J[5];
    while(scanf("%d",&m)==1){
        for(int i=0;i<m;i++)scanf("%d",J+i);
        for(int d=1;d*J[m-1]<=56;d++)for(int t=0;t+d*J[m-1]<=56;t++){
            int v[5];W w=0;
            for(int i=0;i<m;i++){int p=t+d*J[i];v[i]=pos[p];w|=one[p];}
            if(w<B)bad[w]=1;
            std::sort(v,v+m);
            for(int h=0;h<m;h++){
                int z=0,j=1;
                for(int i=0;i<m;i++)if(i!=h)z+=C[v[i]][j++];
                (m==4?E3:E4)[z]|=one[ord[v[h]]];
            }
        }
    }
    for(int b=1;b<B;b*=2)for(int z=0;z<B;z+=2*b)for(int i=0;i<b;i++)bad[z+b+i]|=bad[z+i];
    for(int z=1;z<B;z++){
        if(!bad[z])cap[z]=pc(z);
        else for(int v=z;v;v&=v-1)cap[z]=std::max(cap[z],cap[z^(v&-v)]);
    }
    printf("max hits allowed by strict local test in 19: %d\n",cap[F]);
    const int L[]={15,22,26,35,40,51,52}, M[]={5,6,7,8,9,10,11};
    for(int i=0;i<7;i++)for(int t=0;t+L[i]<=57;t++){
        intervals[ni]=full ^ (((1ULL<<L[i])-1)<<t);need[ni++]=13-M[i];
    }
    for(int pass=0;pass<2;pass++){
        strong=pass==0;seconds_limit=strong?75:150;nodes=0;stop=false;
        start=std::chrono::steady_clock::now();
        sel[0]=0;
        bool found=dfs(1,1,full^1);
        printf("strict search table2=%d nodes=%lld result=%s\n",strong,nodes,found?"SAT":stop?"TIMEOUT":"UNSAT");
        fflush(stdout);
        if(found)break;
    }
}
'''
compiler=shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("No C++ compiler; use a different backend.")
else:
    with tempfile.TemporaryDirectory() as td:
        exe=os.path.join(td,"mask")
        cc=subprocess.run([compiler,"-x","c++","-std=c++17","-O3","-march=native","-o",exe,"-"],
                          input=src,text=True,capture_output=True)
        if cc.returncode: raise RuntimeError(cc.stderr)
        run=subprocess.run([exe],input=data,text=True,capture_output=True,timeout=240)
        print(run.stdout,run.stderr,flush=True)
        run.check_returncode()
    for line in run.stdout.splitlines():
        if line.startswith("FOUND "):
            w=int(line.split()[1])
            S=tuple(j for j in range(57) if w>>j&1)
            U=Counter(canon(J) for J in combinations(S,5) if norm(J)[-1]<=18)
            assert len(S)==13 and S[0]==0 and set(U)<=allowed
            assert not any(norm(J) in qban for J in combinations(S,4))
            print("MASK",hex(w),S)
            for I,n in sorted(U.items(),key=lambda z:(z[0][-1],z[0])):
                print("SHORT",I,n,"named" if I in named else "biquadratic")
            print("SYMMETRIC",[(J,sym[norm(J)]) for J in combinations(S,4) if norm(J)==rev(norm(J))])
```
