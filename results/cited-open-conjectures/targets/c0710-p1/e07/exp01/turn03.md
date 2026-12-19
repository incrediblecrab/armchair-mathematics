```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd,isqrt
from fractions import Fraction as F
import tempfile, subprocess, shutil, os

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
        while v%(k*k)==0: v//=k*k
    return v
def biq(I):
    for T in combinations(I,3):
        A,B=({sf((x-a)*(x-b)) for a,b in combinations(T,2)} for x in set(I)-set(T))
        if 1 in A or 1 in B or A&B: return False
    return True
exceptions=[(0,1,2,6,10),(0,3,5,6,10),(0,2,4,5,11),(0,2,5,7,11),(0,1,5,8,11),(0,1,6,8,11)]
seeds=exceptions+[(0,1,2,7,12,15),(0,1,6,8,11,19,23),(0,1,3,11,17,22,23,30),
                  (0,2,4,13,14,19,30,33,41),(0,2,7,14,17,24,37,40,43,48)]
named={canon(J) for S in seeds for J in combinations(S,5)}
P={canon((0,)+s) for s in combinations(range(1,19),4)}
B={I for I in P if biq(I)}
certain=(named&P)|B
E={canon(I) for I in exceptions}
hard={I for I in P if I[-1]<=11 and I not in E}
assert not hard&certain

def sympoint(a,b):
    A,B=a*a,b*b
    for h in (1,2,3,4):
        H=h*h
        for X in range(-B*H,min(2200,B*H+501)):
            if gcd(X,h)>1 or X in (0,-A*H,-B*H,a*b*H,-a*b*H): continue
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
sym={(0,a,c-a,c):sympoint(a,c-a) for c in range(3,57) for a in range(1,(c+1)//2) if gcd(a,c)==1}
qban={I for I,pt in sym.items() if not pt}
for a,b in combinations(range(1,8),2):
    if (a+b)**2<=56 and gcd(a,b)==1:
        I=(0,a*a,b*b,(a+b)**2); qban.update((I,rev(I)))
data=[]
for I in sorted(qban):
    data.append((4,*I))
for I in sorted(P-certain):
    for K in sorted({I,rev(I)}):
        data.append((5 if I in hard else 6,*K))
data=''.join(' '.join(map(str,row))+'\n' for row in data)

src=r'''
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <chrono>
using W=uint64_t;
const int B=1<<19,F=B-1;
W E3[31000], E4[400000],soft[400000],one[57],full=(1ULL<<57)-1;
int C[58][6],pos[57],ord[57],sel[13];
unsigned char bad[B],cap[B];
int pc(W x){return __builtin_popcountll(x);}
W intervals[256]; int need[256],ni;
long long nodes, found; bool stop,strong; int lim,budget;
std::chrono::steady_clock::time_point start;
int bound(W v){return cap[v&F]+cap[(v>>19)&F]+cap[(v>>38)&F];}
void dfs(int k,W S,W V,W warn,int left){
    ++nodes;
    if((nodes&262143)==0 && std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>lim){stop=true;return;}
    if(k==13){
        if(strong)for(int i=0;i<ni;i++) if(pc(S&intervals[i])<need[i])return;
        printf("M %llu\n",(unsigned long long)S);
        if(++found==120)stop=true;
        return;
    }
    if(!left)V&=~warn;
    while(V){
        if(pc(V)<13-k || bound(V)+left<13-k || bound(V|S)+budget<13)return;
        if(strong){
            W all=V|S;
            for(int t=0;t<=6;t++) if(pc(all & (full ^ (((1ULL<<51)-1)<<t)))<3)return;
        }
        int l=__builtin_ctzll(V),r=63-__builtin_clzll(V);
        int p=pos[l]<pos[r]?l:r,n=pos[p];
        W bit=one[p];V^=bit;int rem=left-!!(warn&bit);
        W no=0,Y=warn;
        for(int j=1;j<k;j++){
            int v=sel[j];int t=C[v][2]+C[n][3];
            for(int i=0;i<j;i++)no|=E3[sel[i]+t];
            int u=C[v][3]+C[n][4];
            for(int h=1;h<j;h++){
                int f=C[sel[h]][2]+u;
                for(int i=0;i<h;i++){int g=sel[i]+f;no|=E4[g];Y|=soft[g];}
            }
        }
        sel[k]=n;dfs(k+1,S|bit,V&~no,Y,rem);if(stop)return;
    }
}
int main(){
    C[0][0]=1;
    for(int i=1;i<=57;i++){
        C[i][0]=1;for(int j=1;j<=5;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];
    }
    for(int n=0;n<57;n++){int p=(n%2)?56-n/2:n/2;pos[p]=n;ord[n]=p;one[p]=1ULL<<p;}
    int typ,J[5];
    while(scanf("%d",&typ)==1){
        int m=std::min(5,typ);for(int i=0;i<m;i++)scanf("%d",J+i);
        for(int d=1;d*J[m-1]<=56;d++)for(int t=0;t+d*J[m-1]<=56;t++){
            int v[5];W w=0;
            for(int i=0;i<m;i++){int p=t+d*J[i];v[i]=pos[p];w|=one[p];}
            if(w<B)bad[w]=1;
            std::sort(v,v+m);
            for(int h=0;h<m;h++){
                int z=0,j=1;for(int i=0;i<m;i++)if(i!=h)z+=C[v[i]][j++];
                (typ==4?E3:typ==5?E4:soft)[z]|=one[ord[v[h]]];
            }
        }
    }
    for(int b=1;b<B;b*=2)for(int z=0;z<B;z+=2*b)for(int i=0;i<b;i++)bad[z+b+i]|=bad[z+i];
    for(int z=1;z<B;z++)if(!bad[z])cap[z]=pc(z);else for(int v=z;v;v&=v-1)cap[z]=std::max(cap[z],cap[z^(v&-v)]);
    const int L[]={15,22,26,35,40,51,52}, M[]={5,6,7,8,9,10,11};
    for(int i=0;i<7;i++)for(int t=0;t+L[i]<=57;t++){
        intervals[ni]=full ^ (((1ULL<<L[i])-1)<<t);need[ni++]=13-M[i];
    }
    for(int pass=0;pass<4;pass++){
        strong=!(pass%2);budget=1+pass/2;lim=strong?25:55;
        nodes=found=0;stop=false;start=std::chrono::steady_clock::now();
        sel[0]=0;dfs(1,1,full^1,0,budget);
        printf("DONE strong=%d budget=%d nodes=%lld found=%lld finished=%d\n",strong,budget,nodes,found,!stop);
        if(found && pass%2==1)break;
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,'search')
    subprocess.run([shutil.which('g++') or 'clang++','-x','c++','-std=c++17','-O3','-march=native','-o',exe,'-'],
                   input=src,text=True,check=True)
    out=subprocess.run([exe],input=data,text=True,capture_output=True,timeout=185,check=True).stdout
prev=set(); cases=[]; batch=[]
def grade(w):
    S=tuple(j for j in range(57) if w>>j&1)
    U=Counter(canon(J) for J in combinations(S,5) if norm(J)[-1]<=18)
    assert len(S)==13 and not U.keys()&hard and not any(norm(J) in qban for J in combinations(S,4))
    unk=tuple(sorted(U.keys()-certain))
    return len(unk),sum(U[I] for I in unk),len(U),S,unk
for s in out.splitlines():
    if s.startswith('M '):
        w=int(s.split()[1])
        if w not in prev: batch.append(grade(w));prev.add(w)
    else:
        print(s)
        for g in sorted(batch)[:4]: print("NEAREST",g)
        cases+=batch;batch=[]
if cases:
    _,_,_,S,unk=min(cases)
    U=Counter(canon(J) for J in combinations(S,5) if norm(J)[-1]<=18)
    for I,n in sorted(U.items()):print("SHORT",I,n,"named" if I in named else "biquadratic" if I in B else "status not explicit")
    print("SYMMETRIC",[(J,sym[norm(J)]) for J in combinations(S,4) if norm(J)==rev(norm(J))])
print("available exact elliptic tools:",[(s,shutil.which(s)) for s in ('gp','sage','magma','mwrank')])
```
