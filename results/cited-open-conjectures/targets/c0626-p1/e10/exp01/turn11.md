```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
import numpy as np

# If 14 disjoint differences have nonzero product in the top degree of
# F3[X1,...,X7]/(Xi^3), their binary endpoint sums cover the whole group:
# in the group algebra the product of the 14 differences of group elements
# is then a nonzero multiple of sum_g e_g. Pairing the last two terms gives
# a 15-zero. Compute the span obtainable from the doubled core alone.
# For the rank-seven simplex normalize its vertices to 0,e1,...,e7.
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
constexpr int Q=2187,B=7;
struct Row {std::array<uint64_t,B> a{},b{};};
int power3[7]={1,3,9,27,81,243,729},degree[Q],indexof[Q],dim[9],rankv[9];
long long tried[9]; int used[8],leftv[28],rightv[28];
Row basis[9][400];
bool pivot[9][400];
inline void plus(Row& x,const Row& y,bool minus){
    for(int j=0;j<B;j++){
        uint64_t a=x.a[j],b=x.b[j],c=minus?y.b[j]:y.a[j],d=minus?y.a[j]:y.b[j];
        uint64_t u=~(a|b),v=~(c|d);
        x.a[j]=(u&c)|(a&v)|(b&d); x.b[j]=(u&d)|(b&v)|(a&c);
    }
}
void record(int k,const std::vector<std::pair<int,int>>& p){
    ++tried[k];
    if(rankv[k]==dim[k])return;
    Row row;
    for(auto [m,c]:p){
        int i=indexof[m];(c==1?row.a:row.b)[i/64]|=1ULL<<(i%64);
    }
    for(int j=0;j<B;j++)while(row.a[j]|row.b[j]){
        int b=__builtin_ctzll(row.a[j]|row.b[j]),i=64*j+b;
        bool one=(row.a[j]>>b)&1;
        if(!pivot[k][i]){
            if(!one)std::swap(row.a,row.b);
            basis[k][i]=row;pivot[k][i]=true;++rankv[k];return;
        }
        plus(row,basis[k][i],one);
    }
}
void visit(int start,int k,const std::vector<std::pair<int,int>>& p){
    record(k,p);
    if(k==8)return;
    for(int h=start;h<28;h++){
        int a=leftv[h],b=rightv[h];
        if(used[a]>=2||used[b]>=2)continue;
        int work[Q]={};std::vector<int> touched;
        for(auto [m,c]:p){
            if(a && m/power3[a-1]%3<2){
                int z=m+power3[a-1]; if(!work[z])touched.push_back(z);work[z]+=c;
            }
            if(b && m/power3[b-1]%3<2){
                int z=m+power3[b-1]; if(!work[z])touched.push_back(z);work[z]+=3-c;
            }
        }
        std::vector<std::pair<int,int>> next;
        for(int z:touched)if(work[z]%3)next.push_back({z,work[z]%3});
        ++used[a];++used[b];visit(h,k+1,next);--used[a];--used[b];
    }
}
int main(){
    for(int x=0;x<Q;x++){
        int a=x;while(a){degree[x]+=a%3;a/=3;}
        if(degree[x]<=8)indexof[x]=dim[degree[x]]++;
    }
    int h=0;for(int a=0;a<8;a++)for(int b=a+1;b<8;b++){leftv[h]=a;rightv[h++]=b;}
    visit(0,0,{{0,1}});
    for(int k=0;k<=8;k++)printf("core edges %d graphs %lld rank %d of %d\n",k,tried[k],rankv[k],dim[k]);
    // Output basis rows as trits so a projected rank-six core can be
    // tested using only a few hundred substitutions, not all graphs.
    for(int k=6;k<=8;k++)for(int i=0;i<dim[k];i++)if(pivot[k][i]){
        printf("R%d ",k);
        for(int j=0;j<dim[k];j++)
            putchar('0'+((basis[k][i].a[j/64]>>(j%64))&1)+2*((basis[k][i].b[j/64]>>(j%64))&1));
        puts("");
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    path=Path(td)/"span.cpp"; exe=Path(td)/"span"
    path.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(path),"-o",str(exe)],check=True)
    lines=subprocess.check_output([str(exe)],text=True).splitlines()
for line in lines:
    if not line.startswith("R"): print(line,flush=True)

def rank3(A):
    A=A.copy()%3; r=0
    for j in range(A.shape[1]):
        p=np.flatnonzero(A[r:,j])
        if not len(p):continue
        i=r+p[0];A[[i,r]]=A[[r,i]]
        A[r]=A[r]*A[r,j]%3
        if r+1<len(A):A[r+1:]=(A[r+1:]-A[r+1:,j:j+1]*A[r])%3
        r+=1
        if r==len(A):break
    return r
pw=3**np.arange(7)
V=np.arange(2187)[:,None]//pw%3
for k in (6,7,8):
    S=np.flatnonzero(V.sum(1)==k)
    D=S[S<729]
    A=np.array([[int(c) for c in line.split()[1]] for line in lines if line.startswith("R%d "%k)],dtype=np.int16)
    pos={x:j for j,x in enumerate(D)}
    for e in (0,4,13,41,80,121,368):
        # Substitute X7 = coords(e) . (X1,...,X6).
        im=np.zeros((len(S),len(D)),dtype=np.int16)
        for i,s in enumerate(S):
            base=s%729
            for js in it.product(np.flatnonzero(V[e,:6]),repeat=s//729):
                a=V[base,:6].copy()
                for j in js:a[j]+=1
                if max(a)<=2:
                    im[i,pos[int(a@pw[:6])]]+=int(np.prod([V[e,j] for j in js],dtype=int))
        r=rank3((A@im)%3)
        print("extra",e,"core edges",k,"projected rank",r,"of",len(D),flush=True)
```
