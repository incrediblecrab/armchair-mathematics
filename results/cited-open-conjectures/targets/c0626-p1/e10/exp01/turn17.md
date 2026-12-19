```python
import itertools as it
import math
import shutil
import subprocess
import tempfile
from pathlib import Path
import numpy as np

# Rigorous lower bounds on restricted j-sumsets of an m-cap. Slice on
# the affine span of r points of an affine basis in dimension r. One
# fiber spans dimension r-1; the other two have unspecified dimension.
# Kneser's bound is applied separately to each quotient residue.
N = 14
caps = [1,2,4,9,81,243,729,2187]
exact = {(0,1): [1,1]}
anydim = {(0,0): [1], (0,1): [1,1]}
for r in range(1,8):
    for m in range(r+1,min(N,caps[r])+1):
        poss = []
        for a in range(r,min(caps[r-1],m-1)+1):
            if (r-1,a) not in exact: continue
            for b in range(m-a+1):
                c = m-a-b
                if b>c or max(b,c)>caps[r-1]: continue
                A,B,C=exact[r-1,a],anydim[r-1,b],anydim[r-1,c]
                row=np.zeros((m+1,3),dtype=int)
                for i,j,k in it.product(range(a+1),range(b+1),range(c+1)):
                    z=[A[i],B[j],C[k]]
                    v=min(h*(sum((t+h-1)//h for t in z)-2) for h in (3**i for i in range(r)))
                    pos=(i+j+k,(j+2*k)%3)
                    row[pos]=max(row[pos],v)
                poss.append(row.sum(1))
        if not poss: continue
        affine=[max(math.comb(r+1,t) for t in range(max(0,j-m+r+1),min(r+1,j)+1)) for j in range(m+1)]
        exact[r,m]=np.maximum(np.min(poss,axis=0),affine).tolist()
    for m in range(min(caps[r],N)+1):
        anydim[r,m]=[1] if m==0 else np.min([row for (d,n),row in exact.items() if d<=r and n==m],axis=0).tolist()
lb=np.zeros((15,15),dtype=int)
for m in range(15): lb[m,:m+1]=anydim[7,m]
print("cap restricted-sum lower bounds",[(m,lb[m,:m//2+1].tolist()) for m in range(7,15)],flush=True)

# For EVERY marked triple P (up to symmetry), let H_j be the possible
# sums of j further singletons, i.e. the holes of -Sigma_(15-j)(U²P).
# Every pair of remaining singletons has difference d satisfying
# |H_j intersect (H_j+d)| >= lower(9,j-1), by varying the other j-1.
# Hence the allowed difference Cayley graph must contain an 11-clique.
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
constexpr int Q=2187;
using Vec=std::vector<int>;
int ad[Q][Q],ng[Q],v[Q][8],full[Q],ord[Q],u[8],lb[15][15];
uint32_t eqm[Q],inv[Q];bool vertex[Q],pairban[Q],ub[Q];
uint8_t H[4][14][Q];int marked[3];long long triples,card,dirs,alive,limited,steps;
int bestD,first[3];long long hist[11];bool cutoff;
bool clique(Vec P,int k,const bool* D){
 if(k==0)return true;
 if((++steps)>15000){cutoff=true;return true;}
 while((int)P.size()>=k){
    int a=P.back();P.pop_back();Vec R;
    for(int b:P)if(D[ad[ng[a]][b]] && b!=ng[a])R.push_back(b);
    if(clique(R,k-1,D))return true;
 }return false;
}
void test(){
 ++triples;
 int m=11;bool D[Q];std::fill(D,D+Q,true);D[0]=false;
 std::array<Vec,4> layers;
 for(int k=0;k<4;k++){
    int j=5-k;auto& A=layers[k];
    for(int a=0;a<Q;a++)if(H[3][j][a])A.push_back(a);
    if((int)A.size()<lb[m][j])return;
 }
 ++card;
 for(int k=0;k<4;k++){
    int j=5-k;auto& A=layers[k];
    if(A.size()>500)continue;
    int ct[Q]={};
    for(int x:A){const int* row=ad[ng[x]];for(int y:A)ct[row[y]]++;}
    int n=0;for(int d=1;d<Q;d++){D[d]=D[d]&&(ct[d]>=lb[m-2][j-1]);n+=D[d];}
    if(n<m-1)return;
 }
 ++dirs;Vec R;for(int i=1;i<Q;i++)if(D[i])R.push_back(i);
 bestD=std::max(bestD,(int)R.size());
 steps=0;cutoff=false;
 if(R.size()>300||clique(R,m-1,D)){
    limited+=cutoff||R.size()>300;
    if(!alive)std::copy(marked,marked+3,first);
    ++alive;++hist[std::min(10,int(R.size())/30)];
 }
}
void grow(int n,int start,uint32_t equal,bool used){
 for(int i=start;i<Q;i++){
    int x=ord[i];
    if(!vertex[x]||(used&&ub[x])||(equal&inv[x])||!H[n][1][x])continue;
    bool ok=true;
    for(int j=0;j<n;j++){
        int y=ng[ad[x][marked[j]]];if(ub[y])ok=false;
        for(int k=0;k<j;k++)if(y==marked[k])ok=false;
    }
    if(!ok)continue;
    // Need only j=2..5 at depth 3; shallower levels also propagate
    // the singleton-extension test and the next required layer.
    int lo=n==2?2:1,hi=7-n;
    for(int j=lo;j<=hi;j++){
        auto a=H[n][j],b=H[n][j+1],c=H[n+1][j];
        const int* row=ad[x];
        for(int t=0;t<Q;t++)c[t]=a[t]&b[row[t]];
    }
    marked[n]=x;
    if(n==2)test();else grow(n+1,i+1,equal&eqm[x],used||ub[x]);
 }
}
int main(){
 for(auto& row:lb)for(int& x:row)if(scanf("%d",&x)!=1)return 2;
 for(int x=0;x<Q;x++){
    int t=x,s=0;for(int j=0;j<7;j++){v[x][j]=t%3;t/=3;s+=v[x][j];}
    v[x][7]=(22-s)%3;full[x]=x+Q*v[x][7];ord[x]=x;
    int h=0;for(int j=1;j<8;j++)for(int k=0;k<j;k++,h++){
        if(v[x][j]==v[x][k])eqm[x]|=1u<<h;
        if(v[x][j]>v[x][k])inv[x]|=1u<<h;
    }
 }
 std::sort(ord,ord+Q,[](int a,int b){return full[a]<full[b];});
 for(int x=0;x<Q;x++)for(int y=0;y<Q;y++){
    int s=0;for(int k=6;k>=0;k--)s=3*s+(v[x][k]+v[y][k])%3;ad[x][y]=s;
 }
 for(int x=0;x<Q;x++)ng[x]=ad[x][x];
 int p=1;for(int k=0;k<7;k++,p*=3)u[k]=p;u[7]=0;
 for(int x:u)ub[x]=true;
 std::fill(vertex,vertex+Q,true);
 for(int x:u)for(int y:u)if(x!=y)vertex[ng[ad[x][y]]]=false;
 for(int j=0;j<=8;j++)for(int s=0;s<Q;s++){
    int wt=0,total=0;
    for(int k=0;k<7;k++){int a=v[s][k];wt+=(3-a)%3;total+=a;}
    wt+=(30-j+total)%3;H[0][j][s]=(wt!=15-j);
 }
 grow(0,0,~0u,false);
 printf("canonical ordered triples %lld; layer cardinality %lld; swap directions %lld; 11-clique or unresolved %lld (budget skips %lld); max directions %d\n",
 triples,card,dirs,alive,limited,bestD);
 printf("direction bins of width 30, last >=300:");for(auto h:hist)printf(" %lld",h);
 printf("; first survivor %d %d %d\n",first[0],first[1],first[2]);
}
'''
with tempfile.TemporaryDirectory() as td:
    path=Path(td)/"trip.cpp";exe=Path(td)/"trip"
    path.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(path),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input=" ".join(map(str,lb.ravel())),text=True,check=True)
```
