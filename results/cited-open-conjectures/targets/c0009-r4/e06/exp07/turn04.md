```python
import itertools as it
import math
import os
import shutil
import subprocess
import tempfile
from functools import lru_cache

# The avoidance search is exhausted. Measure how close a full word in this
# same family gets, and independently certify the best word found.
source = r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <random>
using namespace std;
using W = array<int,32>;
bool red[8][8];
mt19937 rng(140332);
int pick(int n){return uniform_int_distribution<int>(0,n-1)(rng);}

pair<int,int> counts(const W& w){
    int L[2][33][33], R[2][33][33], e[32][32];
    for(int i=30;i>=0;--i){
        L[0][i][i]=0;
        for(int j=i+1;j<32;++j){
            int b=e[i][j]=red[w[i]][w[j]];
            L[0][i][j]=L[0][i][j-1]+b;
            R[0][i][j]=(i+1==j?0:R[0][i+1][j])+b;
        }
    }
    int t=0;
    for(int k=3;k<=14;++k){
        int u=t^1;
        for(int i=32-k;i>=0;--i){
            int row=0;
            for(int j=i+k-1;j<32;++j){
                int b=e[i][j];
                row+=b*R[t][i+1][j];
                L[u][i][j]=row;
                R[u][i][j]=(j==i+k-1?0:R[u][i+1][j])+b*L[t][i][j-1];
            }
        }
        t=u;
    }
    int a=0,b=0;
    for(int i=0;i<=18;++i)a+=L[t][i][31];
    for(int j=13;j<32;++j)b+=R[t][0][j];
    return {a,b};
}

int main(){
    for(int x=0;x<8;x++)for(int y=0;y<8;y++){
        int d=(x+8-y)%8;red[x][y]=(d!=1&&d!=4&&d!=7);
    }
    W grouped={0,0,0,1,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7};
    W best=grouped;
    const int base[21]={4,4,4,4,7,7,7,7,6,6,6,1,6,1,3,1,3,1,3,1,3};
    int bestsum=2000000000;
    for(int run=0;run<96 && bestsum>1;run++){
        W w=grouped;
        if(run%5==1)shuffle(w.begin(),w.end(),rng);
        else if(run%5==2){
            array<int,8> labels={0,1,2,3,4,5,6,7};
            shuffle(labels.begin(),labels.end(),rng);
            int i=0;for(int x:labels)for(int z:grouped)if(z==x)w[i++]=z;
        }else if(run%5==3){
            shuffle(w.begin(),w.end(),rng);int j=0;
            for(int &x:w)if(x!=0&&x!=2&&x!=5)x=base[j++];
        }else if(run>0)w=best;
        auto [p,q]=counts(w);
        int score=p+q;
        for(int step=0;step<12000;step++){
            W v=w; int i=pick(32),j=pick(32);
            if(i==j)continue;if(i>j)swap(i,j);
            switch(pick(7)){
                case 0: case 1: swap(v[i],v[j]);break;
                case 2: rotate(v.begin()+i,v.begin()+i+1,v.begin()+j+1);break;
                case 3: rotate(v.begin()+i,v.begin()+j,v.begin()+j+1);break;
                case 4: reverse(v.begin()+i,v.begin()+j+1);break;
                case 5: rotate(v.begin()+i,v.begin()+i+1+pick(j-i),v.begin()+j+1);break;
                default: {
                    int k=1+pick(min({5,j-i,32-j}));
                    swap_ranges(v.begin()+i,v.begin()+i+k,v.begin()+j);break;
                }
            }
            if(v==w)continue;
            auto [a,b]=counts(v);
            int s=a+b;
            if(s<bestsum){best=v;bestsum=s;if(s<=1)break;}
            double phase=double(step%4000)/4000.0;
            double temp=(run%3==0?0.36:run%3==1?0.19:0.11)*(1-phase)+0.002;
            if(s<=score || generate_canonical<double,30>(rng) <
                            exp((log1p(score)-log1p(s))/temp)){w=v;score=s;}
        }
    }
    for(int x:best)printf("%d",x);
    auto [a,b]=counts(best);printf(" %d %d\n",a,b);
}
'''
with tempfile.TemporaryDirectory() as td:
    cpp,exe = (os.path.join(td,s) for s in ("near.cpp","near"))
    with open(cpp,"w") as f:
        f.write(source)
    subprocess.run([shutil.which("c++"),"-std=c++17","-O3",cpp,"-o",exe],check=True)
    word,ci,cr = subprocess.check_output([exe],text=True,timeout=210).split()
w = tuple(map(int,word))
assert tuple(w.count(i) for i in range(8)) == (3,5,4,4,4,4,4,4)
def blue(i,j):
    return (w[i]-w[j])%8 in (1,4,7)
@lru_cache(None)
def cnt(i,j,k,h):
    if j-i+1<k or blue(i,j):
        return 0
    if k==2:
        return 1
    if h==0:
        return sum(cnt(t,j,k-1,1) for t in range(i+1,j))
    return sum(cnt(i,t,k-1,0) for t in range(i+1,j))
def both(k):
    return tuple(sum(cnt(i,j,k,h) for i,j in it.combinations(range(32),2))
                 for h in (0,1))
I,R = both(14)
C = sum(blue(i,j) and blue(i,k) and blue(j,k) for i,j,k in it.combinations(range(32),3))
assert (I,R,C)==(int(ci),int(cr),0)
print("full word",word,"exact (I,R,C)",(I,R,C),"13-path counts",both(13),flush=True)
for k in range(15,33):
    v=both(k)
    print("path order",k,"counts",v)
    if v==(0,0):
        break
for inner in (True,False):
    for row_first in (True,False):
        edges={(i,j) for i,j in it.combinations(range(32),2) if not blue(i,j)}
        deficits=[]
        for r in range(12):
            row=(r%2==0)==row_first
            lost={}
            for i,j in edges:
                key,partner=(i,j) if row else (j,i)
                choose_min=row==inner
                if key not in lost or (partner<lost[key] if choose_min else partner>lost[key]):
                    lost[key]=partner
            edges.difference_update(lost.items() if row else ((i,j) for j,i in lost.items()))
            deficits.append(31-r-len(lost))
        print("nearest" if inner else "farthest","row first" if row_first else "column first",
              "round deficits",deficits,"surviving red edges",len(edges))
```
