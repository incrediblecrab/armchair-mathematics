```python
import itertools as it
import os
import shutil
import subprocess
import tempfile
from functools import lru_cache

# The exhaustive search ruled out maximum red path order 13. Test whether
# that exclusion is tight by looking for a full word of maximum order 14.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <random>
#include <utility>
using namespace std;
using W=array<int,32>;
using V=pair<int,int>;
bool red[8][8];
void add(V &a,V b){
    if(a.first<b.first)a=b;
    else if(a.first==b.first)a.second+=b.second;
}
V measure(const W &w){
    // row = maximum left-starting path with fixed i and smaller last extreme;
    // col[j] = maximum right-starting path with fixed j and larger first extreme.
    V col[32],best={1,32};
    fill(col,col+32,V{1,1});
    for(int i=30;i>=0;i--){
        V row={1,1};
        for(int j=i+1;j<32;j++)if(red[w[i]][w[j]]){
            V l={col[j].first+1,col[j].second},r={row.first+1,row.second};
            add(row,l);add(col[j],r);add(best,l);add(best,r);
        }
    }
    return best;
}
mt19937 gen(321403);
int pick(int n){return uniform_int_distribution<int>(0,n-1)(gen);}
const int mult[8]={3,5,4,4,4,4,4,4};
W best;
V recordval={100,0};
void record(const W &w,V v){if(v<recordval){recordval=v;best=w;}}
void move_word(W &w){
    int i=pick(32),j=pick(32);
    if(i>j)swap(i,j);
    if(i==j)return;
    switch(pick(7)){
        case 0:case 1: swap(w[i],w[j]);break;
        case 2:rotate(w.begin()+i,w.begin()+i+1,w.begin()+j+1);break;
        case 3:rotate(w.begin()+i,w.begin()+j,w.begin()+j+1);break;
        case 4:reverse(w.begin()+i,w.begin()+j+1);break;
        case 5:rotate(w.begin()+i,w.begin()+i+1+pick(j-i),w.begin()+j+1);break;
        default:{
            int k=1+pick(min({5,j-i,32-j}));
            swap_ranges(w.begin()+i,w.begin()+i+k,w.begin()+j);
        }
    }
}
int main(){
    for(int x=0;x<8;x++)for(int y=0;y<8;y++){
        int d=(x+8-y)%8;red[x][y]=(d!=1&&d!=4&&d!=7);
    }
    W seed;
    const char *s="36360606011313114274545475257272";
    for(int i=0;i<32;i++)seed[i]=s[i]-'0';
    V initial=measure(seed);
    if(initial!=V{15,9})return 2;
    record(seed,initial);
    array<int,8> order={0,1,2,3,4,5,6,7};
    V blocks={100,0};int nblocks=0;
    do{
        W w;int k=0;
        for(int x:order)for(int m=0;m<mult[x];m++)w[k++]=x;
        V v=measure(w);record(w,v);blocks=min(blocks,v);++nblocks;
    }while(next_permutation(order.begin(),order.end()));
    printf("block_orders %d lex_best_length_count %d %d\n",nblocks,blocks.first,blocks.second);
    auto end=chrono::steady_clock::now()+chrono::seconds(150);
    long long tested=0;
    for(int run=0;recordval.first>14 && chrono::steady_clock::now()<end;run++){
        W w=best;
        if(run%6==1)shuffle(w.begin(),w.end(),gen);
        if(run%6==2)w=seed;
        if(run%6==3)for(int k=0;k<8;k++)move_word(w);
        double weight=2.0+0.65*(run%9);
        auto energy=[&](V v){return weight*v.first+log(double(v.second));};
        double e=energy(measure(w));
        for(int t=0;t<9000 && recordval.first>14;t++){
            W v=w;move_word(v);
            if(pick(12)==0)move_word(v);
            if(v==w)continue;
            V result=measure(v);++tested;record(v,result);
            double f=energy(result);
            double temp=0.015+(0.10+0.18*(run%5))*(1-double(t)/9000);
            if(f<=e || generate_canonical<double,30>(gen)<exp((e-f)/temp)){w=v;e=f;}
        }
    }
    printf("evaluations %lld\n",tested);
    for(int x:best)printf("%d",x);
    printf(" %d %d\n",recordval.first,recordval.second);
}
'''
with tempfile.TemporaryDirectory() as td:
    cpp,exe = (os.path.join(td,x) for x in ("tight.cpp","tight"))
    with open(cpp,"w") as f:
        f.write(src)
    subprocess.run([shutil.which("c++"),"-O3","-std=c++17",cpp,"-o",exe],check=True)
    lines = subprocess.check_output([exe],text=True,timeout=170).splitlines()
print(*lines,sep="\n")
word,order,num = lines[-1].split()
w = tuple(map(int,word))
assert tuple(w.count(x) for x in range(8))==(3,5,4,4,4,4,4,4)
def blue(i,j):
    return (w[i]-w[j])%8 in (1,4,7)
@lru_cache(None)
def path(i,j,k,h):
    if j-i+1<k or blue(i,j):
        return 0
    if k==2:
        return 1
    if h==0:
        return sum(path(t,j,k-1,1) for t in range(i+1,j))
    return sum(path(i,t,k-1,0) for t in range(i+1,j))
def counts(k):
    return tuple(sum(path(i,j,k,h) for i,j in it.combinations(range(32),2)) for h in (0,1))
tri = sum(blue(i,j) and blue(i,k) and blue(j,k) for i,j,k in it.combinations(range(32),3))
assert tri==0 and sum(counts(int(order)))==int(num) and counts(int(order)+1)==(0,0)
print("independent exact certificate (I,R,C)", (*counts(14),tri),
      "order 15",counts(15),"order 16",counts(16))
```
