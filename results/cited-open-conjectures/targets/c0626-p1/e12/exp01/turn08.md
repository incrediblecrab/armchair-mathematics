```python
from itertools import product, permutations
from collections import Counter
import os, shutil, subprocess, tempfile
import numpy as np

# A stronger test of the same 105 matchings. Freeze some W choices and
# independently choose one of each of m disjoint pairs from the same
# singleton layer. For a layer-balanced split, all 2^m sums belong to H.
# Failure forces this entire translated Boolean cube into the G8 or G7
# holes. Determine exactly which independent-generator ranks are possible,
# without assuming anything about the orientation of the pairs in H.
P = np.array(list(product(range(3), repeat=6)), dtype=np.int16)
V = np.column_stack((P, -P.sum(axis=1)%3))
pw = 3**np.arange(5,-1,-1)
rep = np.minimum(np.arange(729), ((-P)%3)@pw)
lines = np.flatnonzero((rep==np.arange(729)) & (rep!=0))
lid = np.full(729,-1,dtype=np.int16)
lid[lines] = np.arange(364)
lid = lid[rep]
sym = np.stack([lid[(V[lines][:,p[:6]])@pw] for p in permutations(range(7))])
assert sym.shape==(5040,364)
assert all(sorted(row)==list(range(364)) for row in sym[::101])
add = ((P[:,None]+P[None,:])%3)@pw
neg = ((-P)%3)@pw
diff = lid[add[:,neg]]
mid = neg[add]
holes8 = (V==1).sum(axis=1)!=(V==2).sum(axis=1)
holes7 = (V==0).sum(axis=1)!=1+(V==2).sum(axis=1)
assert (holes8.sum(),holes7.sum())==(336,372)

src = r'''
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using S=short;
using Set=vector<S>;
const int N=729,L=364;
S line[L],sym[5040][L],addt[N][N],diff[N][N],mid[N][N],negv[N],hole[2][N];
template<class T> void get(T &x){if(fread(&x,1,sizeof(x),stdin)!=sizeof(x))exit(2);}
using B=bitset<N>;
struct Span{
    Set v{0}; B has;
    Span(){has[0]=1;}
    Span(const Span& a,int u):v(a.v),has(a.has){
        for(int x:a.v){
            int y=addt[x][u],z=addt[x][negv[u]];
            v.push_back(y);v.push_back(z);has[y]=has[z]=1;
        }
    }
};
using Buckets=array<Set,L>;
Buckets first_b[7],second_b[5];
void children(const Set& E,Buckets& buckets,int lo,const Span& span){
    for(auto& q:buckets)q.clear();
    for(unsigned i=0;i<E.size();i++)for(unsigned j=0;j<i;j++){
        int x=E[i],y=E[j],h=diff[x][y];
        if(h>=lo && !span.has[line[h]])buckets[h].push_back(mid[x][y]);
    }
}
// The next centers are exactly the midpoints of pairs of old centers
// having this direction. Each midpoint is listed once per direction.
bool extra(const Set& E,const Span& span,int level,int need,int lo,bool centered){
    if(!need)return !centered || find(E.begin(),E.end(),0)!=E.end();
    if(E.size()<(1u<<need))return false;
    auto& buckets=second_b[level];
    children(E,buckets,lo,span);
    for(int h=lo;h<L;h++)if(buckets[h].size()>=(1u<<(need-1))){
        if(need==1){
            if(!centered || find(buckets[h].begin(),buckets[h].end(),0)!=buckets[h].end())return true;
        }else if(extra(buckets[h],Span(span,line[h]),level+1,need-1,h+1,centered))return true;
    }
    return false;
}
unsigned long long nodes[7];
int largest[7],best[7][2],choice[7];
void dfs(const Set& E,const Span& span,int d,int lo,const Set& stab){
    nodes[d]++; largest[d]=max(largest[d],(int)E.size());
    if(d>=3){
        int upper=min(d,8-d);
        for(int t=upper;t>=0;t--){
            if(E.size()<(1u<<t))continue;
            for(int z=0;z<2;z++){
                if(best[d][z]>=t)continue;
                if(z && best[d][0]<t)continue;
                if(extra(E,Span(),0,t,0,z)){
                    best[d][z]=t;
                }
            }
        }
    }
    if(d==6 || E.size()<2)return;
    auto& buckets=first_b[d];
    children(E,buckets,lo,span);
    for(int h=lo;h<L;h++)if(!buckets[h].empty()){
        bool ok=true;Set next;
        for(int g:stab){
            int y=sym[g][h];
            if(y<h){ok=false;break;}
            if(y==h)next.push_back(g);
        }
        if(!ok)continue;
        choice[d]=h;
        dfs(buckets[h],Span(span,line[h]),d+1,h+1,next);
    }
}
int main(){
    get(line);get(sym);get(addt);get(diff);get(mid);get(negv);get(hole);
    Set stab(5040);iota(stab.begin(),stab.end(),0);
    for(int k=0;k<2;k++){
        fill(nodes,nodes+7,0);fill(largest,largest+7,0);
        for(auto& q:best)q[0]=q[1]=-1;
        Set E;for(int x=0;x<N;x++)if(hole[k][x])E.push_back(x);
        dfs(E,Span(),0,0,stab);
        printf("G%d holes. Columns: first independent rank, orbit-pruned bases with a translate, maximum number of centers, largest second independent rank (arbitrary center / center zero), capped at min(d,8-d).\n",8-k);
        for(int d=3;d<=6;d++)printf("%d %llu %d %d %d\n",d,nodes[d],largest[d],best[d][0],best[d][1]);
        fflush(stdout);
    }
}
'''
compiler = next(x for x in ("g++","clang++","c++") if shutil.which(x))
data = b"".join(np.ascontiguousarray(t,dtype=np.int16).tobytes()
                for t in (lines,sym,add,diff,mid,neg,np.stack((holes8,holes7))))
with tempfile.TemporaryDirectory() as td:
    exe = os.path.join(td,"cubes")
    subprocess.run([compiler,"-O3","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    try:
        subprocess.run([exe],input=data,check=True,timeout=265)
    except subprocess.TimeoutExpired:
        print("Time limit; only completed tables count.")
```
