```python
from itertools import combinations, product, permutations
from collections import Counter
import numpy as np

# Center at (1,...,1). The centered doubles are e_i-1 and sum W=0.
# With the unmatched double split 1:1, the 105 tests accept precisely
# when an eight-subset sum of W lies in one of their difference spaces.
# All difference spaces lie in H={sum x_i=0}, represented by its first
# six coordinates. Test whether any affine 3-flat in H is enough.

def pairs(ids):
    if not ids:
        yield ()
    else:
        for i in range(1,len(ids)):
            for p in pairs(ids[1:i]+ids[i+1:]):
                yield ((ids[0],ids[i]),)+p

D = np.eye(7,dtype=np.int16)[:,:6]
M = np.array([[D[i]-D[j] for i,j in p] for u in range(7)
              for p in pairs([i for i in range(7) if i!=u])],dtype=np.int16)
assert M.shape==(105,3,6)

def quotients():
    for piv in combinations(range(6),3):
        slots=[(i,j) for i in range(3) for j in range(piv[i]+1,6) if j not in piv]
        for vals in product(range(3),repeat=len(slots)):
            A=np.zeros((3,6),dtype=np.int16)
            A[np.arange(3),piv]=1
            for (i,j),v in zip(slots,vals): A[i,j]=v
            yield A

hist=Counter()
Q=np.array(list(quotients()))
for chunk in np.array_split(Q,50):
    v=(M[None,:,:,:]@chunk.transpose(0,2,1)[:,None,:,:])%3
    a,b,c=v[:,:,0,:],v[:,:,1,:],v[:,:,2,:]
    det=np.sum(a*np.cross(b,c),axis=2)%3
    hist.update(map(int,(det!=0).sum(axis=1)))
print("All 3-dimensional directions in H:",len(Q),
      "number of transverse matchings: frequency",sorted(hist.items()),flush=True)
assert 0 not in hist

# Compute a sufficient, orientation-independent certificate: a cap inside
# an affine 3- or 4-flat whose middle restricted sumsets fill the flat.
# Use native 128-bit bitsets for the exact search if a compiler is present.
import tempfile, subprocess, shutil, os
compiler=next((x for x in ("g++","clang++","c++") if shutil.which(x)),None)
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using B=__uint128_t;
int dim,N,P[6],vecs[81][4],negadd[81][81],sel[17],lim;
B full,maskd[4][3],ban[17],dp[17][10];
vector<array<unsigned char,81>> sym;
unsigned long long nodes[17],partial[17][10];
int minlayer[17][10],ex[17][10][16];
inline B bit(int x){return B(1)<<x;}
inline int pop(B z){return __builtin_popcountll((uint64_t)z)+__builtin_popcountll((uint64_t)(z>>64));}
inline int first(B z){return (uint64_t)z?__builtin_ctzll((uint64_t)z):64+__builtin_ctzll((uint64_t)(z>>64));}
inline B shift(B b,int x){
    for(int j=0;j<dim;j++){
        int d=vecs[x][j],s=P[j];
        if(d==1){B q=b&maskd[j][2];b=((b^q)<<s)|(q>>(2*s));}
        if(d==2){B q=b&maskd[j][0];b=((b^q)>>s)|(q<<(2*s));}
    }
    return b;
}
void add(int n,int x){
    sel[n]=x;
    B bad=ban[n]|bit(x);
    for(int i=0;i<n;i++) bad|=bit(negadd[x][sel[i]]);
    ban[n+1]=bad;
    dp[n+1][0]=1;
    for(int j=1;j<=min(n+1,8);j++)
        dp[n+1][j]=dp[n][j]|shift(dp[n][j-1],x);
}
void dfs(int n,int lo,const vector<int>& stab){
    nodes[n]++;
    bool done=n>=8;
    for(int j=4;j<=n/2;j++){
        int s=pop(dp[n][j]);
        if(s<N){
            done=false; partial[n][j]++;
            if(s<minlayer[n][j]){
                minlayer[n][j]=s;
                copy(sel,sel+n,ex[n][j]);
            }
        }
    }
    // Complementation covers j>n/2. Once every layer [4,n-4] is
    // full, the same is true on all extensions (use or omit new term).
    if(done || n==lim) return;
    B poss=full&~ban[n]&~(bit(lo)-1);
    while(poss){
        int x=first(poss);poss^=bit(x);
        vector<int> next;
        if(n<dim+4){
            bool ok=true;
            for(int z:stab){
                int y=sym[z][x];
                if(y<x){ok=false;break;}
                if(y==x)next.push_back(z);
            }
            if(!ok)continue;
        }
        add(n,x);dfs(n+1,x+1,next);
    }
}
void run(int d){
    dim=d;P[0]=1;for(int j=0;j<dim;j++)P[j+1]=3*P[j];
    N=P[dim];full=bit(N)-1;lim=(d==3?9:16);
    fill(&nodes[0],&nodes[0]+17,0);
    for(int i=0;i<17;i++)for(int j=0;j<10;j++){dp[i][j]=0;partial[i][j]=0;minlayer[i][j]=N;}
    for(int j=0;j<dim;j++)for(int s=0;s<3;s++)maskd[j][s]=0;
    for(int x=0;x<N;x++)for(int j=0;j<dim;j++){
        vecs[x][j]=x/P[j]%3;maskd[j][vecs[x][j]]|=bit(x);
    }
    for(int x=0;x<N;x++)for(int y=0;y<N;y++){
        int z=0;for(int j=0;j<dim;j++)z+=(6-vecs[x][j]-vecs[y][j])%3*P[j];
        negadd[x][y]=z;
    }
    vector<int> simplex{0};for(int j=0;j<dim;j++)simplex.push_back(P[j]);
    vector<int> perm=simplex;
    sym.clear();
    do{
        array<unsigned char,81> map{};
        for(int x=0;x<N;x++){
            int y=0;
            for(int i=0;i<dim;i++){
                int v=vecs[perm[0]][i];
                for(int j=0;j<dim;j++)v+=vecs[x][j]*(vecs[perm[j+1]][i]-vecs[perm[0]][i]);
                y+=((v%3+3)%3)*P[i];
            }
            map[x]=y;
        }
        sym.push_back(map);
    }while(next_permutation(perm.begin(),perm.end()));
    vector<int> stab;for(int i=0;i<(int)sym.size();i++)stab.push_back(i);
    ban[0]=0;dp[0][0]=1;
    for(int i=0;i<=dim;i++)add(i,simplex[i]);
    dfs(dim+1,0,stab);
    printf("rank %d; minimum cardinality of each restricted sum layer j=4..floor(n/2) across all spanning n-caps (pruned descendants are full):\n",dim);
    for(int n=8;n<=lim;n++){
        printf(" n=%d explored=%llu minima:",n,nodes[n]);
        for(int j=4;j<=n/2;j++)printf(" %d",minlayer[n][j]);
        puts("");
    }
    for(int n=lim;n>=8;n--){
        if(minlayer[n][4]<N){
            printf("largest observed incomplete 4-layer: n=%d, size=%d, ternary little-endian IDs:",n,minlayer[n][4]);
            for(int i=0;i<n;i++)printf(" %d",ex[n][4][i]);
            puts("");break;
        }
    }
    fflush(stdout);
}
int main(){run(3);run(4);}
'''
if compiler:
    with tempfile.TemporaryDirectory() as td:
        exe=os.path.join(td,"layers")
        subprocess.run([compiler,"-O3","-std=c++17","-x","c++","-","-o",exe],
                       input=src,text=True,check=True)
        try:
            subprocess.run([exe],check=True,timeout=235)
        except subprocess.TimeoutExpired:
            print("Cap enumeration time limit; no conclusion for unfinished rank.")
else:
    print("No native compiler; only the full transversality computation ran.")
```
