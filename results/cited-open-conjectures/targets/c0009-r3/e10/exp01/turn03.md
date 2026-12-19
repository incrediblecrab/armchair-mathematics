```python
import itertools, json, math, os, shutil, subprocess
from collections import Counter
from pathlib import Path

root = Path("/tmp/p11-c3-census-6l7658j8")
graphs = json.loads((root/"graphs.json").read_text())
assert len(graphs) == 13
source = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
int K,w[25],blue[25][25],base[25],nb,remaining[25],solution[25];
using Word=array<int,25>;
unsigned long long roots=0,nodes=0,tests=0,dead=0,levels[26]={};
Clock::time_point deadline;
bool timed=false;

bool bad(const Word &p,int n){
    int row[25],col[25];
    fill(row,row+n,1); fill(col,col+n,1);
    for(int d=1;d<n;d++) for(int i=0,j=d;j<n;i++,j++){
        if(blue[p[i]][p[j]]) continue;
        int f=1+col[j], g=1+row[i];
        if(f>=11 || g>=11) return true;
        row[i]=max(row[i],f); col[j]=max(col[j],g);
    }
    return false;
}
Word inserted(const Word &p,int n,int v,int j){
    Word q=p;
    for(int i=n;i>j;i--) q[i]=q[i-1];
    q[j]=v;
    return q;
}
bool visit(const Word &p,int n){
    ++nodes; ++levels[n];
    if((nodes&511)==1 && Clock::now()>=deadline){timed=true;return false;}
    if(n==25){copy(p.begin(),p.end(),solution);return true;}
    // For each twin class, insert the next copy strictly after the
    // previously placed copies. Every final word has such a construction.
    int best=-1,bscore=1000000; unsigned bm=0;
    for(int v=0;v<K;v++) if(remaining[v]){
        int begin=0;
        for(int i=n-1;i>=0;i--) if(p[i]==v){begin=i+1;break;}
        unsigned m=0;
        for(int j=begin;j<=n;j++){
            ++tests;
            if(!bad(inserted(p,n,v,j),n+1)) m|=1u<<j;
        }
        if(!m){++dead;return false;}
        int cnt=__builtin_popcount(m);
        int score=cnt*32-remaining[v];
        if(score<bscore){best=v;bscore=score;bm=m;}
    }
    --remaining[best];
    while(bm){
        int j=__builtin_ctz(bm); bm &= bm-1;
        if(visit(inserted(p,n,best,j),n+1)) return true;
        if(timed) break;
    }
    ++remaining[best];
    return false;
}
int main(int argc,char **argv){
    if(scanf("%d",&K)!=1 || K>25) return 2;
    for(int i=0;i<K;i++) if(scanf("%d",&w[i])!=1)return 2;
    for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(scanf("%d",&blue[i][j])!=1)return 2;
    if(scanf("%d",&nb)!=1)return 2;
    for(int i=0;i<nb;i++)if(scanf("%d",&base[i])!=1)return 2;
    Word p{}; int n=0;
    copy(w,w+K,remaining);
    for(int i=0;i<nb;i++){
        int v=base[i]; remaining[v]=0;
        for(int j=0;j<w[v];j++)p[n++]=v;
    }
    if(n!=10)return 2;
    sort(p.begin(),p.begin()+n);
    deadline=Clock::now()+chrono::milliseconds(atoi(argv[1]));
    bool sat=false;
    do{
        if(lexicographical_compare(p.rbegin()+25-n,p.rend(),p.begin(),p.begin()+n))continue;
        ++roots;
        if(visit(p,n)){sat=true;break;}
        if(timed)break;
    }while(next_permutation(p.begin(),p.begin()+n));
    printf("%s roots=%llu nodes=%llu insert_tests=%llu dead=%llu depths=",
           sat?"SAT":timed?"OPEN":"EXHAUSTED",roots,nodes,tests,dead);
    for(int i=10;i<=25;i++)printf("%s%llu",i==10?"":",",levels[i]);
    puts("");
    if(sat){for(int i=0;i<25;i++)printf("%d ",solution[i]);puts("");}
}
"""
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
assert cc, "No C++ compiler"
(root/"order.cpp").write_text(source)
subprocess.run([cc,"-std=c++17","-O3","-o",str(root/"order"),str(root/"order.cpp")],check=True)
rank=(0,10,1,9,2,8,3,7,4,6,5)
def certify(word,blue):
    edges={(i,j) for i,j in itertools.combinations(range(25),2) if blue[word[i]][word[j]]}
    triangles=sum((i,j) in edges and (j,k) in edges and (i,k) in edges
                  for i,j,k in itertools.combinations(range(25),3))
    traversals=[0,0]
    ranks=(rank,tuple(10-i for i in rank))
    pairs=[tuple(tuple(sorted(e)) for e in zip(r,r[1:])) for r in ranks]
    total=0
    for s in itertools.combinations(range(25),11):
        total+=1
        for t in (0,1):
            traversals[t]+=all((s[i],s[j]) not in edges for i,j in pairs[t])
    print("ORDERED BLUE EDGES", sorted(edges),flush=True)
    print("triples",math.comb(25,3),"triangles",triangles,"eleven-sets",total,"red counts",traversals,flush=True)
    assert total==4457400 and (triangles,*traversals)==(0,0,0)
for gi,G in enumerate(graphs):
    types=list(dict.fromkeys(G))
    wt=[G.count(a) for a in types]
    k=len(wt)
    blue=[[a>>G.index(b)&1 for b in types] for a in types]
    bases=[]
    for mask in range(1,1<<k):
        b=[i for i in range(k) if mask>>i&1]
        if sum(wt[i] for i in b)!=10 or any(blue[i][j] for i,j in itertools.combinations(b,2)):
            continue
        perms=math.factorial(10)//math.prod(math.factorial(wt[i]) for i in b)
        cost=math.prod((1+sum(wt[i]*blue[i][j] for i in b))**wt[j] for j in range(k) if j not in b)
        bases.append((perms*cost,perms,b))
    _,perms,b=min(bases)
    data=" ".join(map(str,[k,*wt,*itertools.chain.from_iterable(blue),len(b),*b]))
    (root/f"order{gi}.in").write_text(data)
    run=subprocess.run([str(root/"order"),"13500"],input=data,text=True,capture_output=True,check=True)
    print(gi,"edges",sum(a.bit_count() for a in G)//2,"weights",wt,"base",b,
          "base words before reversal",perms,run.stdout.strip(),flush=True)
    if run.stdout.startswith("SAT"):
        word=list(map(int,run.stdout.splitlines()[1].split()))
        assert Counter(word)==dict(enumerate(wt))
        certify(word,blue)
        break
```
