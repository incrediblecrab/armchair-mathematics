```python
from itertools import product, combinations, chain
from collections import Counter
from math import factorial, prod, comb
from pathlib import Path
import tempfile, shutil, subprocess
import networkx as nx

# Rebuild all hosts from the four profiles that yielded graphs, without
# depending on files from earlier runs. For one exception x, h[i] counts
# its neighbors in bin i. Two nonexception vertices can be adjacent only
# in consecutive bins; there maximality forces adjacency unless both see x.
profiles = [
    ((5,5,5,5,5),None,None),
    ((4,6,6,4,4),4,4),
    ((4,5,5,5,5),1,4),
    ((5,6,5,4,4),3,4),
]
hosts=[]
for w,s,d in profiles:
    bounds = [(0,) if s is None or (i-s)%5 in (1,4)
              else range(1,w[i]+1) if i==s else range(w[i]) for i in range(5)]
    for h in product(*bounds):
        if s is not None and not 0<=10-sum(h)<=10:
            continue
        labels=[(i,t) for i in range(5) for t in (0,1)
                for _ in range((w[i]-h[i],h[i])[t])]
        if s is not None:
            labels.append((5,0))
        adj=[0]*25
        for u,v in combinations(range(25),2):
            i,t=labels[u]; j,r=labels[v]
            if (t if j==5 else ((j-i)%5 in (1,4) and not(t and r))):
                adj[u]|=1<<v; adj[v]|=1<<u
        deficits=[10-a.bit_count() for a in adj]
        if min(deficits)<0 or sum(deficits)>10:
            continue
        if d is not None and any(deficits[i]<1 for i,(g,t) in enumerate(labels) if g==d):
            continue
        if any(bool(adj[u]>>v&1)==bool(adj[u]&adj[v]) for u,v in combinations(range(25),2)):
            continue
        ty=list(dict.fromkeys(adj))
        wt=[adj.count(a) for a in ty]
        B=[[a>>adj.index(b)&1 for b in ty] for a in ty]
        Q=nx.Graph()
        Q.add_nodes_from((i,{"w":v}) for i,v in enumerate(wt))
        Q.add_edges_from((i,j) for i,j in combinations(range(len(ty)),2) if B[i][j])
        if max(sum(wt[i] for i in c) for c in nx.find_cliques(nx.complement(Q)))>10:
            continue
        if any(nx.is_isomorphic(Q,old,node_match=lambda a,b:a["w"]==b["w"]) for old,_,_ in hosts):
            continue
        hosts.append((Q,wt,B))
print("hosts by edge count:",Counter(sum(w[i]*w[j] for i,j in Q.edges) for Q,w,B in hosts),flush=True)
assert len(hosts)==13
for i,(Q,w,B) in enumerate(hosts):
    print("host",i,"weights",w,"blue quotient row masks",[sum(v<<j for j,v in enumerate(r)) for r in B],flush=True)

source=r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
using Word=array<int,25>;
using Clock=chrono::steady_clock;
int K,w[25],B[25][25],remn[25],base[25],nb;
Word sol;
unsigned long long roots=0,nodes=0,tests=0,dead=0;
Clock::time_point endtime;
bool timeout=false;
bool bad(const Word &p,int n){
    int row[25],col[25];
    fill(row,row+n,1);fill(col,col+n,1);
    for(int d=1;d<n;d++)for(int i=0,j=d;j<n;i++,j++){
        if(B[p[i]][p[j]])continue;
        int f=col[j]+1,g=row[i]+1;
        if(f>=11||g>=11)return true;
        row[i]=max(row[i],f);col[j]=max(col[j],g);
    }
    return false;
}
Word ins(Word p,int n,int v,int j){
    for(int i=n;i>j;i--)p[i]=p[i-1];
    p[j]=v;return p;
}
bool visit(const Word &p,int n){
    ++nodes;
    if((nodes&255)==1 && Clock::now()>=endtime){timeout=true;return false;}
    if(n==25){sol=p;return true;}
    int best=-1,bscore=1000000;unsigned bm=0;
    for(int v=0;v<K;v++)if(remn[v]){
        int begin=0;
        for(int i=n-1;i>=0;i--)if(p[i]==v){begin=i+1;break;}
        unsigned m=0;
        for(int j=begin;j<=n;j++){
            ++tests;
            if(!bad(ins(p,n,v,j),n+1))m|=1u<<j;
        }
        if(!m){++dead;return false;}
        int score=__builtin_popcount(m)*32-remn[v];
        if(score<bscore){best=v;bscore=score;bm=m;}
    }
    --remn[best];
    while(bm){
        int j=__builtin_ctz(bm);bm&=bm-1;
        if(visit(ins(p,n,best,j),n+1))return true;
        if(timeout)break;
    }
    ++remn[best];return false;
}
int main(int argc,char **argv){
    if(scanf("%d",&K)!=1 || K>25)return 2;
    for(int i=0;i<K;i++)if(scanf("%d",&w[i])!=1)return 2;
    for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(scanf("%d",&B[i][j])!=1)return 2;
    if(scanf("%d",&nb)!=1)return 2;
    for(int i=0;i<nb;i++)if(scanf("%d",&base[i])!=1)return 2;
    Word p{};int n=0;copy(w,w+K,remn);
    for(int i=0;i<nb;i++){
        int v=base[i];remn[v]=0;for(int j=0;j<w[v];j++)p[n++]=v;
    }
    if(n!=10)return 2;
    sort(p.begin(),p.begin()+n);
    endtime=Clock::now()+chrono::milliseconds(atoi(argv[1]));
    bool sat=false;
    do{
        if(lexicographical_compare(p.rbegin()+25-n,p.rend(),p.begin(),p.begin()+n))continue;
        ++roots;
        if(visit(p,n)){sat=true;break;}
        if(timeout)break;
    }while(next_permutation(p.begin(),p.begin()+n));
    printf("%s roots=%llu nodes=%llu insertion_tests=%llu dead=%llu\n",
            sat?"SAT":timeout?"OPEN":"EXHAUSTED",roots,nodes,tests,dead);
    if(sat){for(int i:sol)printf("%d ",i);puts("");}
}
"""
def certify(word,B):
    E={(u,v) for u,v in combinations(range(25),2) if B[word[u]][word[v]]}
    triangles=sum((i,j) in E and (j,k) in E and (i,k) in E for i,j,k in combinations(range(25),3))
    r=(0,10,1,9,2,8,3,7,4,6,5)
    walks=[tuple(tuple(sorted(e)) for e in zip(a,a[1:])) for a in (r,tuple(10-i for i in r))]
    counts=[0,0]; total=0
    for s in combinations(range(25),11):
        total+=1
        for t in (0,1):
            counts[t]+=all((s[i],s[j]) not in E for i,j in walks[t])
    print("ordered blue edges",sorted(E))
    print("triples",comb(25,3),"blue triangles",triangles,"eleven-sets",total,"red traversals",counts)
    assert total==4457400 and [triangles,*counts]==[0,0,0]

with tempfile.TemporaryDirectory() as td:
    sourcefile=Path(td)/"ord.cpp"; exe=Path(td)/"ord"
    sourcefile.write_text(source)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(sourcefile),"-o",str(exe)],check=True)
    for gi,(Q,wt,B) in enumerate(hosts):
        k=len(wt); bases=[]
        for c in nx.find_cliques(nx.complement(Q)):
            if sum(wt[i] for i in c)!=10: continue
            c=sorted(c)
            perms=factorial(10)//prod(factorial(wt[i]) for i in c)
            cost=prod((1+sum(wt[i]*B[i][j] for i in c))**wt[j] for j in range(k) if j not in c)
            bases.append((perms*cost,perms,c))
        _,perms,c=min(bases)
        data=" ".join(map(str,[k,*wt,*chain.from_iterable(B),len(c),*c]))
        run=subprocess.run([str(exe),"12500"],input=data,text=True,capture_output=True,check=True)
        print(gi,"base",c,"base words before reversal",perms,run.stdout.strip(),flush=True)
        if run.stdout.startswith("SAT"):
            word=list(map(int,run.stdout.splitlines()[1].split()))
            assert Counter(word)==dict(enumerate(wt))
            certify(word,B)
            break
```
