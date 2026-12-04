```python
import itertools as it
import shutil, subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx

start = time.monotonic()
def canon(a):
    n = len(a)
    def visit(P):
        while True:
            ms = [sum(1 << v for v in c) for c in P]
            Q = []
            for c in P:
                g = defaultdict(list)
                for v in c:
                    g[tuple((a[v] & m).bit_count() for m in ms)].append(v)
                Q.extend(g[s] for s in sorted(g))
            if len(Q) == len(P):
                break
            P = Q
        k = min(((len(c),i) for i,c in enumerate(P) if len(c)>1),default=None)
        if k is None:
            o = [c[0] for c in P]
            return tuple(sum(((a[v]>>w)&1)<<i for i,w in enumerate(o)) for v in o)
        i = k[1]; c = P[i]; done = []; keys = []
        for v in c:
            if any(((a[v]^a[w]) & ~((1<<v)|(1<<w))) == 0 for w in done):
                continue
            done.append(v)
            keys.append(visit(P[:i]+[[v],[w for w in c if w!=v]]+P[i+1:]))
        return min(keys)
    return visit([[i for i in range(n) if a[i].bit_count()==d]
                  for d in sorted({b.bit_count() for b in a})])

def hosts(n):
    if n==1:
        yield (0,)
        return
    level = {canon(tuple(sum(1<<j for j in T[i]) for i in range(n)))
             for T in nx.nonisomorphic_trees(n) if max(dict(T.degree()).values())<=3}
    while level:
        nxt=set()
        for a in sorted(level):
            yield a
            for i,j in it.combinations((v for v in range(n) if a[v].bit_count()<3),2):
                if a[i]&(1<<j) or a[i]&a[j]:
                    continue
                b=list(a); b[i]|=1<<j; b[j]|=1<<i
                nxt.add(canon(b))
        level=nxt

catalog=[]
for n in range(1,12):
    for a in hosts(n):
        leaves = {i for i,b in enumerate(a) if b.bit_count()<=1}
        spare = [i for i,b in enumerate(a) if b.bit_count()<3]
        if len(leaves)>3:
            continue
        ts=[t for t in it.combinations_with_replacement(spare,3) if leaves.issubset(t)
            and all(a[v].bit_count()+t.count(v)<=3 for v in set(t))]
        if not ts:
            continue
        G=nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from((i,j) for i in range(n) for j in range(i) if a[i]>>j&1)
        ok,emb=nx.check_planarity(G)
        if not ok:
            continue
        seen=set()
        faces=[set(emb.traverse_face(i,j,seen)) for i in G for j in G[i] if (i,j) not in seen]
        table={}
        for t in ts:
            s=frozenset(t)
            if s in table:
                continue
            if len(s)==1 or any(s<=f for f in faces):
                table[s]=True
            else:
                G.add_edges_from((n,i) for i in s)
                table[s]=nx.check_planarity(G)[0]
                G.remove_node(n)
        kept=[t for t in ts if table[frozenset(t)]]
        if kept:
            catalog.append((a,kept))
assert (len(catalog),sum(len(ts) for a,ts in catalog))==(2384,20265)

M=[x for x in range(256) if x.bit_count()==3]
def coord(t):
    x,y,z=t
    return ((x&y).bit_count(),(x&z).bit_count(),(y&z).bit_count(),(x&y&z).bit_count())
R={}
for y,z in it.product(M,repeat=2):
    t=(M[0],y,z)
    R.setdefault(coord(t),t)
points=sorted(R)
print("point indexing: lexicographic on",len(points),"attainable (01,02,12,012) counts",flush=True)
perms=list(it.permutations(range(3)))
trans=[[points.index(coord(tuple(R[p][i] for i in perm))) for p in points] for perm in perms]

src=r'''
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
using U=uint64_t;
struct Triple {int x[3];};
U ok[56], F=(U(1)<<56)-1, unions[7][256];
int n,a[12];
U compat(U u){
    U r=0;
    for(int i=0;u;i++,u>>=8)r|=unions[i][u&255];
    return r;
}
bool search(U*d,int queue){
    while(queue){
        int i=__builtin_ctz(queue);
        queue&=queue-1;
        U allowed=compat(d[i]);
        for(int s=a[i];s;s&=s-1){
            int j=__builtin_ctz(s); U z=d[j]&allowed;
            if(!z)return false;
            if(z!=d[j]){d[j]=z;queue|=1<<j;}
        }
    }
    int best=-1,k=57;
    for(int i=0;i<n;i++){
        int l=__builtin_popcountll(d[i]);
        if(l>1 && l<k){k=l;best=i;}
    }
    if(best<0)return true;
    for(U s=d[best];s;s&=s-1){
        U e[12];std::copy(d,d+n,e);e[best]=s&-s;
        if(search(e,1<<best))return true;
    }
    return false;
}
int main(){
    int m[56];for(int&i:m)if(scanf("%d",&i)!=1)return 1;
    for(int i=0;i<56;i++)for(int j=0;j<56;j++)if(!(m[i]&m[j]))ok[i]|=U(1)<<j;
    for(int i=0;i<7;i++)for(int j=1;j<256;j++)
        unions[i][j]=unions[i][j&(j-1)]|ok[8*i+__builtin_ctz(j)];
    int N;scanf("%d",&N);std::vector<Triple> r(N);
    for(auto&t:r)for(int&x:t.x)scanf("%d",&x);
    int nt;
    while(scanf("%d%d",&n,&nt)==2){
        for(int i=0;i<n;i++)scanf("%d",a+i);
        for(int z=0;z<nt;z++){
            Triple t;for(int&x:t.x)scanf("%d",&x);
            for(auto&q:r){
                U d[12];std::fill(d,d+n,F);
                int queue=0;bool valid=true;
                for(int j=0;j<3;j++){
                    int i=t.x[j];queue|=1<<i;d[i]&=U(1)<<q.x[j];
                    if(!d[i])valid=false;
                }
                putchar(valid&&search(d,queue)?'1':'0');
            }
            putchar('\n');
        }
    }
}
'''
D=[0]*7
for i,j in [(0,4),(1,4),(0,5),(1,5),(0,2),(2,3),(3,1),(5,6)]:
    D[i]|=1<<j; D[j]|=1<<i
rows=[" ".join(map(str,M)),str(len(points))]
rows+=[" ".join(str(M.index(y)) for y in R[x]) for x in points]
for a,ts in [(D,[(4,6,6)])]+catalog:
    rows.extend([f"{len(a)} {len(ts)}"," ".join(map(str,a))])
    rows.extend(" ".join(map(str,t)) for t in ts)
with tempfile.TemporaryDirectory(dir=".") as d:
    exe=str((Path(d)/"search").resolve())
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc,"compiler unavailable"
    subprocess.run([cc,"-x","c++","-O3","-std=c++17","-","-o",exe],input=src.encode(),check=True)
    out=subprocess.run([exe],input=("\n".join(rows)+"\n").encode(),stdout=subprocess.PIPE,
                       check=True,timeout=235).stdout.splitlines()
assert len(out)==20266
raw=[int(x[::-1],2) for x in out]
print("Dprime mask",raw[0], "points",[p for i,p in enumerate(points) if raw[0]>>i&1])
cache={}
classes=defaultdict(dict)
k=1
for a,ts in catalog:
    for t in ts:
        b=raw[k];k+=1
        if b not in cache:
            cache[b]=[sum(1<<j for i,j in enumerate(rr) if b>>i&1) for rr in trans]
        for perm,c in zip(perms,cache[b]):
            u=tuple(t[i] for i in perm)
            pat=tuple(int(u[i]==u[j]) for i,j in [(0,1),(0,2),(1,2)])
            classes[pat].setdefault(c,(a,u))
for pat,C in sorted(classes.items()):
    minimal=[]
    for b in sorted(C,key=lambda x:(x.bit_count(),x)):
        if not any((d&b)==d for d in minimal):
            minimal.append(b)
    print("repeat flags",pat,"distinct",len(C),"minimal",len(minimal),flush=True)
    print("bitsets",minimal,flush=True)
    # Representatives up to permutation, so subsequent runs need no files.
    for b in minimal:
        if b==min(sum(1<<j for i,j in enumerate(rr) if b>>i&1) for rr in trans):
            print("rep",b,C[b],flush=True)
print("elapsed", round(time.monotonic()-start,1),flush=True)
```
