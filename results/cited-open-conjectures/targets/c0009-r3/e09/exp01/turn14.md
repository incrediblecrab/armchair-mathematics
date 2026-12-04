```python
import itertools as I, pathlib, tempfile, subprocess, time, hashlib
from collections import Counter
import networkx as nx

# Independent census audit. Build the induced graph T on the 13 vertices
# outside a 9-neighborhood. Each of the other nine vertices must attach
# to a MAXIMAL independent set of T: an omitted vertex otherwise has no
# common neighbor with it. Enumerate these sets by Bron-Kerbosch on T's
# complement, not by deriving a mask-pair cross-edge rule.
src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
using namespace std;
using U=unsigned;
int pc(U s){return __builtin_popcount(s);}
constexpr U ALL=(1u<<22)-1,T=(1u<<13)-1;
int r,q,h,ey,Y[5],maskB[9],degX[5],et,chosen[9],maxE;
U Bset,baseG[22],G[22];
vector<int> masks;
vector<U> sets,options;
vector<array<int,5>> aut;
long long ts,accepted;
void maximal(U R,U P,U X){
    if(!P&&!X){sets.push_back(R);return;}
    U pivot=P|X;
    if(!pivot)return;
    int u=__builtin_ctz(pivot);
    U todo=P&(baseG[u]|(1u<<u));
    while(todo){
        U b=todo&-todo;todo-=b;
        int v=__builtin_ctz(b);
        U nb=T&~(baseG[v]|b);
        maximal(R|b,P&nb,X&nb);P^=b;X|=b;
    }
}
// Test alpha using independent subsets S of T. The maximum possible
// extension to the 9-set consists of ALL its vertices not hit by S.
bool alphaOK(U pool,U available,int used){
    if(used+pc(available)>=10)return false;
    if(used+pc(pool)+pc(available)<10)return true;
    while(pool){
        U b=pool&-pool;pool-=b;
        int v=__builtin_ctz(b);
        if(!alphaOK(pool&~G[v],available&~G[v],used+1))return false;
    }
    return true;
}
void check(){
    U nines=0;
    for(int i=0;i<22;i++){
        int d=pc(G[i]);if(d>9)return;
        if(d==9)nines|=1u<<i;
    }
    if(q==8)for(int i=0;i<22;i++)
        if((nines>>i&1)&&(nines&G[i]))return;
    for(int i=0;i<22;i++)for(int j=0;j<i;j++){
        bool edge=G[i]>>j&1,common=(G[i]&G[j])!=0;
        if(edge==common)return;
    }
    if(!alphaOK(T,ALL^T,0))return;
    ++accepted;
    for(int i=0;i<22;i++)printf("%u%c",G[i],i==21?'\n':' ');
}
void attach(int k,int st,int budget){
    if(k==9){check();return;}
    for(int i=st;i<(int)options.size();i++){
        U S=options[i];int cost=q-pc(S);
        if((9-k)*cost>budget)break;
        bool ok=true;
        for(U t=S;t;t&=t-1)if(pc(G[__builtin_ctz(t)])>=9){ok=false;break;}
        if(!ok)continue;
        int v=13+k;U b=1u<<v;
        G[v]=S;
        for(U t=S;t;t&=t-1)G[__builtin_ctz(t)]|=b;
        attach(k+1,i,budget-cost);
        for(U t=S;t;t&=t-1)G[__builtin_ctz(t)]^=b;
        G[v]=0;
    }
}
void finishT(){
    if(et+9*q<91)return;
    // Keep at least one X labeling with lexicographically minimal vector
    // of degrees into B. Ties need not be broken.
    for(const auto&p:aut){
        int i=0;while(i<r&&degX[i]==degX[p[i]])++i;
        if(i<r&&degX[i]>degX[p[i]])return;
    }
    for(int x=0;x<r;x++)if(!degX[x]||degX[x]+pc(Y[x])>9)return;
    for(int i=0;i<13;i++)baseG[i]=i<r?Y[i]:maskB[i-r];
    for(int i=r;i<13;i++)for(U s=baseG[i];s;s&=s-1)baseG[__builtin_ctz(s)]|=1u<<i;
    sets.clear();maximal(0,T,0);options.clear();
    int budget=et+9*q-91;
    for(U s:sets){
        int k=pc(s);
        if(k>9)return;
        if(k<=q&&q-k<=budget)options.push_back(s);
    }
    if(find(options.begin(),options.end(),Bset)==options.end())return;
    ++ts;
    sort(options.begin(),options.end(),[](U a,U b){return pc(a)!=pc(b)?pc(a)>pc(b):a<b;});
    copy(baseG,baseG+13,G);fill(G+13,G+22,0);G[13]=Bset;
    for(int j=r;j<13;j++)G[j]|=1u<<13;
    attach(1,0,budget);
}
void generate(int k,int st){
    if(et>maxE)return;
    if(k==q){finishT();return;}
    for(int j=st;j<(int)masks.size();j++){
        U m=masks[j];maskB[k]=m;et+=pc(m);
        for(U t=m;t;t&=t-1)++degX[__builtin_ctz(t)];
        generate(k+1,j);
        for(U t=m;t;t&=t-1)--degX[__builtin_ctz(t)];
        et-=pc(m);
    }
}
int main(int argc,char**argv){
    if(scanf("%d%d",&r,&h)!=2)return 2;
    q=13-r;Bset=T^((1u<<r)-1);maxE=r==4?18:26;
    int bit=0;
    for(int i=0;i<r;i++)for(int j=0;j<i;j++,bit++)
        if(h>>bit&1){Y[i]|=1<<j;Y[j]|=1<<i;++et;}
    for(int s=0;s<(1<<r);s++){
        bool ok=true;
        for(int i=0;i<r;i++)if((s>>i&1)&&(s&Y[i]))ok=false;
        if(ok)masks.push_back(s);
    }
    array<int,5> p={0,1,2,3,4};
    while(next_permutation(p.begin(),p.begin()+r)){
        bool ok=true;
        for(int i=0;i<r;i++)for(int j=0;j<i;j++)
            if(((Y[i]>>j)^(Y[p[i]]>>p[j]))&1)ok=false;
        if(ok)aut.push_back(p);
    }
    generate(1,0);fprintf(stderr,"%lld %lld",ts,accepted);
}
'''
bases=[
(24,20,10,5,3),(224,208,168,84,42,21,11,7),(448,416,336,304,140,74,37,19,15),
(896,832,672,400,584,324,178,77,43,23),(1792,1216,1696,1360,680,340,554,278,169,85,15),
(1920,1856,1696,1360,680,340,170,85,43,23,15),(3840,3712,3392,3264,2848,1232,556,298,149,83,47,31),
(15872,15616,14976,13632,10912,5456,2728,1364,682,341,171,87,47,31)]
def fromrows(rows):
    g=nx.Graph()
    g.add_nodes_from(range(len(rows)))
    g.add_edges_from((i,j) for i in g.nodes for j in range(i) if rows[i]>>j&1)
    return g
basegraphs=list(map(fromrows,bases))
from functools import lru_cache
@lru_cache(None)
def labelings(rows):
    g=fromrows(rows)
    out=[]
    for b,f in enumerate(basegraphs):
        if len(f)!=len(rows):continue
        for perm in nx.isomorphism.GraphMatcher(f,g).isomorphisms_iter():
            out.append((b,tuple(perm[i] for i in f)))
    if not out:
        raise AssertionError(("new quotient",rows))
    return out
def key(g):
    rows=list(dict.fromkeys(g))
    rep=[g.index(t) for t in rows]
    adj=tuple(sum(1<<j for j,v in enumerate(rep) if t>>v&1) for t in rows)
    w=tuple(g.count(t) for t in rows)
    return min((b,tuple(w[i] for i in perm)) for b,perm in labelings(adj))
def representatives(r):
    pairs=[(i,j) for i in range(r) for j in range(i)]
    index={p:i for i,p in enumerate(pairs)}
    seen=set()
    for h in range(1<<len(pairs)):
        if h in seen:continue
        edges=[e for i,e in enumerate(pairs) if h>>i&1]
        for perm in I.permutations(range(r)):
            seen.add(sum(1<<index[tuple(sorted((perm[i],perm[j]),reverse=True))] for i,j in edges))
        if not any(all((j,i) in edges for i,j in I.combinations(tri,2)) for tri in I.combinations(range(r),3)):
            yield h

result={}
start=time.monotonic()
with tempfile.TemporaryDirectory() as d:
    p=pathlib.Path(d)
    (p/"c.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"c.cpp"),"-o",str(p/"c")],check=True)
    for r in (4,5):
        nh=0;total=0
        for h in representatives(r):
            nh+=1
            z=subprocess.run([str(p/"c")],input=f"{r} {h}\n".encode(),capture_output=True,check=True)
            count=0
            for line in z.stdout.splitlines():
                g=tuple(map(int,line.split()))
                k=key(g);m=sum(t.bit_count() for t in g)//2
                if k in result:assert result[k]==(r,m)
                result[k]=(r,m);count+=1
            assert count==int(z.stderr.split()[1])
            total+=count
        print("r",r,"unlabeled X",nh,"accepted descriptions",total,
              "distinct",sum(v[0]==r for v in result.values()),"elapsed",round(time.monotonic()-start,2),flush=True)
print("independent census by (r,m)",sorted(Counter(result.values()).items()))
print("by base",sorted(Counter(b for b,w in result).items()))
digest=hashlib.sha256()
for (b,w),(r,m) in sorted(result.items()):
    digest.update(bytes((b,m,*w)))
print("SHA256 of concatenated bytes (zero-based base ID,m,lex-min weights), sorted by (ID,weights):",digest.hexdigest())
assert Counter(m for r,m in result.values())=={91:454,92:115,93:22,94:16,97:1}
```
