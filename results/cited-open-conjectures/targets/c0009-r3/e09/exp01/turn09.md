```python
import itertools as I, math, pathlib, subprocess, tempfile, time
from collections import Counter
import networkx as nx

bases=[
(24,20,10,5,3),(224,208,168,84,42,21,11,7),(448,416,336,304,140,74,37,19,15),
(896,832,672,400,584,324,178,77,43,23),(1792,1216,1696,1360,680,340,554,278,169,85,15),
(1920,1856,1696,1360,680,340,170,85,43,23,15),(3840,3712,3392,3264,2848,1232,556,298,149,83,47,31),
(15872,15616,14976,13632,10912,5456,2728,1364,682,341,171,87,47,31)]

def census(adj):
    n=len(adj)
    G=nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from((i,j) for i,j in I.combinations(range(n),2) if adj[i]>>j&1)
    C=[tuple(sorted(s)) for s in nx.find_cliques(nx.complement(G))]
    aut=[tuple(f[i] for i in range(n)) for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    hit=[[j for j,s in enumerate(C) if i in s] for i in range(n)]
    slack=[9-len(s) for s in C]
    W=[1]*n
    seen=set()
    def gen(i,left):
        if i==n:
            if left:return
            w=tuple(W)
            if w in seen:return
            m=sum(w[u]*w[v] for u,v in G.edges)
            if m<91:return
            orbit={tuple(w[j] for j in p) for p in aut}
            seen.update(orbit)
            yield m,min(orbit)
            return
        bound=min(left,min(slack[j] for j in hit[i]))
        for z in range(left if i==n-1 else 0,bound+1):
            W[i]=1+z
            for j in hit[i]:slack[j]-=z
            yield from gen(i+1,left-z)
            for j in hit[i]:slack[j]+=z
    return C,sorted(gen(0,22-n))

# Start with every word of an anchor red clique, not an assumed block.
# Insert other vertices in arbitrary gaps. For the new vertex x as a low
# vertex, its previous and next vertices (when present) are j,l on its
# right with j>l. The outer path ending at j and the inner path starting at
# l occupy disjoint intervals on each side, so their maxima concatenate.
# Reverse the word for the high-vertex test. All types are tested in parallel.
src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <random>
using namespace std;
using U=unsigned;
int n,B[16],W[16],rem[16],word[22],sol[22],limit,anchors,nodes;
U R[16];
bool capped;
void low(int k,const int *w,U*block,int flip){
    int inner[22][22],outer[22];
    fill(outer,outer+k,1);
    int row[22];fill(row,row+k,1);
    for(int j=0;j<k;j++){
        int col=1;
        for(int i=j-1;i>=0;i--){
            if(R[w[i]]>>w[j]&1){
                int a=1+col,b=1+row[i];row[i]=max(row[i],a);col=max(col,b);
            }
            inner[i][j]=col;
        }
        inner[j][j]=1;
    }
    for(int g=0;g<k;g++){
        U ban=0,seen[10]{};
        int acc=1;
        for(int j=k-1;j>=g;j--){
            U red=R[w[j]];
            int a=inner[g][j],b=outer[j];
            if(a>=9||b>=9)ban|=red;
            else ban|=red&seen[9-a];
            for(int q=1;q<=min(8,b);q++)seen[q]|=red;
            if(j>g&&(R[w[j]]>>w[g]&1)){
                int aa=acc+1,bb=b+1;
                outer[j]=max(b,aa);acc=max(acc,bb);
            }
        }
        block[flip?k-g:g]|=ban;
    }
}
bool bad(const int*w,int k){
    int row[22];fill(row,row+k,1);
    for(int j=1;j<k;j++){
        int col=1;
        for(int i=j-1;i>=0;i--)if(R[w[j]]>>w[i]&1){
            int a=1+col,b=1+row[i];
            if(max(a,b)>=10)return true;
            row[i]=max(row[i],a);col=max(col,b);
        }
    }
    return false;
}
void domains(int k,U*block){
    int rev[22];reverse_copy(word,word+k,rev);
    low(k,word,block,0);low(k,rev,block,1);
}
bool visit(int k){
    if(++nodes>limit){capped=true;return false;}
    if(k==22){copy(word,word+k,sol);return true;}
    U block[23]{},allowed[16]{};
    domains(k,block);
    int best=-1,score=10000;
    for(int t=0;t<n;t++)if(rem[t]){
        // Name the twins by encounter order; only append after an earlier twin.
        int last=k-1;while(last>=0&&word[last]!=t)--last;
        for(int g=last+1;g<=k;g++)if(!(block[g]>>t&1))allowed[t]|=1u<<g;
        int cnt=__builtin_popcount(allowed[t]);
        if(!cnt)return false;
        int s=32*cnt-rem[t];
        if(s<score){score=s;best=t;}
    }
    int t=best;
    --rem[t];
    for(U v=allowed[t];v;v&=v-1){
        int g=__builtin_ctz(v);
        move_backward(word+g,word+k,word+k+1);word[g]=t;
        if(visit(k+1))return true;
        move(word+g+1,word+k+1,word+g);
        if(capped)break;
    }
    ++rem[t];return false;
}
void selftest(){
    mt19937 rng(95731);
    for(int rep=0;rep<300;rep++){
        int k=7+rng()%13;
        for(int i=0;i<k;i++)word[i]=rng()%n;
        if(bad(word,k))continue;
        U blk[23]{};domains(k,blk);
        for(int g=0;g<=k;g++)for(int t=0;t<n;t++){
            int tword[22];copy(word,word+g,tword);tword[g]=t;
            copy(word+g,word+k,tword+g+1);
            if(bool(blk[g]>>t&1)!=bad(tword,k+1)){fprintf(stderr,"gap-test mismatch\n");abort();}
        }
    }
}
int main(){
    int anchor;bool tested[16]{};
    while(scanf("%d%d%d",&n,&anchor,&limit)==3){
        for(int i=0;i<n;i++){if(scanf("%d",&B[i])!=1)return 2;R[i]=((1u<<n)-1)^B[i];}
        for(int i=0;i<n;i++)if(scanf("%d",&W[i])!=1)return 2;
        if(!tested[n]){selftest();tested[n]=true;}
        int k=0;
        for(int i=0;i<n;i++){
            rem[i]=W[i];
            if(anchor>>i&1){for(int j=0;j<W[i];j++)word[k++]=i;rem[i]=0;}
        }
        nodes=anchors=0;capped=false;bool sat=false;
        do{
            if(lexicographical_compare(word,word+k,make_reverse_iterator(word+k),make_reverse_iterator(word)))continue;
            ++anchors;
            if(visit(k)){sat=true;break;}
            if(capped)break;
        }while(next_permutation(word,word+k));
        printf("%d %d %d",sat?1:capped?-1:0,nodes,anchors);
        if(sat)for(int t:sol)printf(" %d",t);
        puts("");fflush(stdout);
        if(sat)return 0;
    }
}
'''
allg=[]
for bi,adj in enumerate(bases):
    C,items=census(adj)
    for m,w in items:
        def score(s):
            k=sum(w[i] for i in s)
            perms=math.factorial(k)//math.prod(math.factorial(w[i]) for i in s)
            return -k,perms
        anchor=min(C,key=score)
        allg.append((bi,m,w,sum(1<<i for i in anchor)))
assert len(allg)==608
# Interleave bases, first testing the tightest counts in each.
buckets=[[x for x in allg if x[0]==bi] for bi in range(8)]
allg=[b[i] for i in range(max(map(len,buckets))) for b in buckets if i<len(b)]
with tempfile.TemporaryDirectory() as d:
    p=pathlib.Path(d)
    (p/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    data="".join(" ".join(map(str,(len(w),a,35000,*bases[bi],*w)))+"\n" for bi,m,w,a in allg)
    start=time.monotonic()
    try:
        out=subprocess.run([str(p/"s")],input=data.encode(),capture_output=True,check=True,timeout=245).stdout
    except subprocess.TimeoutExpired as e:
        out=e.stdout or b""
    ans=[list(map(int,l.split())) for l in out.splitlines()]
    stats=Counter()
    for (bi,m,w,a),(status,nodes,anchors,*word) in zip(allg,ans):
        stats[bi,status]+=1
        if status==1:
            adj=bases[bi]
            E={(i,j) for i,j in I.combinations(range(22),2) if adj[word[i]]>>word[j]&1}
            def blue(i,j):return (min(i,j),max(i,j)) in E
            tri=sum(blue(i,j) and blue(i,k) and blue(j,k) for i,j,k in I.combinations(range(22),3))
            counts=[0,0];P=(0,9,1,8,2,7,3,6,4,5)
            for S in I.combinations(range(22),10):
                for h,T in enumerate((S,S[::-1])):
                    counts[h]+=all(not blue(T[a],T[b]) for a,b in zip(P,P[1:]))
            print("CANDIDATE",bi,w,word,"blue edges",sorted(E),"triangles",tri,"paths",counts)
            assert tri==0 and counts==[0,0]
    print("attempted",len(ans),"seconds",round(time.monotonic()-start,2),"by (basis,status)",sorted(stats.items()))
    print("first results (status,nodes,anchor words)",ans[:15])
```
