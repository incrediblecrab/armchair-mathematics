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
    C=[sum(1<<i for i in s) for s in nx.find_cliques(nx.complement(G))]
    aut=[tuple(f[i] for i in range(n)) for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    hit=[[j for j,s in enumerate(C) if s>>i&1] for i in range(n)]
    slack=[9-s.bit_count() for s in C]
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

src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned;
using Shape=array<int,3>;
struct Lang{unordered_set<U> ok[512];};
map<Shape,Lang> langs;
int N,rem3[3],tempw[18];
void close(Lang &D,int sig,U mask){
    if(!D.ok[sig].insert(mask).second)return;
    for(U v=mask;v;v&=v-1){
        U b=v&-v;
        close(D,sig,(mask&(b-1))|((mask&~(2*b-1))>>1));
    }
}
void gen(Lang &D,int k,int sig,U mask,const int *dp){
    if(k==N){close(D,sig,mask);return;}
    for(int t=0;t<3;t++)if(rem3[t]){
        int nx[18],col=1;bool ok=true;
        for(int i=k-1;i>=0;i--){
            nx[i]=dp[i];if(tempw[i]+t==1)continue;
            int a=1+col,b=1+dp[i];if(max(a,b)>=10){ok=false;break;}
            nx[i]=max(nx[i],a);col=max(col,b);
        }
        if(ok){
            tempw[k]=t;--rem3[t];nx[k]=1;
            gen(D,k+1,t==1?sig:2*sig+(t==2),mask|((U)(t==1)<<k),nx);
            ++rem3[t];
        }
    }
}
Lang& get(Shape z){
    auto [it,ins]=langs.try_emplace(z);
    if(ins){int dp[18]{};N=0;for(int i=0;i<3;i++){rem3[i]=z[i];N+=z[i];}gen(it->second,0,0,0,dp);}
    return it->second;
}
int n,B[16],W[16],rem[16],word[22],sol[22],limit,anchors,nodes;
U R[16];
bool capped;
struct Rule{int a,b,c;Lang *lang;const unordered_set<U> *valid;};
vector<Rule> rules;
int weight(int mask){int x=0;for(int i=0;i<n;i++)if(mask>>i&1)x+=W[i];return x;}
void low(int k,const int *w,U*block,int flip){
    int inner[22][22],outer[22],row[22];fill(outer,outer+k,1);fill(row,row+k,1);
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
            if(j>g&&(R[w[j]]>>w[g]&1)){outer[j]=max(b,acc+1);acc=max(acc,b+1);}
        }
        block[flip?k-g:g]|=ban;
    }
}
bool visit(int k){
    if(++nodes>limit){capped=true;return false;}
    if(k==22){copy(word,word+k,sol);return true;}
    U block[23]{};
    // Forbid insertion of any exclusive B vertex in a gap if the resulting
    // projection cannot be completed, even after ignoring all other classes.
    for(const Rule &r:rules){
        U mask=0;int len=0,idx[23];
        for(int i=0;i<k;i++){
            int t=word[i];idx[i]=len;
            if((r.a|r.b|r.c)>>t&1){mask|=((U)((r.b>>t)&1)<<len);++len;}
        }
        idx[k]=len;
        if(!r.valid->count(mask))return false;
        int target=0;for(int t=0;t<n;t++)if((r.b>>t&1)&&rem[t])target|=1<<t;
        if(!target)continue;
        int prev=-1;bool impossible=false;
        for(int i=0;i<=k;i++){
            int q=idx[i];
            if(q!=prev){
                U bit=1u<<q;
                U ins=(mask&(bit-1))|bit|((mask&~(bit-1))<<1);
                impossible=!r.valid->count(ins);prev=q;
            }
            if(impossible)block[i]|=target;
        }
    }
    int rev[22];reverse_copy(word,word+k,rev);low(k,word,block,0);low(k,rev,block,1);
    U allowed[16]{};int best=-1,score=10000;
    for(int t=0;t<n;t++)if(rem[t]){
        int last=k-1;while(last>=0&&word[last]!=t)--last;
        for(int g=last+1;g<=k;g++)if(!(block[g]>>t&1))allowed[t]|=1u<<g;
        int cnt=__builtin_popcount(allowed[t]);if(!cnt)return false;
        int s=32*cnt-rem[t];if(s<score){score=s;best=t;}
    }
    int t=best;--rem[t];
    for(U v=allowed[t];v;v&=v-1){
        int g=__builtin_ctz(v);
        move_backward(word+g,word+k,word+k+1);word[g]=t;
        if(visit(k+1))return true;
        move(word+g+1,word+k+1,word+g);
        if(capped)break;
    }
    ++rem[t];return false;
}
int main(){
    int anchor,nc;
    while(scanf("%d%d%d%d",&n,&anchor,&nc,&limit)==4){
        for(int i=0;i<n;i++){if(scanf("%d",&B[i])!=1)return 2;R[i]=((1u<<n)-1)^B[i];}
        for(int i=0;i<n;i++)if(scanf("%d",&W[i])!=1)return 2;
        rules.clear();
        for(int j=0;j<nc;j++){
            int s;if(scanf("%d",&s)!=1)return 2;
            int c=s&anchor,b=s^c,a=anchor^c;
            if(!c||!b||weight(s)<8||weight(anchor|s)<10)continue;
            rules.push_back({a,b,c,&get({weight(a),weight(b),weight(c)}),nullptr});
        }
        int k=0;
        for(int i=0;i<n;i++){
            rem[i]=W[i];
            if(anchor>>i&1){for(int j=0;j<W[i];j++)word[k++]=i;rem[i]=0;}
        }
        nodes=anchors=0;capped=false;bool sat=false;
        do{
            if(lexicographical_compare(word,word+k,make_reverse_iterator(word+k),make_reverse_iterator(word)))continue;
            ++anchors;
            bool ok=true;
            for(Rule &r:rules){
                int sig=0;for(int i=0;i<k;i++)sig=2*sig+((r.c>>word[i])&1);
                r.valid=&r.lang->ok[sig];
                if(r.valid->empty()){ok=false;break;}
            }
            if(ok&&visit(k)){sat=true;break;}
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
            k=sum(x for i,x in enumerate(w) if s>>i&1)
            permutations=math.factorial(k)//math.prod(math.factorial(x) for i,x in enumerate(w) if s>>i&1)
            return -k,permutations
        allg.append((bi,m,w,min(C,key=score),C))
assert len(allg)==608
with tempfile.TemporaryDirectory() as d:
    p=pathlib.Path(d)
    (p/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    data="".join(" ".join(map(str,(len(w),a,len(C),450000,*bases[bi],*w,*C)))+"\n" for bi,m,w,a,C in allg)
    start=time.monotonic()
    try:
        out=subprocess.run([str(p/"s")],input=data.encode(),capture_output=True,check=True,timeout=255).stdout
    except subprocess.TimeoutExpired as e:
        out=e.stdout or b""
    ans=[list(map(int,l.split())) for l in out.splitlines()]
    stats=Counter();hard=[]
    for (bi,m,w,a,C),(status,nodes,anchors,*word) in zip(allg,ans):
        stats[bi,status]+=1
        if status<0:hard.append((bi,m,w,a))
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
    print("nodes/anchors",sum(x[1] for x in ans),sum(x[2] for x in ans),"capped",hard)
```
