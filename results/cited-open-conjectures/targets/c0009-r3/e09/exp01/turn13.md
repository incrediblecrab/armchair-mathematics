```python
import itertools as I, math, pathlib, subprocess, tempfile, time
from collections import Counter
import networkx as nx

bases=[
(24,20,10,5,3),(224,208,168,84,42,21,11,7),(448,416,336,304,140,74,37,19,15),
(896,832,672,400,584,324,178,77,43,23),(1792,1216,1696,1360,680,340,554,278,169,85,15),
(1920,1856,1696,1360,680,340,170,85,43,23,15),(3840,3712,3392,3264,2848,1232,556,298,149,83,47,31),
(15872,15616,14976,13632,10912,5456,2728,1364,682,341,171,87,47,31)]
override={
(1,4,4,2,2,2,2,5):224,
(1,1,2,4,4,1,1,1,1,3,3):1360,(1,1,2,4,4,2,1,1,1,2,3):680,
(1,1,2,4,4,2,1,1,2,2,2):340,(1,1,2,4,4,2,1,2,1,1,3):680,
(1,1,3,4,1,1,3,2,1,1,4):1360,(1,1,3,4,2,1,2,2,1,1,4):1360,
(1,2,4,1,1,4,2,1,2,2,2):340,(1,1,2,4,2,1,4,3,1,1,2):85,
(1,1,2,4,4,1,2,3,1,1,2):85}
def graphs(adj):
    n=len(adj)
    G=nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from((i,j) for i,j in I.combinations(range(n),2) if adj[i]>>j&1)
    C=sorted(sum(1<<i for i in c) for c in nx.find_cliques(nx.complement(G)))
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

# Audit all order exclusions. The gap heuristic ONLY selects a branching
# type and suggests where to look for paths. It cannot exclude a gap.
# Every path-based rejection, including in generating projected languages,
# must pass the separate sorted-ten-set checker.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned;
using S=array<int,3>;
constexpr U ONE=1u<<22,MASK=ONE-1;
long long tabwit=0,gapwit=0,miss=0,nodes=0,anchors=0;
void verify(const int*w,U mask,const U*red){
    if(__builtin_popcount(mask)!=10)abort();
    int v[10],P[]={0,9,1,8,2,7,3,6,4,5};
    for(int i=0;i<10;i++){v[i]=w[__builtin_ctz(mask)];mask&=mask-1;}
    for(int z=0;z<2;z++){
        bool ok=true;
        for(int i=0;i<9;i++){
            int a=P[i],b=P[i+1];if(z){a=9-a;b=9-b;}
            if(!(red[v[a]]>>v[b]&1)){ok=false;break;}
        }
        if(ok)return;
    }
    abort();
}
U append(const int*w,int k,const U*red,const U*row,U*nx){
    U single=ONE+(1u<<k),col=single;
    for(int i=k-1;i>=0;i--){
        nx[i]=row[i];if(!(red[w[k]]>>w[i]&1))continue;
        U a=col+ONE+(1u<<i),b=row[i]+single;
        if(a>=10*ONE)return a&MASK;
        if(b>=10*ONE)return b&MASK;
        nx[i]=max(nx[i],a);col=max(col,b);
    }
    nx[k]=single;return 0;
}
bool actualBad(const int*w,int k,const U*red){
    U rows[2][22];
    for(int j=0;j<k;j++){
        U witness=append(w,j,red,rows[j&1],rows[1-(j&1)]);
        if(witness){verify(w,witness,red);++gapwit;return true;}
    }
    return false;
}
struct Lang{unordered_set<U> valid[512];};
map<S,Lang> tables;
int pword[18],pr[3],N;
const U projRed[]={5,6,7};
void deletions(Lang&L,int sig,U mask){
    if(!L.valid[sig].insert(mask).second)return;
    for(U v=mask;v;v&=v-1){
        U b=v&-v;
        deletions(L,sig,(mask&(b-1))|((mask>>1)&~(b-1)));
    }
}
void tab(Lang&L,int k,int sig,U mask,const U*row){
    if(k==N){deletions(L,sig,mask);return;}
    for(int t=0;t<3;t++)if(pr[t]){
        pword[k]=t;U nx[18],bad=append(pword,k,projRed,row,nx);
        if(bad){verify(pword,bad,projRed);++tabwit;continue;}
        --pr[t];tab(L,k+1,t==1?sig:2*sig+(t==2),mask|((U)(t==1)<<k),nx);++pr[t];
    }
}
Lang& table(S shape){
    auto [it,ins]=tables.try_emplace(shape);
    if(ins){N=0;for(int i=0;i<3;i++){pr[i]=shape[i];N+=pr[i];}U dp[18]{};tab(it->second,0,0,0,dp);}
    return it->second;
}
int n,W[16],rem[16],w[22],sol[22],A,k0;
U red[16];
struct Rule{int b,c;Lang*L;const unordered_set<U>*V;};
vector<Rule> rules;
int wt(int s){int k=0;for(int i=0;i<n;i++)if(s>>i&1)k+=W[i];return k;}
void rule(int b,int c){
    if(!b||!c||wt(A|b)<10)return;
    assert(!(b&A)&&!(c&~A)&&wt(b|c)<=9&&wt(A)==9);
    for(int i=0;i<n;i++)if((b|c)>>i&1)assert(((b|c)&~red[i])==0);
    for(auto &r:rules)if(r.b==b&&r.c==c)return;
    rules.push_back({b,c,&table({wt(A^c),wt(b),wt(c)}),nullptr});
}
void hints(int k,const int*v,U*block,bool flip){
    int in[22][22],out[22],row[22];fill(out,out+k,1);fill(row,row+k,1);
    for(int j=0;j<k;j++){
        int col=1;
        for(int i=j-1;i>=0;i--){
            if(red[v[i]]>>v[j]&1){
                int a=1+col,b=1+row[i];row[i]=max(row[i],a);col=max(col,b);
            }
            in[i][j]=col;
        }
        in[j][j]=1;
    }
    for(int g=0;g<k;g++){
        U ban=0,seen[10]{};int acc=1;
        for(int j=k-1;j>=g;j--){
            U r=red[v[j]];
            int a=in[g][j],b=out[j];
            if(a>=9||b>=9)ban|=r;else ban|=r&seen[9-a];
            for(int q=1;q<=min(8,b);q++)seen[q]|=r;
            if(j>g&&(red[v[j]]>>v[g]&1)){out[j]=max(b,acc+1);acc=max(acc,b+1);}
        }
        block[flip?k-g:g]|=ban;
    }
}
bool search(int k){
    ++nodes;
    if(k==22){
        if(actualBad(w,k,red))return false;
        copy(w,w+k,sol);return true;
    }
    U block[23]{};
    for(auto &r:rules){
        int target=0;for(int t=0;t<n;t++)if((r.b>>t&1)&&rem[t])target|=1<<t;
        if(!target)continue;
        U mask=0;int len=0,idx[23];
        for(int i=0;i<k;i++){
            int t=w[i];idx[i]=len;
            if((r.b|A)>>t&1){mask|=(U)((r.b>>t)&1)<<len;++len;}
        }
        idx[k]=len;
        if(!r.V->count(mask))return false;
        for(int g=0;g<=k;g++){
            U b=1u<<idx[g];
            if(!r.V->count((mask&(b-1))|b|((mask&~(b-1))<<1)))block[g]|=target;
        }
    }
    U hint[23]{};int rev[22];reverse_copy(w,w+k,rev);hints(k,w,hint,false);hints(k,rev,hint,true);
    int best=-1,score=10000;U tryGaps=0;
    for(int t=0;t<n;t++)if(rem[t]){
        int last=k-1;while(last>=0&&w[last]!=t)--last;
        U gaps=0;int nh=0;
        for(int g=last+1;g<=k;g++)if(!(block[g]>>t&1)){
            gaps|=1u<<g;nh+=!(hint[g]>>t&1);
        }
        if(!gaps)return false;
        int s=32*nh-rem[t];if(s<score){score=s;best=t;tryGaps=gaps;}
    }
    int t=best;--rem[t];
    for(U v=tryGaps;v;v&=v-1){
        int g=__builtin_ctz(v);
        move_backward(w+g,w+k,w+k+1);w[g]=t;
        bool hinted=hint[g]>>t&1;
        if(!hinted||!actualBad(w,k+1,red)){
            if(hinted)++miss;
            if(search(k+1))return true;
        }
        move(w+g+1,w+k+1,w+g);
    }
    ++rem[t];return false;
}
int main(){
    int nc;
    while(scanf("%d%d%d",&n,&A,&nc)==3){
        for(int i=0;i<n;i++){
            unsigned b;if(scanf("%u",&b)!=1)return 2;red[i]=((1u<<n)-1)^b;
            if(A>>i&1)assert(!(b&A));
        }
        for(int i=0;i<n;i++)if(scanf("%d",&W[i])!=1)return 2;
        long long oldtab=tabwit;
        rules.clear();
        for(int j=0;j<nc;j++){int s;if(scanf("%d",&s)!=1)return 2;if(wt(s)>=8)rule(s&~A,s&A);}
        for(int t=0;t<n;t++)if(!(A>>t&1))rule(1<<t,A&red[t]);
        k0=0;
        for(int i=0;i<n;i++){rem[i]=W[i];if(A>>i&1){for(int j=0;j<W[i];j++)w[k0++]=i;rem[i]=0;}}
        assert(k0==9);
        bool sat=false;nodes=anchors=gapwit=miss=0;
        do{
            if(lexicographical_compare(w,w+k0,make_reverse_iterator(w+k0),make_reverse_iterator(w)))continue;
            ++anchors;bool viable=true;
            for(auto &r:rules){
                int sig=0;for(int i=0;i<k0;i++)sig=2*sig+((r.c>>w[i])&1);
                r.V=&r.L->valid[sig];if(r.V->empty()){viable=false;break;}
            }
            if(viable&&search(k0)){sat=true;break;}
        }while(next_permutation(w,w+k0));
        printf("%d %lld %lld %lld %lld %lld",sat,nodes,anchors,tabwit-oldtab,gapwit,miss);
        if(sat)for(int t:sol)printf(" %d",t);
        puts("");fflush(stdout);
        if(sat)return 0;
    }
}
'''
allg=[]
for bi,adj in enumerate(bases):
    C,items=graphs(adj)
    for m,w in items:
        def score(s):
            weights=[x for i,x in enumerate(w) if s>>i&1]
            return -sum(weights),math.factorial(sum(weights))//math.prod(map(math.factorial,weights))
        A=override.get(w,min(C,key=score))
        assert A in C
        allg.append((bi,m,w,A,C))
assert len(allg)==608
data="".join(" ".join(map(str,(len(w),A,len(C),*bases[bi],*w,*C)))+"\n" for bi,m,w,A,C in allg)
with tempfile.TemporaryDirectory() as d:
    p=pathlib.Path(d)
    (p/"audit.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"audit.cpp"),"-o",str(p/"audit")],check=True)
    t=time.monotonic()
    try:
        out=subprocess.run([str(p/"audit")],input=data.encode(),capture_output=True,check=True,timeout=255).stdout
    except subprocess.TimeoutExpired as e:
        out=e.stdout or b""
    ans=[list(map(int,l.split())) for l in out.splitlines()]
    print("checked graphs",len(ans),"by (edges,sat)",sorted(Counter((m,a[0]) for (_,m,*_),a in zip(allg,ans)).items()))
    print("nodes / anchor words / verified template witnesses / verified gap witnesses / unfounded hints tried anyway",
          [sum(r[i] for r in ans) for i in range(1,6)],"seconds",round(time.monotonic()-t,2))
    if ans and ans[-1][0]:
        word=ans[-1][6:];bi,m,w,_,_=allg[len(ans)-1];adj=bases[bi]
        E={(i,j) for i,j in I.combinations(range(22),2) if adj[word[i]]>>word[j]&1}
        def blue(i,j):return (min(i,j),max(i,j)) in E
        tri=sum(blue(i,j) and blue(i,k) and blue(j,k) for i,j,k in I.combinations(range(22),3))
        cnt=[0,0];P=(0,9,1,8,2,7,3,6,4,5)
        for S in I.combinations(range(22),10):
            for h,T in enumerate((S,S[::-1])):
                cnt[h]+=all(not blue(T[a],T[b]) for a,b in zip(P,P[1:]))
        print("word",word,"ordered blue edges",sorted(E),"blue triangles",tri,"red paths",cnt)
        assert Counter(word)==dict(enumerate(w)) and len(E)==m and tri==0 and cnt==[0,0]
```
