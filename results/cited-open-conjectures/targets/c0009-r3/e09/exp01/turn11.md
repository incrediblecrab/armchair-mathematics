```python
import itertools as I, math, pathlib, subprocess, tempfile, time
from collections import Counter
import networkx as nx

bases = {
    1:(224,208,168,84,42,21,11,7),
    5:(1920,1856,1696,1360,680,340,170,85,43,23,15)
}
hard = [
    (1,93,(1,4,4,2,2,2,2,5)),
    (5,91,(1,1,2,4,4,1,1,1,1,3,3)),
    (5,91,(1,1,2,4,4,2,1,1,1,2,3)),
    (5,91,(1,1,2,4,4,2,1,1,2,2,2)),
    (5,91,(1,1,2,4,4,2,1,2,1,1,3)),
    (5,91,(1,1,3,4,1,1,3,2,1,1,4)),
    (5,91,(1,1,3,4,2,1,2,2,1,1,4)),
    (5,91,(1,2,4,1,1,4,2,1,2,2,2)),
    (5,92,(1,1,2,4,2,1,4,3,1,1,2)),
    (5,92,(1,1,2,4,4,1,2,3,1,1,2))
]
src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned;
using S=array<int,3>;
struct Lang{unordered_set<U> ok[512];};
map<S,Lang> langs;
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
Lang& get(S z){
    auto [it,ins]=langs.try_emplace(z);
    if(ins){int dp[18]{};N=0;for(int i=0;i<3;i++){rem3[i]=z[i];N+=z[i];}gen(it->second,0,0,0,dp);}
    return it->second;
}
int n,B[16],W[16],rem[16],word[22],sol[22],anchor,nc,C[128],k0;
long long limit,nodes,anchors,viable;
U R[16];
bool capped;
struct Rule{int a,b,c;Lang *lang;const unordered_set<U> *valid;};
vector<Rule> rules;
int wt(int mask){int x=0;for(int i=0;i<n;i++)if(mask>>i&1)x+=W[i];return x;}
void setup(int A){
    anchor=A;rules.clear();
    auto insert=[&](int b,int c){
        if(!b||!c||wt(anchor|b)<10)return;
        for(auto &r:rules)if(r.b==b&&r.c==c)return;
        int a=anchor^c;
        rules.push_back({a,b,c,&get({wt(a),wt(b),wt(c)}),nullptr});
    };
    for(int j=0;j<nc;j++)if(wt(C[j])>=8)insert(C[j]&~A,C[j]&A);
    for(int t=0;t<n;t++)if(!(A>>t&1))insert(1<<t,A&~B[t]);
    k0=0;
    for(int t=0;t<n;t++){
        rem[t]=W[t];
        if(A>>t&1){for(int j=0;j<W[t];j++)word[k0++]=t;rem[t]=0;}
    }
}
bool signature(){
    for(Rule &r:rules){
        int sig=0;for(int i=0;i<k0;i++)sig=2*sig+((r.c>>word[i])&1);
        r.valid=&r.lang->ok[sig];
        if(r.valid->empty())return false;
    }
    return true;
}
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
bool domains(int k,U*allowed){
    U block[23]{};
    for(const Rule &r:rules){
        U mask=0;int len=0,idx[23];
        int target=0;for(int t=0;t<n;t++)if((r.b>>t&1)&&rem[t])target|=1<<t;
        if(!target)continue;
        for(int i=0;i<k;i++){
            int t=word[i];idx[i]=len;
            if((r.a|r.b|r.c)>>t&1){mask|=((U)((r.b>>t)&1)<<len);++len;}
        }
        idx[k]=len;
        if(!r.valid->count(mask))return false;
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
    for(int t=0;t<n;t++)if(rem[t]){
        int last=k-1;while(last>=0&&word[last]!=t)--last;
        for(int g=last+1;g<=k;g++)if(!(block[g]>>t&1))allowed[t]|=1u<<g;
        if(!allowed[t])return false;
    }
    return true;
}
bool visit(int k){
    if(++nodes>limit){capped=true;return false;}
    if(k==22){copy(word,word+k,sol);return true;}
    U allowed[16]{};if(!domains(k,allowed))return false;
    int best=-1,score=10000;
    for(int t=0;t<n;t++)if(rem[t]){
        int s=32*__builtin_popcount(allowed[t])-rem[t];
        if(s<score){score=s;best=t;}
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
    while(scanf("%d%d%lld",&n,&nc,&limit)==3){
        for(int i=0;i<n;i++){if(scanf("%d",&B[i])!=1)return 2;R[i]=((1u<<n)-1)^B[i];}
        for(int i=0;i<n;i++)if(scanf("%d",&W[i])!=1)return 2;
        for(int j=0;j<nc;j++)if(scanf("%d",&C[j])!=1)return 2;
        long long bestCost=1ll<<60;int bestAnchor=-1;
        for(int j=0;j<nc;j++)if(wt(C[j])==9){
            setup(C[j]);long long cost=0;
            do{
                if(lexicographical_compare(word,word+k0,make_reverse_iterator(word+k0),make_reverse_iterator(word)))continue;
                if(signature()){
                    U allowed[16]{};
                    if(domains(k0,allowed)){
                        int small=99;for(int t=0;t<n;t++)if(rem[t])small=min(small,__builtin_popcount(allowed[t]));
                        cost+=small*small;
                    }
                }
                if(cost>=bestCost)break;
            }while(next_permutation(word,word+k0));
            if(cost<bestCost){bestCost=cost;bestAnchor=C[j];}
        }
        if(bestAnchor<0)return 3;
        setup(bestAnchor);nodes=anchors=viable=0;capped=false;bool sat=false;
        do{
            if(lexicographical_compare(word,word+k0,make_reverse_iterator(word+k0),make_reverse_iterator(word)))continue;
            ++anchors;
            if(signature()){++viable;if(visit(k0)){sat=true;break;}}
            if(capped)break;
        }while(next_permutation(word,word+k0));
        printf("%d %lld %lld %lld %d %lld",sat?1:capped?-1:0,nodes,anchors,viable,bestAnchor,bestCost);
        if(sat)for(int t:sol)printf(" %d",t);
        puts("");fflush(stdout);
        if(sat)return 0;
    }
}
'''
data=[]
for bi,m,w in hard:
    adj=bases[bi]
    G=nx.Graph()
    G.add_nodes_from(range(len(adj)))
    G.add_edges_from((i,j) for i,j in I.combinations(range(len(adj)),2) if not (adj[i]>>j&1))
    C=sorted(sum(1<<i for i in c) for c in nx.find_cliques(G))
    data.append(" ".join(map(str,(len(w),len(C),8500000,*adj,*w,*C))))
start=time.monotonic()
with tempfile.TemporaryDirectory() as d:
    p=pathlib.Path(d)
    (p/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    try:
        out=subprocess.run([str(p/"s")],input=("\n".join(data)+"\n").encode(),capture_output=True,check=True,timeout=240).stdout
    except subprocess.TimeoutExpired as e:
        out=e.stdout or b""
    ans=[list(map(int,l.split())) for l in out.splitlines()]
    for idx,((bi,m,w),(status,nodes,anchors,viable,anchor,cost,*word)) in enumerate(zip(hard,ans)):
        print(idx,"basis/edges",bi,m,"status",status,"nodes",nodes,"anchor",anchor,"anchor words/signature-compatible",anchors,viable)
        if status==1:
            adj=bases[bi]
            assert Counter(word)==dict(enumerate(w))
            E={(i,j) for i,j in I.combinations(range(22),2) if adj[word[i]]>>word[j]&1}
            def blue(i,j):return (min(i,j),max(i,j)) in E
            tri=sum(blue(i,j) and blue(i,k) and blue(j,k) for i,j,k in I.combinations(range(22),3))
            counts=[0,0];P=(0,9,1,8,2,7,3,6,4,5)
            for S in I.combinations(range(22),10):
                for h,T in enumerate((S,S[::-1])):
                    counts[h]+=all(not blue(T[a],T[b]) for a,b in zip(P,P[1:]))
            print("WORD",word,"BLUE EDGES",sorted(E),"blue triangles",tri,"red traversals",counts)
            assert len(E)==m and tri==0 and counts==[0,0]
    print("returned",len(ans),"exhausted",sum(x[0]==0 for x in ans),"seconds",round(time.monotonic()-start,2))
```
