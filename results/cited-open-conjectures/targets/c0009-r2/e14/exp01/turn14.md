```python
from itertools import product, combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import networkx as nx
import numpy as np

# Exact insertion search on the 121 eleven-type graphs. Start with a red
# 13-clique, a single word up to twins. When an outsider distinguishes old
# twins, refine their occurrences in EVERY possible way before inserting it.
# A sampled pilot chooses only the insertion schedule, never a pruning rule.
G = nx.from_graph6_bytes(b"J@JGirWwdE?")
A = nx.to_numpy_array(G, nodelist=range(11), dtype=np.int16)
cl = list(nx.find_cliques(nx.complement(G)))
ranges = [(1,1),(1,4),(1,4),(1,6),(2,6),(5,6),(5,6),(1,6),(1,5),(1,1),(1,6)]
W = np.array(list(product(*(range(a,b+1) for a,b in ranges))),np.int16)
W = W[W.sum(1)==32]
D = W@A
H = (D==13).astype(np.int16)
ok = (D.max(1)==13)&((W*D).sum(1)==388)&(((H@A)*H).sum(1)==0)
for c in cl: ok &= W[:,c].sum(1)<=13
aut = [list(f[i] for i in range(11)) for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
W = sorted({min(tuple(w[p].tolist()) for p in aut) for w in W[ok]})
assert len(W)==121
adj = [sum(1<<j for j in G[i]) for i in range(11)]

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using clk=chrono::steady_clock;
using ar=array<int,11>;
using Word=array<unsigned char,33>;
using U=uint32_t;
int A[11],K=13;
ar W{};
mt19937 rng(304194);
clk::time_point deadline;
long long visits=0,refs=0,checked=0,at[34]={};
bool timeout=false,win=false;
Word answer{};
bool red(int x,int y){return !(A[x]>>y&1);}
int bit(U u){return __builtin_ctz(u);}
int rankmax(const Word&v,int n){
    int L[33],R[33],z=1;
    for(int j=0;j<n;j++){L[j]=R[j]=1;
        for(int i=j-1;i>=0;i--){
            int x=R[i],y=L[i+1];bool a=red(v[i],v[j]);
            L[i]=a?max(y,1+x):y;R[i]=a?max(x,1+y):x;z=max({z,L[i],R[i]});
        }
    }return z;
}
Word insert(const Word&w,int n,int g,int t){
    Word v=w;for(int j=n;j>g;j--)v[j]=v[j-1];v[g]=t;return v;
}
struct Tables{
    int n,L[33][33],R[33][33],P[34][34],Q[34][34];
    Tables(const Word&v,int k):n(k){
        for(int j=0;j<n;j++){
            L[j][j]=R[j][j]=1;
            for(int i=j-1;i>=0;i--){
                int x=R[i][j-1],y=L[i+1][j];bool a=red(v[i],v[j]);
                L[i][j]=a?max(y,1+x):y;R[i][j]=a?max(x,1+y):x;
            }
        }
        // P[i+1,j] ends at i on the left; Q[i+1,j] ends at j on the
        // right. Preceding vertices lie in [0,i] and [j,n), alternating.
        for(int i=0;i<n;i++)P[i+1][n]=1;
        for(int j=0;j<n;j++)Q[0][j]=1;
        for(int i=0;i<n;i++)for(int j=n-1;j>i;j--){
            int p=P[i+1][j+1],q=Q[i][j];bool a=red(v[i],v[j]);
            P[i+1][j]=a?max(p,1+q):p;Q[i+1][j]=a?max(q,1+p):q;
        }
    }
    bool gap(U reds,int g)const{
        int r=1;
        U below=reds&((U(1)<<g)-1);
        while(below){
            int i=31-__builtin_clz(below);below^=U(1)<<i;
            if(P[i+1][g]+r>K)return false;
            r=max(r,1+R[i][g-1]);
        }
        if(r>K)return false;
        r=1;
        U above=reds&~((U(1)<<g)-1);
        while(above){
            int j=bit(above);above&=above-1;
            if(Q[g][j]+r>K)return false;
            r=max(r,1+L[g][j]);
        }
        return r<=K;
    }
};
ar reps(const ar&h){
    int mask=0;for(int t=0;t<11;t++)if(h[t])mask|=1<<t;
    ar r{};
    for(int t=0;t<11;t++)if(h[t]){
        int u=0;while(!h[u]||((A[t]^A[u])&mask))u++;r[t]=u;
    }
    return r;
}
long long choose(int n,int k){
    long long v=1;for(int i=1;i<=k;i++)v=v*(n-i+1)/i;return v;
}
struct Rule{
    ar nr,one,two,need,sz;
    int n=0,t;
    long long mult=1;
    Rule(const ar&h,int letter){
        ar h1=h;h1[letter]++;ar old=reps(h);nr=reps(h1);t=nr[letter];
        one.fill(-1);two.fill(-1);need.fill(0);sz.fill(0);
        for(int i=0;i<11;i++)if(h[i]){
            int g=old[i],c=nr[i];n+=h[i];sz[g]+=h[i];
            if(one[g]<0||one[g]==c)one[g]=c;
            else{assert(two[g]<0||two[g]==c);two[g]=c;need[g]+=h[i];}
        }
        for(int g=0;g<11;g++)if(two[g]>=0)mult*=choose(sz[g],need[g]);
    }
    Word randomref(const Word&v)const{
        Word z=v;ar left=sz,a=need;
        for(int j=0;j<n;j++){
            int g=v[j];bool b=a[g]&&int(rng()%left[g])<a[g];
            z[j]=b?two[g]:one[g];left[g]--;if(b)a[g]--;
        }
        return z;
    }
};
U redbits(const Word&z,int n,int t){
    U r=0;for(int i=0;i<n;i++)if(red(z[i],t))r|=U(1)<<i;return r;
}
int firstgap(const Word&z,int n,int t){
    for(int i=n-1;i>=0;i--)if(z[i]==t)return i+1;return 0;
}
struct Plan{vector<int>seq;ar h;int seed;double score;};
Plan pilot(int seed){
    ar h{};int n=0;
    for(int t=0;t<11;t++)if(seed>>t&1){h[t]=W[t];n+=h[t];}
    assert(n==13);
    ar reps0=reps(h);Word root{};int k=0;
    for(int t=0;t<11;t++)for(int u=0;u<h[t];u++)root[k++]=reps0[t];
    vector<Word>beam{root};Plan ans{{},h,seed,0};
    double logpop=0,peak=0,total=0;
    for(;n<32;n++){
        int pick=-1;double best=1e100,growth=1;vector<Word>next;
        for(int t=0;t<11;t++)if(h[t]<W[t]){
            Rule rule(h,t);
            long long hits=0,draw=0;vector<Word>children;
            for(const Word&v:beam){
                Tables tab(v,n);int reps=rule.mult==1?1:6;
                for(int s=0;s<reps;s++){
                    auto z=rule.randomref(v);int first=firstgap(z,n,rule.t);
                    U rb=redbits(z,n,rule.t);draw++;
                    for(int g=first;g<=n;g++)if(tab.gap(rb,g)){
                        hits++;
                        if(children.size()<24)children.push_back(insert(z,n,g,rule.t));
                        else{long long j=rng()%hits;if(j<24)children[j]=insert(z,n,g,rule.t);}
                    }
                }
            }
            double ratio=rule.mult*(hits+.35)/(draw+.35);
            double merit=log(ratio)+.08*log(double(rule.mult));
            if(merit<best){best=merit;pick=t;growth=ratio;next=move(children);}
        }
        ans.seq.push_back(pick);h[pick]++;logpop+=log(growth);
        peak=max(peak,logpop);total+=max(0.,logpop);
        if(next.empty()){
            // This is just a pilot. Finish the schedule deterministically;
            // the actual DFS will still enumerate every refinement.
            while(ans.seq.size()<19){
                long long best=1LL<<60;int t0=-1;
                for(int t=0;t<11;t++)if(h[t]<W[t]){
                    Rule r(h,t);long long cost=r.mult*(1+r.n)/(1+h[t]);
                    if(cost<best){best=cost;t0=t;}
                }
                ans.seq.push_back(t0);h[t0]++;
            }
            break;
        }
        beam.swap(next);
    }
    ans.score=peak+.025*total;return ans;
}
vector<Rule>rules;
void dfs(const Word&v,int dep);
void refine(const Rule&r,const Tables&tab,const Word&v,Word&z,
            const array<U,11>&occ,int g,int dep){
    if(timeout||win)return;
    while(g<11&&r.two[g]<0)g++;
    if(g==11){
        if((++refs&8191)==0 && clk::now()>deadline){timeout=true;return;}
        U rb=redbits(z,r.n,r.t);int first=firstgap(z,r.n,r.t);
        for(int k=first;k<=r.n;k++)if(tab.gap(rb,k)){
            Word child=insert(z,r.n,k,r.t);
            dfs(child,dep+1);if(timeout||win)return;
        }
        return;
    }
    int pos[32],l=0;
    for(U q=occ[g];q;q&=q-1)pos[l++]=bit(q);
    int c=r.need[g];U mask=(U(1)<<c)-1,stop=U(1)<<l;
    while(mask<stop){
        for(int i=0;i<l;i++)z[pos[i]]=(mask>>i&1)?r.two[g]:r.one[g];
        refine(r,tab,v,z,occ,g+1,dep);
        if(timeout||win)return;
        U a=mask&-mask,b=mask+a;mask=b|(((b^mask)/a)>>2);
    }
}
void dfs(const Word&v,int dep){
    visits++;at[13+dep]++;
    if(dep==19){assert(rankmax(v,32)<=K);win=true;answer=v;return;}
    if((visits&4095)==0&&clk::now()>deadline){timeout=true;return;}
    const Rule&r=rules[dep];Tables tab(v,r.n);Word z=v;array<U,11>occ{};
    for(int j=0;j<r.n;j++){occ[v[j]]|=U(1)<<j;z[j]=r.one[v[j]];}
    refine(r,tab,v,z,occ,0,dep);
}
int main(int argc,char**argv){
    for(int&a:A)cin>>a;
    for(int&a:W)cin>>a;
    int nc;cin>>nc;vector<int>seeds(nc);for(int&c:seeds)cin>>c;
    // Test the insertion predicate against a fresh full DP on random
    // words. The old word is valid at its attained cap; a newly forbidden
    // traversal therefore has to use the inserted vertex.
    for(int i=0;i<500;i++){
        Word v{};int n=1+rng()%31;
        for(int j=0;j<n;j++)v[j]=rng()%11;
        int t=rng()%11;K=rankmax(v,n);Tables tab(v,n);auto rb=redbits(v,n,t);
        for(int g=0;g<=n;g++){
            assert(tab.gap(rb,g)==(rankmax(insert(v,n,g,t),n+1)<=K));checked++;
        }
    }
    K=13;Plan best;best.score=1e100;
    for(int c:seeds)for(int rep=0;rep<2;rep++){
        auto p=pilot(c);if(p.score<best.score)best=p;
    }
    auto h=best.h;ar q=reps(h);Word root{};int n=0;
    for(int t=0;t<11;t++)for(int j=0;j<h[t];j++)root[n++]=q[t];
    for(int t:best.seq){rules.emplace_back(h,t);h[t]++;}
    assert(n==13&&h==W&&rules.size()==19);
    deadline=clk::now()+chrono::milliseconds(atoi(argv[1]));
    dfs(root,0);
    cout<<(win?"SAT":timeout?"OPEN":"UNSAT")<<" seed "<<best.seed<<" schedule";
    for(int t:best.seq)cout<<" "<<t;
    cout<<" nodes "<<visits<<" refinements "<<refs<<" gap controls "<<checked<<" depth counts";
    for(int n=13;n<=32;n++)cout<<" "<<at[n];cout<<endl;
    if(win){cout<<"word";for(int t:answer)cout<<" "<<t;cout<<endl;}
}
'''
with TemporaryDirectory(prefix="twininsert194-") as tmp:
    path=Path(tmp);(path/"test.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"test.cpp"),"-o",str(path/"test")],check=True)
    start=monotonic();closed=[];limited=[]
    for i in dict.fromkeys([3,104,72,4,123,80,40,89,85]+list(range(3,124))):
        remaining=248-(monotonic()-start)
        if remaining<3:break
        w=W[i-3]
        seeds=[sum(1<<j for j in c) for c in cl if sum(w[j] for j in c)==13]
        ms=int(1000*min(remaining-1,24))
        p=subprocess.run([str(path/"test"),str(ms)],
                         input=" ".join(map(str,[*adj,*w,len(seeds),*seeds])),
                         text=True,capture_output=True,check=True,timeout=ms/1000+12)
        lines=p.stdout.splitlines();status=lines[0].split()[0]
        print("case",i,w,lines[0],flush=True)
        if status=="SAT":
            v=list(map(int,lines[1].split()[1:]))
            assert tuple(v.count(t) for t in range(11))==w
            B=lambda i,j:(adj[v[i]]>>v[j])&1
            L,R={},{}
            for j in range(32):
                L[j,j]=R[j,j]=1
                for a in reversed(range(j)):
                    x,y=R[a,j-1],L[a+1,j]
                    L[a,j],R[a,j]=(y,x) if B(a,j) else (max(y,x+1),max(x,1+y))
            ranks=max(L.values()),max(R.values())
            tri=sum(B(a,b)&B(a,c)&B(b,c) for a,b,c in combinations(range(32),3))
            mask=sum(B(a,b)<<k for k,(a,b) in enumerate(combinations(range(32),2)))
            assert max(ranks)<=13 and tri==0 and mask.bit_count()==194
            print("COUNTEREXAMPLE:",hex(mask),"ranks",ranks,"blue triangles",tri,"of 4960",
                  "ordered types",v,flush=True)
            break
        (closed if status=="UNSAT" else limited).append(i)
    print("New whole-graph exclusions:",closed,"time-limited:",limited,flush=True)
```
