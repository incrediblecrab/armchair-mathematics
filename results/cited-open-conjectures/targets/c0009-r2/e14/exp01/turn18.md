```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import networkx as nx
import numpy as np

# Exhaust edit balls across all eleven-type profiles. First delete a hitting
# set of the seed's forbidden 14-subsets. Then insert the missing letters
# at ALL feasible gaps, checking the exact rank cap after each insertion.
seed = (4,0,4,6,1,6,4,6,1,6,3,3,6,3,4,10,3,9,7,10,10,7,5,7,5,7,5,7,5,2,8,5)
G = nx.from_graph6_bytes(b"J@JGirWwdE?")
A = nx.to_numpy_array(G, nodelist=range(11), dtype=np.int16)
cl = list(nx.find_cliques(nx.complement(G)))
ran = [(1,1),(1,4),(1,4),(1,6),(2,6),(5,6),(5,6),(1,6),(1,5),(1,1),(1,6)]
W = np.array(list(product(*(range(a,b+1) for a,b in ran))),np.int16)
W = W[W.sum(1)==32]
D = W@A
H = (D==13).astype(np.int16)
keep = (D.max(1)==13)&((W*D).sum(1)==388)&(((H@A)*H).sum(1)==0)
for c in cl: keep &= W[:,c].sum(1)<=13
aut = [tuple(f[i] for i in range(11))
       for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
def orbit(w):
    return {tuple(w[i] for i in p) for p in aut}
canonical = sorted({min(orbit(tuple(map(int,w)))) for w in W[keep]})
profiles = sorted(set.union(*(orbit(w) for w in canonical)))
assert len(canonical)==121

@lru_cache(None)
def longest(i,j):
    if A[seed[i],seed[j]]: return 0
    return max([2]+[1+longest(j,k) for k in range(min(i,j)+1,max(i,j))])
paths=[]
def extend(p):
    if len(p)==14:
        paths.append(p)
        return
    i,j=p[-2:]
    for k in range(min(i,j)+1,max(i,j)):
        # j,k,... overlaps the old path in j only: need 15-len(p),
        # not 16-len(p), vertices in this continuation.
        if longest(j,k)>=15-len(p): extend(p+(k,))
for i in range(32):
    for j in range(32):
        if i!=j and longest(i,j)>=14: extend((i,j))
assert Counter(p[0]>p[1] for p in paths)=={True:29,False:47}
hits=sorted({sum(1<<j for j in p) for p in paths})
tour=tuple(x for t in range(7) for x in (t,13-t))
for p in paths:
    sub=sorted(p)
    assert p==tuple(sub[t if p[0]<p[1] else 13-t] for t in tour)
print("Reconstructed",len(paths),"oriented forbidden traversals on",len(hits),
      "distinct 14-subsets; labeled target profiles",len(profiles),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using clk=chrono::steady_clock;
using U=uint32_t;using V=uint64_t;
using Word=array<uint8_t,32>;using Counts=array<uint8_t,11>;
int A[11],cap=13;
Word seed{},answer{};
vector<U>bad;
vector<Counts>prof;
struct Key{V a,b;bool operator==(const Key&q)const{return a==q.a&&b==q.b;}};
struct Hash{size_t operator()(const Key&k)const{
    V z=k.a^(k.b+0x9e3779b97f4a7c15ULL+(k.a<<6)+(k.a>>2));
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);
}};
Key pack(const Word&v,int n){
    V a=0,b=0;for(int i=0;i<min(n,16);i++)a=(a<<4)|v[i];
    for(int i=16;i<n;i++)b=(b<<4)|v[i];return {a,b};
}
unordered_set<Key,Hash> seen[33];
size_t stored=0;
long long visits=0,expanded=0,none=0,n31=0,allmasks=0,hitting=0;
bool timed=false,found=false;
clk::time_point deadline;
bool red(int a,int b){return !(A[a]>>b&1);}
int rankmax(const Word&v,int n){
    int L[32],R[32],z=1;
    for(int j=0;j<n;j++){L[j]=R[j]=1;
        for(int i=j-1;i>=0;i--){
            int x=R[i],y=L[i+1];bool a=red(v[i],v[j]);
            L[i]=a?max(y,1+x):y;R[i]=a?max(x,1+y):x;z=max({z,L[i],R[i]});
        }
    }return z;
}
Word insert(const Word&v,int n,int pos,int t){
    Word u=v;for(int j=n;j>pos;j--)u[j]=u[j-1];u[pos]=t;return u;
}
struct Tables{
    int L[32][32],R[32][32],P[33][33],Q[33][33];
    Tables(const Word&v,int n){
        for(int j=0;j<n;j++){L[j][j]=R[j][j]=1;
            for(int i=j-1;i>=0;i--){
                int x=R[i][j-1],y=L[i+1][j];bool a=red(v[i],v[j]);
                L[i][j]=a?max(y,1+x):y;R[i][j]=a?max(x,1+y):x;
            }
        }
        for(int i=0;i<n;i++)P[i+1][n]=Q[0][i]=1;
        for(int i=0;i<n;i++)for(int j=n-1;j>i;j--){
            int p=P[i+1][j+1],q=Q[i][j];bool a=red(v[i],v[j]);
            P[i+1][j]=a?max(p,1+q):p;Q[i+1][j]=a?max(q,1+p):q;
        }
    }
    bool gap(U reds,int g)const{
        int r=1;U mask=(U(1)<<g)-1,u=reds&mask;
        while(u){int i=31-__builtin_clz(u);u^=U(1)<<i;
            if(P[i+1][g]+r>cap)return false;
            r=max(r,1+R[i][g-1]);
        }
        if(r>cap)return false;
        r=1;u=reds&~mask;
        while(u){int j=__builtin_ctz(u);u&=u-1;
            if(Q[g][j]+r>cap)return false;
            r=max(r,1+L[g][j]);
        }
        return r<=cap;
    }
};
struct Targets{int types=0;vector<int>needs;};
unordered_map<V,Targets>cache;
const Targets& targets(const Counts&c){
    V key=0;for(int j=0;j<11;j++)key=(key<<4)|c[j];
    auto it=cache.find(key);if(it!=cache.end())return it->second;
    Targets z;
    for(const auto&w:prof){
        int need=0;
        for(int t=0;t<11;t++){
            if(c[t]>w[t]){need=-1;break;}
            if(c[t]<w[t])need|=1<<t;
        }
        if(need<0)continue;
        z.types|=need;z.needs.push_back(need);
    }
    sort(z.needs.begin(),z.needs.end());
    z.needs.erase(unique(z.needs.begin(),z.needs.end()),z.needs.end());
    return cache.emplace(key,move(z)).first->second;
}
void dfs(const Word&v,int n,Counts&c){
    if(((++visits&4095)==0)&&clk::now()>deadline){timed=true;return;}
    if(n==32){assert(rankmax(v,n)<=cap);found=true;answer=v;return;}
    Key k=pack(v,n);
    if(stored<650000){
        if(!seen[n].insert(k).second)return;
        stored++;
    }else if(seen[n].count(k))return;
    const auto&z=targets(c);
    if(!z.types)return;
    expanded++;if(n==31)n31++;
    Tables tab(v,n);U dom[11]={};int dead=0,sz[11]={};
    for(int ts=z.types;ts;ts&=ts-1){
        int t=__builtin_ctz((unsigned)ts);U rb=0;
        for(int i=0;i<n;i++)if(red(t,v[i]))rb|=U(1)<<i;
        for(int g=0;g<=n;g++)if((!g||v[g-1]!=t)&&tab.gap(rb,g))dom[t]|=U(1)<<g;
        if(!dom[t])dead|=1<<t;sz[t]=__builtin_popcount(dom[t]);
    }
    // For each profile it suffices to insert ONE required type, chosen
    // freely: any full avoiding extension has an avoiding such subword.
    // Profiles with the same set of missing types share this branch.
    int next=0;
    for(int need:z.needs)if(!(need&dead)&&!(need&next)){
        int t0=-1;
        for(int q=need;q;q&=q-1){int t=__builtin_ctz((unsigned)q);
            if(t0<0||sz[t]<sz[t0])t0=t;}
        assert(t0>=0);next|=1<<t0;
    }
    if(!next){none++;return;}
    for(;next;next&=next-1){int t=__builtin_ctz((unsigned)next);c[t]++;
        for(U gs=dom[t];gs;gs&=gs-1){
            int g=__builtin_ctz(gs);
            dfs(insert(v,n,g,t),n+1,c);if(timed||found)return;
        }c[t]--;
    }
}
int main(){
    for(int&i:A)cin>>i;for(auto&i:seed){int v;cin>>v;i=v;}
    int np,nb;cin>>np>>nb;
    prof.resize(np);for(auto&w:prof)for(auto&c:w){int x;cin>>x;c=x;}
    bad.resize(nb);for(auto&m:bad)cin>>m;
    mt19937 rng(170194);int controls=0;
    for(int k=0;k<200;k++){
        int n=1+rng()%31,t=rng()%11;Word v{};U rb=0;
        for(int i=0;i<n;i++){v[i]=rng()%11;if(red(t,v[i]))rb|=U(1)<<i;}
        cap=rankmax(v,n);Tables tab(v,n);
        for(int g=0;g<=n;g++){
            assert(tab.gap(rb,g)==(rankmax(insert(v,n,g,t),n+1)<=cap));controls++;
        }
    }
    cap=13;cout<<"Exact gap controls "<<controls<<endl;
    deadline=clk::now()+chrono::seconds(247);
    for(int d=0;d<=12;d++){
        long long old=allmasks,hit=hitting,nodes=expanded,c31=n31;
        V end=V(1)<<32,mask=(V(1)<<d)-1;
        do{
            if(((++allmasks&32767)==0)&&clk::now()>deadline){timed=true;break;}
            bool ok=true;for(U b:bad)if(!(b&mask)){ok=false;break;}
            if(ok){
                hitting++;Counts c{};Word v{};int n=0;
                for(int i=0;i<32;i++)if(!(mask>>i&1)){v[n++]=seed[i];c[seed[i]]++;}
                if(hitting<200)assert(rankmax(v,n)<=13);
                dfs(v,n,c);
                if(found||timed)break;
            }
            if(!d)break;
            V a=mask&-mask,b=mask+a;mask=b|(((b^mask)/a)>>2);
        }while(mask<end);
        cout<<"radius "<<d<<" "<<(found?"SAT":timed?"OPEN":"UNSAT")
            <<" deletion sets "<<allmasks-old<<" hitting "<<hitting-hit<<" expanded "
            <<expanded-nodes<<" viable-profile length-31 expansions "<<n31-c31
            <<" total memoized "<<stored<<endl;
        if(found){cout<<"word";for(int t:answer)cout<<" "<<t;cout<<endl;break;}
        if(timed)break;
    }
}
'''
with TemporaryDirectory(prefix="edit194-") as tmp:
    path=Path(tmp)
    (path/"run.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"run.cpp"),"-o",str(path/"run")],check=True)
    data=[*(sum(1<<j for j in G[i]) for i in range(11)),*seed,len(profiles),len(hits),
          *(t for w in profiles for t in w),*hits]
    p=subprocess.run([str(path/"run")],input=" ".join(map(str,data)),text=True,
                     capture_output=True,check=True,timeout=265)
    print(p.stdout,flush=True)
    for line in p.stdout.splitlines():
        if not line.startswith("word "):continue
        v=tuple(map(int,line.split()[1:]))
        w=tuple(v.count(t) for t in range(11))
        assert w in profiles
        blue=lambda i,j:int(A[v[i],v[j]])
        L,R={},{}
        for j in range(32):
            L[j,j]=R[j,j]=1
            for i in reversed(range(j)):
                x,y=R[i,j-1],L[i+1,j]
                L[i,j],R[i,j]=(y,x) if blue(i,j) else (max(y,x+1),max(x,y+1))
        ranks=max(L.values()),max(R.values())
        mask=sum(blue(i,j)<<h for h,(i,j) in enumerate(combinations(range(32),2)))
        tri=sum(blue(i,j)&blue(j,k)&blue(i,k) for i,j,k in combinations(range(32),3))
        checked=0
        for c in cl:
            C=[i for i,t in enumerate(v) if t in c]
            if len(C)!=13:continue
            for j in set(range(32)).difference(C):
                s=sorted(C+[j])
                for q in (tour,tuple(13-t for t in tour)):
                    assert any(blue(s[a],s[b]) for a,b in zip(q,q[1:]))
                    checked+=1
        assert max(ranks)<=13 and mask.bit_count()==194 and tri==0
        print("COUNTEREXAMPLE:",hex(mask),"ranks",ranks,"blue triangles",tri,"of 4960",
              "clique traversal checks",checked,"word",v,"weights",w)
```
