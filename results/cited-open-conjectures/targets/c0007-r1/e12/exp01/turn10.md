```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess
import networkx as nx
from pysat.solvers import Solver

# Independently check the two peeling budgets, including their eligible
# row/column ranges. The outer peeling can ALSO be evaluated left-to-right:
# at column j we know whether each older row has a qualifying neighbour
# still in the future, hence whether ij is its row maximum.
def peelcheck(n, edges):
    S = set(edges)
    costs = []
    for outer in (False, True):
        D = S.copy()
        slots = []
        for t in range(4):
            iscol = (t % 2 == 0) == outer
            if outer:
                elig = (range(1,n), range(1,n-1), range(2,n-1), range(2,n-2))[t]
            else:
                elig = (range(n-1), range(2,n), range(n-3), range(4,n))[t]
            removed = {}
            for i,j in D:
                k = j if iscol else i
                x = i if iscol else j
                if k not in removed or ((x < removed[k]) if t%2==0 else (x > removed[k])):
                    removed[k] = x
            assert set(removed) <= set(elig)
            slots.append(len(elig)-len(removed))
            D -= {(v,k) if iscol else (k,v) for k,v in removed.items()}
        costs.append((sum(slots),len(D)))
    return costs

def ap(t):
    a,b,c,d,e,f=t
    return ((a,f),(b,f),(b,e),(c,e),(c,d))
p6=list(combinations(range(6),2))
free6=0
for m in range(1<<15):
    E={e for i,e in enumerate(p6) if m>>i&1}
    if set(ap(range(6)))<=E:
        continue
    free6+=1
    assert peelcheck(6,E)==[(14-len(E),0)]*2
print("Both peeling slot bounds checked on all",free6,"AP6-free six-vertex masks.",flush=True)

V=range(12)
pairs=list(combinations(V,2))
idx={p:i for i,p in enumerate(pairs)}
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u
C=[[-1-idx[p] for p in combinations(t,2)] for t in combinations(V,3)]
C += [[1+idx[p] for p in ap(t)] for t in combinations(V,6)]
cat=[]
with Solver(name="cadical195",bootstrap_with=C) as S:
    while S.solve():
        m=S.get_model()[:66]
        cat.append(sum(1<<(x-1) for x in m if x>0))
        S.add_clause([-x for x in m])
assert len(cat)==301
reps=[]
for red in sorted(cat):
    g=nx.Graph()
    g.add_nodes_from(V);g.add_edges_from(pairs[i] for i in bits(red))
    for k,(G,orders) in enumerate(reps):
        gm=nx.isomorphism.GraphMatcher(g,G)
        if gm.is_isomorphic():break
    else:
        G,orders=g,[]
        reps.append((G,orders))
        gm=nx.isomorphism.GraphMatcher(G,G)
    orders.extend(tuple(f[i] for i in V) for f in gm.isomorphisms_iter())
lines=[];sides=[]
for k,(G,orders) in enumerate(reps):
    R=[sum(1<<j for j in G[i]) for i in V]
    E=66-G.number_of_edges()
    lines.append(" ".join(map(str,R+[len(orders)])))
    lines.extend(" ".join(map(str,o)) for o in orders)
    aut=[tuple(f[i] for i in V) for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    for h in V:
        for c in G[h]:
            if len(G[h])!=5 or len(G[c])!=5 or (h,c)!=min((p[h],p[c]) for p in aut):continue
            perms=[p for p in aut if (p[h],p[c])==(h,c)]
            for q in range(1,43-E):
                for rest in combinations([u for u in V if u not in (h,c)],q-1):
                    m=(1<<h)|sum(1<<u for u in rest)
                    if all(sum(1<<p[u] for u in bits(m))>=m for p in perms):
                        sides.append((k,h,c,m))
assert len(sides)==2357
lines.append(str(len(sides)))
lines.extend(" ".join(map(str,s)) for s in sides)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=unsigned;using W=__uint128_t;using Graph=array<U,25>;using Col=array<int,25>;
U bit(int i){return 1u<<i;}
int pc(U x){return __builtin_popcount(x);}
int ct(U x){return __builtin_ctz(x);}
W one(int x){return W(1)<<x;}
int wc(W x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll(uint64_t(x>>64));}
int wi(W x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll(uint64_t(x>>64));}
constexpr U ALL=(1u<<25)-1,M=4095;
struct Node{int go[12]{};U next=0;};
struct Rep{U R[12];int eb;vector<Node> T{Node{}};} reps[5];
struct Side{int k,h,c,q,e,tau,nu,nout,df=0,d[12]{};U m,H,P;vector<pair<int,int>>edges;};
vector<Side> sides;
int matching(U m,const U*r){
    if(!m)return 0;int x=ct(m);m^=bit(x);int f=matching(m,r);
    for(U p=m&r[x];p;p&=p-1)f=max(f,1+matching(m^bit(ct(p)),r));return f;
}
int lb(const Side&a,const Side&b){
    int f=0,h=0,o=0;for(int i=0;i<12;++i){
        if(a.P&bit(i))f+=max(a.d[i],b.tau);
        else if(a.H&bit(i))h+=a.d[i];else o+=a.d[i];
    }
    return max(a.nu*b.tau,f+max(a.nout*b.tau,h)+o);
}

Graph G;int ai,bi,rx[100],cy[100];W row[12],col[12];vector<W> clauses;
void edge(int u,int v){G[u]^=bit(v);G[v]^=bit(u);}
bool clique(U p,int k){
    if(!k)return true;
    while(pc(p)>=k){int v=ct(p);p&=p-1;if(clique(p&G[v],k-1))return true;}return false;
}
struct Sample{Graph g;Col c;int i,j,E;};
vector<Sample> samples;
map<vector<int>,vector<int>> buckets;
long long cnt[2][8]{},jobs=0;
Col refine(vector<int>&key){
    Col c{},next{};
    for(int i=0;i<25;++i)c[i]=pc(G[i]);
    for(int iter=0;iter<=25;++iter){
        array<array<int,26>,25> prop{};
        for(int i=0;i<25;++i){
            prop[i][0]=c[i];
            for(U p=G[i];p;p&=p-1)++prop[i][1+c[ct(p)]];
        }
        array<int,25> ord;for(int i=0;i<25;++i)ord[i]=i;
        sort(ord.begin(),ord.end(),[&](int a,int b){return prop[a]<prop[b];});
        int t=0;next[ord[0]]=0;
        for(int j=1;j<25;++j){t+=prop[ord[j]]!=prop[ord[j-1]];next[ord[j]]=t;}
        if(next==c){
            for(int j=0;j<25;++j)if(!j||next[ord[j]]!=next[ord[j-1]]){
                int v=ord[j];
                key.push_back(j);key.push_back(pc(G[v]));
                for(int l=0;l<=t;++l)key.push_back(prop[v][1+l]);
            }
            return next;
        }
        c=next;
    }
    assert(false);return c;
}
bool iso(const Sample&s,array<U,25>&cand,U remain,U free){
    if(!remain)return true;
    int x=-1,k=26;
    for(U p=remain;p;p&=p-1){int v=ct(p),n=pc(cand[v]&free);if(!n)return false;if(n<k){k=n;x=v;}}
    for(U p=cand[x]&free;p;p&=p-1){
        int y=ct(p);auto d=cand;U r=remain^bit(x),f=free^bit(y);
        for(U q=r;q;q&=q-1){int v=ct(q);d[v]&=(G[x]&bit(v))?s.g[y]:~s.g[y];}
        if(iso(s,d,r,f))return true;
        for(U q=p&(p-1);q;q&=q-1){int v=ct(q);
            if(((s.g[v]^s.g[y])&~(bit(v)|bit(y)))==0)p&=~bit(v);}
    }
    return false;
}
using Sig=array<unsigned,12>;
Sig signature(U set,bool local=false,const U *r=nullptr){
    Sig out{};int d[25]{},k=0;
    for(U p=set;p;p&=p-1){int i=ct(p);d[i]=pc(set&(local?r[i]:~(G[i]|bit(i))));}
    for(U p=set;p;p&=p-1){
        int i=ct(p);U a=set&(local?r[i]:~(G[i]|bit(i)));unsigned v=d[i]<<21;
        if(d[i]>5)return Sig{};
        for(;a;a&=a-1){int j=ct(a);if(d[j]>5)return Sig{};v+=1u<<(3*d[j]);}
        out[k++]=v;
    }
    sort(out.begin(),out.end());return out;
}
vector<Sig> validSig;
void store(int E){
    auto &n=cnt[E-89];++n[0];
    if(clique(ALL,6)){++n[1];return;}
    for(int u=0;u<25;++u)for(U p=(bit(u)-1)&~G[u];p;p&=p-1){
        int v=ct(p);U T=ALL&~(G[u]|G[v]|bit(u)|bit(v));
        int size=pc(T);
        if(size>12){++n[2];return;}
        if(size>=10){
            int d=0;for(U q=T;q;q&=q-1)d+=pc(G[ct(q)]&T);
            if(d>2*(4*size-10)){++n[2];return;}
            for(U q=ALL^T;q;q&=q-1)
                if(d+2*pc(G[ct(q)]&T)>2*(4*size-6)){++n[2];return;}
        }
        if(size==12){
            auto sig=signature(T);
            if(find(validSig.begin(),validSig.end(),sig)==validSig.end()){++n[2];return;}
        }
    }
    vector<int> key;auto c=refine(key);auto&v=buckets[key];
    for(int id:v){
        const auto&s=samples[id];array<U,25>d{};
        for(int x=0;x<25;++x)for(int y=0;y<25;++y)if(c[x]==s.c[y])d[x]|=bit(y);
        if(iso(s,d,ALL,ALL)){++n[3];return;}
    }
    v.push_back(samples.size());samples.push_back({G,c,ai,bi,E});++n[4];
}
void extras(W ch,W free,int E){
    if(E>=89){
        for(W p=ch;p;p&=p-1){int x=wi(p);edge(rx[x],12+cy[x]);}
        store(E);
        for(W p=ch;p;p&=p-1){int x=wi(p);edge(rx[x],12+cy[x]);}
    }
    if(E==90)return;
    while(free){W l=free&-free;free^=l;extras(ch|l,free,E+1);}
}
void solve(W ch,W free,int E){
    if(E>90)return;W br=0;int len=101;
    for(W c:clauses)if(!(c&ch)){
        W x=c&free;int k=wc(x);if(!k)return;if(k<len){len=k;br=x;}
    }
    for(int d=0;d<2;++d){
        auto&s=sides[d?bi:ai];int need=0;
        for(int i=0;i<12;++i){W c=d?col[i]:row[i];int n=s.d[i]-wc(c&ch);
            if(n<=0)continue;W x=c&free;int k=wc(x);if(k<n)return;
            need+=n;if(k<len){br=x;len=k;}}
        if(need>90-E)return;
    }
    if(!br){extras(ch,free,E);return;}
    while(br){W l=br&-br;br^=l;free^=l;solve(ch|l,free,E+1);}
}

int ord[25],slack;U pre[25],shared[25],twin[25];
long long nodes=0;bool interrupted=false;
auto beginTime=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-beginTime).count();}
bool order(int n,U used,U rows1,U rows3,U blocked,int di,int dout,int ta,int tb,U near,U eligible4){
    if((++nodes&262143)==0&&sec()>240){interrupted=true;return false;}
    if(n==25)return true;
    auto&na=reps[sides[ai].k].T[ta];auto&nb=reps[sides[bi].k].T[tb];
    U opts=na.next|(nb.next<<12)|(bit(24)&~used);
    while(opts&&!interrupted){
        int v=ct(opts);U vv=bit(v);opts&=~(vv|twin[v]);
        U fut=ALL^(used|vv),N=G[v]&used,r2=N&rows1,nbk=blocked;
        U early=N;
        if(early){int i=0;while(!(early&bit(ord[i])))++i;early^=bit(ord[i]);}
        if(early&blocked)continue;
        int loss=di+(n>=2&&!r2);if(loss>slack)continue;
        if(r2){
            int t=n-1;while(!(r2&bit(ord[t])))--t;
            nbk|=N&pre[ord[t]];r2^=bit(ord[t]);
        }
        U last=r2&rows3;
        if(last&&((last&(last-1))||(N&pre[ct(last)])))continue;
        loss+=(n>=4&&!last);if(loss>slack)continue;
        U share=G[v]&near;
        int ol=dout+(n>=1&&!N)+(n>=1&&n<=23&&!(share&fut));
        if(ol>slack)continue;
        U survive=0;
        for(U q=early;q;q&=q-1){int x=ct(q);if(shared[x]&fut)survive|=bit(x);}
        ol+=(n>=2&&n<=23&&!survive);
        if(ol>slack)continue;
        if(survive){
            int i=0;while(!(survive&bit(ord[i])))++i;survive^=bit(ord[i]);
        }
        if(survive&rows1)continue;
        ol+=pc(eligible4&N&~(rows1|survive))+
            (n>=2&&n<=22&&!(G[v]&fut));
        if(ol>slack)continue;
        U u=used|vv,x1=rows1|N,x3=rows3|r2;
        ord[n]=v;pre[v]=used;shared[v]=share;
        int dead=0;
        for(U q=u&~x3;q;q&=q-1){
            int x=ct(q),rank=pc(pre[x]);
            int need=(rank<24&&!(x1&bit(x)))+(rank<22);
            int raw=pc(G[x]&fut),over=pc(shared[x]&fut);
            dead+=max(0,need-raw);
            if(n>=3)dead+=max(0,min(need,raw)-over);
            if(dead+loss>slack)break;
        }
        if(dead+loss>slack)continue;
        if(order(n+1,u,x1,x3,nbk,loss,ol,v<12?na.go[v]:ta,v>=12&&v<24?nb.go[v-12]:tb,
                 near|G[v],eligible4|((n>=2&&n<=22)?vv:0)))return true;
    }
    return false;
}
int main(){
    for(auto&r:reps){
        int ds=0;for(U&v:r.R){cin>>v;ds+=pc(v);}r.eb=66-ds/2;
        validSig.push_back(signature(M,true,r.R));
        int n;cin>>n;while(n--){int t=0;for(int j=0;j<12;++j){int v;cin>>v;
            if(!r.T[t].go[v]){int k=r.T.size();r.T[t].go[v]=k;r.T[t].next|=bit(v);r.T.emplace_back();}
            t=r.T[t].go[v];}}
    }
    int ns;cin>>ns;for(int u=0;u<ns;++u){
        Side s{};cin>>s.k>>s.h>>s.c>>s.m;auto&r=reps[s.k];
        s.q=pc(s.m);s.e=r.eb+s.q;s.H=M^s.m;s.P=r.R[s.c]&s.H;
        for(int i=0;i<12;++i){
            s.d[i]=max(0,6+int(!!(r.R[s.c]&bit(i)))-(11-pc(r.R[i])+int(!!(s.m&bit(i)))));
            s.df+=s.d[i];
            if(s.H&bit(i))for(U p=r.R[i]&s.H&(bit(i)-1);p;p&=p-1)s.edges.emplace_back(i,ct(p));
        }
        s.tau=99;U allow=s.H&~bit(s.c);
        for(U x=allow;;x=(x-1)&allow){
            if(pc(x)<s.tau){bool ok=true;for(auto [i,j]:s.edges)if(!(x&(bit(i)|bit(j)))){ok=false;break;}if(ok)s.tau=pc(x);}
            if(!x)break;
        }
        s.nu=matching(s.H,r.R);s.nout=matching(s.H&~(s.P|bit(s.c)),r.R);sides.push_back(s);
    }
    assert(ns==2357&&(int)sides.size()==ns);
    for(ai=0;ai<ns;++ai)for(bi=0;bi<=ai;++bi){
        auto&a=sides[ai];auto&b=sides[bi];int base=a.e+b.e,L=90-base;
        if(a.q+b.q<6||max({a.df,b.df,lb(a,b),lb(b,a)})>L)continue;
        ++jobs;G.fill(0);fill(row,row+12,0);fill(col,col+12,0);clauses.clear();
        for(int d=0;d<2;++d){auto&s=d?b:a;for(int u=0;u<12;++u){
            G[12*d+u]=(M&~(bit(u)|reps[s.k].R[u]))<<(12*d);
            if(s.m&bit(u))edge(12*d+u,24);}}
        W forced=0;int k=0;
        for(int u=0;u<12;++u)if(u!=a.h&&u!=a.c)for(int v=0;v<12;++v)if(v!=b.h&&v!=b.c){
            rx[k]=u;cy[k]=v;row[u]|=one(k);col[v]|=one(k);
            if((a.P&bit(u))&&(b.P&bit(v)))forced|=one(k);++k;
        }
        for(auto [p,q]:a.edges)for(auto [u,v]:b.edges){
            W c=(row[p]|row[q])&(col[u]|col[v]);if(!(c&forced))clauses.push_back(c);}
        solve(forced,(one(100)-1)^forced,base+wc(forced));
    }
    assert(jobs==14131&&cnt[0][0]>=229&&cnt[1][0]>=13151);
    printf("Completed crossing enumeration: %lld side pairs in %.2fs\n",jobs,sec());
    for(int i=0;i<2;++i)printf("E=%d completions=%lld blueK6=%lld red-pair filter=%lld isomorphic repeats=%lld distinct remaining=%lld\n",
         i+89,cnt[i][0],cnt[i][1],cnt[i][2],cnt[i][3],cnt[i][4]);fflush(stdout);
    stable_sort(samples.begin(),samples.end(),[](auto&a,auto&b){return a.E<b.E;});
    for(auto&s:samples){
        if(sec()>240)break;G=s.g;ai=s.i;bi=s.j;slack=90-s.E;
        for(int i=0;i<25;++i){twin[i]=0;for(int j=i+1;j<25;++j)
            if(!((G[i]^G[j])&~(bit(i)|bit(j))))twin[i]|=bit(j);}
        if(order(0,0,0,0,0,0,0,0,0,0,0)){
            int rc=0,ap=0,eb=0;
            for(int i=0;i<25;++i)eb+=pc(G[i]);assert(eb==2*s.E);
            for(U t=31;t<bit(25);){
                bool red=true;for(U q=t;q;q&=q-1)if(G[ct(q)]&t)red=false;rc+=red;
                U l=t&-t,z=t+l;t=z|(((z^t)>>2)/l);
            }
            for(U t=63;t<bit(25);){
                int x[6],i=0;for(U q=t;q;q&=q-1)x[i++]=ord[ct(q)];
                ap+=bool(G[x[0]]&bit(x[5]))&&bool(G[x[1]]&bit(x[5]))&&bool(G[x[1]]&bit(x[4]))&&
                    bool(G[x[2]]&bit(x[4]))&&bool(G[x[2]]&bit(x[3]));
                U l=t&-t,z=t+l;t=z|(((z^t)>>2)/l);
            }
            assert(!rc&&!ap);printf("VERIFIED WITNESS edges=%d redK5=%d blueAP6=%d ordered blue rows (hex):",eb/2,rc,ap);
            for(int i=0;i<25;++i){U m=0;for(int j=0;j<25;++j)if(G[ord[i]]&bit(j==i?i:ord[j]))m|=bit(j);printf(" %x",m);}
            puts("");return 0;
        }
        if(interrupted)break;++cnt[s.E-89][5];
    }
    for(int i=0;i<2;++i)printf("E=%d no order=%lld unresolved=%lld\n",i+89,cnt[i][5],cnt[i][4]-cnt[i][5]);
    printf("Order prefix visits %lld\n",nodes);
}
'''
cpp=cpp.replace("bit(j==i?i:ord[j])","bit(ord[j])")
with TemporaryDirectory(prefix="dual_peel_glue_") as tmp:
    p=Path(tmp)
    (p/"glue.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "c++","-O3","-std=c++17","glue.cpp","-o","glue"],cwd=p,check=True)
    subprocess.run([str(p/"glue")],cwd=p,input="\n".join(lines)+"\n",text=True,check=True,timeout=265)
```
