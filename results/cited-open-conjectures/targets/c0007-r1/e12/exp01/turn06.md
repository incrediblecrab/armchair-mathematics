```python
from itertools import combinations
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
import networkx as nx
import subprocess, shutil
from pysat.solvers import Solver

# Complete the disjoint-12-set s=26 branch, including the common order.
# Rebuild the 12-catalogue here; no files are required from earlier runs.
V=range(12)
pairs=list(combinations(V,2))
idx={p:i for i,p in enumerate(pairs)}
def path(v):
    a,b,c,d,e,f=v
    return ((a,f),(b,f),(b,e),(c,e),(c,d))
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u
cnf=[[-1-idx[p] for p in combinations(t,2)] for t in combinations(V,3)]
cnf += [[1+idx[p] for p in path(t)] for t in combinations(V,6)]
catalogue=[]
with Solver(name="cadical195",bootstrap_with=cnf) as sat:
    while sat.solve():
        model=sat.get_model()[:66]
        catalogue.append(sum(1<<(x-1) for x in model if x>0))
        sat.add_clause([-x for x in model])
assert len(catalogue)==301

reps=[]
for red in sorted(catalogue):
    G=nx.Graph()
    G.add_nodes_from(V)
    G.add_edges_from(pairs[i] for i in bits(red))
    for rep in reps:
        gm=nx.isomorphism.GraphMatcher(G,rep["g"])
        if gm.is_isomorphic():break
    else:
        rep=dict(g=G,red=red,orders=[])
        reps.append(rep)
        gm=nx.isomorphism.GraphMatcher(G,G)
    rep["orders"].extend(tuple(f[i] for i in V) for f in gm.isomorphisms_iter())
assert len(reps)==5

lines=[str(len(reps))]
sides=[]
for k,r in enumerate(reps):
    G=r["g"]
    adj=[sum(1<<j for j in G[i]) for i in V]
    E=66-r["red"].bit_count()
    aut=[tuple(f[i] for i in V) for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    lines.append(" ".join(map(str,adj+[len(r["orders"])])))
    lines.extend(" ".join(map(str,o)) for o in r["orders"])
    for h in V:
        for c in G[h]:
            if len(G[h])!=5 or len(G[c])!=5 or (h,c)!=min((p[h],p[c]) for p in aut):continue
            perms=[p for p in aut if (p[h],p[c])==(h,c)]
            for q in range(1,43-E):
                for rest in combinations([i for i in V if i not in (h,c)],q-1):
                    m=(1<<h)|sum(1<<i for i in rest)
                    if any(sum(1<<p[u] for u in bits(m))<m for p in perms):continue
                    sides.append((k,h,c,m))
print("Representatives (lex red mask, exact labelled orders):",
      [(hex(r["red"]),len(r["orders"])) for r in reps],flush=True)
lines.append(str(len(sides)))
lines.extend(" ".join(map(str,s)) for s in sides)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=unsigned;
int pc(U x){return __builtin_popcount(x);}
int ct(U x){return __builtin_ctz(x);}
U bit(int i){return 1u<<i;}
constexpr U ALL=(1u<<25)-1, M=4095;
struct Node {array<int,12> go{}; U next=0;};
struct Rep {U R[12];int eb;vector<Node> trie{Node()};} rep[5];
struct Side {
    int k,h,c,q,e,tau,nu,nuout,df=0,d[12]{};
    U m,H,P;
    vector<pair<int,int>> edges;
};
vector<Side> sides;
int matching(U m,const U *adj){
    if(!m)return 0;
    int i=ct(m);m^=bit(i);
    int v=matching(m,adj);
    for(U p=m&adj[i];p;p&=p-1)v=max(v,1+matching(m^bit(ct(p)),adj));
    return v;
}
int lb(const Side&a,const Side&b){
    int f=0,h=0,o=0;for(int i=0;i<12;++i){
        if(a.P&bit(i))f+=max(a.d[i],b.tau);
        else if(a.H&bit(i))h+=a.d[i];
        else o+=a.d[i];
    }
    return max(a.nu*b.tau,f+max(a.nuout*b.tau,h)+o);
}

U G[25],pre[25];int ord[25],ng,slack;
const Side *a,*b;
long long visits=0, graphs[2]{},blue6[2]{},unord[2]{},yes[2]{},jobs=0,finished=0;
auto start=chrono::steady_clock::now();
bool stopped=false;
bool timeup(){return chrono::duration<double>(chrono::steady_clock::now()-start).count()>215;}
bool kcl(U m,int k){
    if(k==0)return true;
    while(pc(m)>=k){int v=ct(m);m&=m-1;if(kcl(m&G[v],k-1))return true;}
    return false;
}
// Streaming row minimum, column maximum, row minimum, column maximum.
// After the third pass, any survivor must be the earliest blue in its
// column, or else that earlier vertex completes the five-edge AP6.
bool order(int n,U used,U rows1,U rows3,int deficit,int ta,int tb){
    if((++visits&262143)==0&&timeup()){stopped=true;return false;}
    if(n==25)return true;
    const Node &na=rep[a->k].trie[ta],&nb=rep[b->k].trie[tb];
    U opts=na.next|(nb.next<<12)|(bit(24)&~used);
    for(;opts&&!stopped;opts&=opts-1){
        int v=ct(opts);U vv=bit(v),N=G[v]&used,r2=N&rows1;
        int loss=deficit+(n>=2&&!r2);
        if(loss>slack)continue;
        if(r2){
            int t=n-1;while(!(r2&bit(ord[t])))--t;
            r2^=bit(ord[t]);
        }
        U last=r2&rows3;
        if(last && ((last&(last-1)) || (N&pre[ct(last)])))continue;
        loss+=(n>=4&&!last);
        if(loss>slack)continue;
        U u=used|vv,fut=ALL^u,x1=rows1|N,x3=rows3|r2;
        ord[n]=v;pre[v]=used;
        // Already irrevocable missing row slots. Per-pass capacities
        // are 24,23,22,21; their total slack is exactly 90-|E_B|.
        int dead=0;
        for(U p=u&~x3;p;p&=p-1){
            int x=ct(p),rank=pc(pre[x]),remaining=pc(G[x]&fut);
            bool first=!(x1&bit(x));
            if(rank<24&&first&&remaining==0)++dead;
            if(rank<22&&remaining<1+int(first))++dead;
            if(loss+dead>slack)break;
        }
        if(loss+dead>slack)continue;
        if(order(n+1,u,x1,x3,loss,v<12?na.go[v]:ta,
                 v>=12&&v<24?nb.go[v-12]:tb))return true;
    }
    return false;
}
void test(int E){
    int t=E-89;++graphs[t];
    if(kcl(ALL,6)){++blue6[t];return;}
    slack=90-E;
    if(order(0,0,0,0,0,0,0)){
        ++yes[t];
        int rc=0,ap=0,edges=0;
        for(int j=0;j<25;++j)for(int i=0;i<j;++i)edges+=!!(G[ord[i]]&bit(ord[j]));
        assert(edges==E);
        for(U m=31;m<bit(25);){
            int v[5],k=0;for(U p=m;p;p&=p-1)v[k++]=ct(p);
            bool red=true;for(int i=0;i<5;++i)for(int j=0;j<i;++j)
                if(G[v[i]]&bit(v[j]))red=false;
            rc+=red;U l=m&-m,z=m+l;m=z|(((z^m)>>2)/l);
        }
        for(U m=63;m<bit(25);){
            int v[6],k=0;for(U p=m;p;p&=p-1)v[k++]=ord[ct(p)];
            ap+=bool(G[v[0]]&bit(v[5]))&&bool(G[v[1]]&bit(v[5]))&&
                bool(G[v[1]]&bit(v[4]))&&bool(G[v[2]]&bit(v[4]))&&bool(G[v[2]]&bit(v[3]));
            U l=m&-m,z=m+l;m=z|(((z^m)>>2)/l);
        }
        assert(!rc&&!ap);
        printf("WITNESS E=%d redK5=%d blueAP6=%d ordered blue adjacency rows (hex):",E,rc,ap);
        for(int i=0;i<25;++i){U row=0;for(int j=0;j<25;++j)if(G[ord[i]]&bit(ord[j]))row|=bit(j);printf(" %x",row);}
        puts("");fflush(stdout);exit(0);
    }
    if(!stopped)++unord[t];
}

using W=__uint128_t;
W one(int x){return W(1)<<x;}
int wc(W x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int wi(W x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
int rx[100],cy[100],base;
W row[12],col[12];vector<W> clauses;
void addE(int u,int v){G[u]|=bit(v);G[v]|=bit(u);}
void extras(W chosen,W free,int E){
    if(stopped)return;
    if(E>=89){
        for(W p=chosen;p;p&=p-1){int x=wi(p);addE(rx[x],cy[x]+12);}
        test(E);
        for(W p=chosen;p;p&=p-1){int x=wi(p),u=rx[x],v=cy[x]+12;G[u]^=bit(v);G[v]^=bit(u);}
    }
    if(E==90)return;
    while(free&&!stopped){W l=free&-free;free^=l;extras(chosen|l,free,E+1);}
}
void solve(W chosen,W free,int E){
    if(stopped||E>90)return;
    W br=0;int len=101;
    for(W c:clauses)if(!(c&chosen)){
        W x=c&free;int k=wc(x);if(!k)return;
        if(k<len){br=x;len=k;}
    }
    for(int dir=0;dir<2;++dir){
        int total=0;auto side=dir?b:a;
        for(int i=0;i<12;++i){
            W c=dir?col[i]:row[i];int need=side->d[i]-wc(c&chosen);
            if(need<=0)continue;
            W x=c&free;int k=wc(x);if(k<need)return;
            total+=need;
            if(k<len){len=k;br=x;}
        }
        if(total>90-E)return;
    }
    if(!br){extras(chosen,free,E);return;}
    while(br&&!stopped){W l=br&-br;br^=l;free^=l;solve(chosen|l,free,E+1);}
}
int main(){
    int nr;cin>>nr;
    for(int k=0;k<nr;++k){
        auto &r=rep[k];int ds=0;
        for(U &v:r.R){cin>>v;ds+=pc(v);}r.eb=66-ds/2;
        int n;cin>>n;while(n--){int t=0;
            for(int j=0;j<12;++j){int v;cin>>v;
                if(!r.trie[t].go[v]){
                    int u=r.trie.size();r.trie[t].go[v]=u;r.trie[t].next|=bit(v);
                    r.trie.emplace_back();
                }
                t=r.trie[t].go[v];
            }
        }
    }
    int ns;cin>>ns;while(ns--){
        Side t{};cin>>t.k>>t.h>>t.c>>t.m;
        auto &r=rep[t.k];t.q=pc(t.m);t.e=r.eb+t.q;t.H=M^t.m;t.P=r.R[t.c]&t.H;
        for(int i=0;i<12;++i){
            t.d[i]=max(0,6+int(!!(r.R[t.c]&bit(i)))-(11-pc(r.R[i])+int(!!(t.m&bit(i)))));
            t.df+=t.d[i];
            if(t.H&bit(i))for(U p=r.R[i]&t.H&(bit(i)-1);p;p&=p-1)t.edges.emplace_back(i,ct(p));
        }
        t.tau=99;U allow=t.H&~bit(t.c);
        for(U x=allow;;x=(x-1)&allow){
            if(pc(x)<t.tau){
                bool ok=true;for(auto [i,j]:t.edges)if(!(x&(bit(i)|bit(j)))){ok=false;break;}
                if(ok)t.tau=pc(x);
            }
            if(!x)break;
        }
        t.nu=matching(t.H,r.R);t.nuout=matching(t.H&~(t.P|bit(t.c)),r.R);
        // No local insertion test for z needed: the full order test includes z.
        sides.push_back(t);
    }
    vector<pair<int,int>> J;
    for(int i=0;i<(int)sides.size();++i)for(int j=0;j<=i;++j){
        a=&sides[i];b=&sides[j];base=a->e+b->e;int L=90-base;
        if(a->q+b->q<6||max({a->df,b->df,lb(*a,*b),lb(*b,*a)})>L)continue;
        J.emplace_back(i,j);
    }
    printf("Filtered side pairs (z insertion left to global order): %zu\n",J.size());fflush(stdout);
    for(auto [i,j]:J){
        if(timeup())break;
        ++jobs;a=&sides[i];b=&sides[j];base=a->e+b->e;
        fill(G,G+25,0);fill(row,row+12,0);fill(col,col+12,0);clauses.clear();
        for(int dir=0;dir<=1;++dir){int off=dir*12;auto x=dir?b:a;
            for(int u=0;u<12;++u){
                G[off+u]=(M&~(bit(u)|rep[x->k].R[u]))<<off;
                if(x->m&bit(u))addE(off+u,24);
            }
        }
        int k=0;W forced=0;
        for(int u=0;u<12;++u)if(u!=a->h&&u!=a->c)
            for(int v=0;v<12;++v)if(v!=b->h&&v!=b->c){
                rx[k]=u;cy[k]=v;row[u]|=one(k);col[v]|=one(k);
                if((a->P&bit(u))&&(b->P&bit(v)))forced|=one(k);
                ++k;
            }
        for(auto [p,q]:a->edges)for(auto [v,w]:b->edges){
            W c=(row[p]|row[q])&(col[v]|col[w]);if(!(c&forced))clauses.push_back(c);
        }
        solve(forced,(one(100)-1)^forced,base+wc(forced));
        if(stopped)break;
        ++finished;
    }
    printf("Pairs completed %lld/%zu; order-prefix visits %lld\n",finished,J.size(),visits);
    for(int i=0;i<=1;++i)printf("E=%d complete colourings examined=%lld blueK6=%lld no common order=%lld verified witnesses=%lld\n",
        i+89,graphs[i],blue6[i],unord[i],yes[i]);
}
'''
with TemporaryDirectory(prefix="disjoint_order_") as tmp:
    p=Path(tmp)
    (p/"run.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "c++","-O3","-std=c++17","run.cpp","-o","run"],cwd=p,check=True)
    subprocess.run([str(p/"run")],cwd=p,input="\n".join(lines)+"\n",text=True,timeout=240,check=True)
```
