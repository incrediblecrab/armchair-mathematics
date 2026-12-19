```python
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import networkx as nx
import numpy as np

# Seek a rank-13 witness on every candidate. A secondary, certifiable outcome:
# for any graph already exhausted at cap 13, a screened rank-14 order proves
# that the optimum is exactly 14. Transfer orders between nearby profiles;
# also use the known 31-letter order only as a source of initial subsequences.
near = [4,0,4,6,1,6,4,6,1,6,3,3,6,3,4,10,3,9,7,10,10,7,5,7,5,7,5,7,5,2,8,5]
old = [2,3]*6+[1]*7+list(map(int,"404004044004"))
closed = {0,1,2,4,21,27,32,33}
cases = []
metadata = []
for token in ("G`UkbC","J@JGirWwdE?"):
    G = nx.from_graph6_bytes(token.encode())
    m = len(G)
    A = nx.to_numpy_array(G,nodelist=range(m),dtype=np.int16)
    cl = list(nx.find_cliques(nx.complement(G)))
    aut = [tuple(f[i] for i in range(m))
           for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    cycle = [p for p in permutations(range(m),5)
             if all(G.has_edge(p[i],p[j]) == (abs(i-j) in (2,3))
                    for i,j in combinations(range(5),2))]
    metadata.append((m,[sum(1<<j for j in G[i]) for i in range(m)],aut,cycle))
    if m==8:
        W=[(2,5,4,4,5,3,3,6),(2,5,4,5,5,3,3,5),(2,6,4,4,5,3,3,5)]
    else:
        ran=[(1,1),(1,4),(1,4),(1,6),(2,6),(5,6),(5,6),(1,6),(1,5),(1,1),(1,6)]
        W=np.array(list(product(*(range(a,b+1) for a,b in ran))),np.int16)
        W=W[W.sum(1)==32]; D=W@A; H=(D==13).astype(np.int16)
        ok=(D.max(1)==13)&((W*D).sum(1)==388)&(((H@A)*H).sum(1)==0)
        for c in cl:ok &= W[:,c].sum(1)<=13
        W=sorted({min(tuple(map(int,w[list(p)])) for p in aut) for w in W[ok]})
    for w in W:
        C=[sum(1<<i for i in c) for c in cl if sum(w[i] for i in c)==13]
        cases.append((len(metadata)-1,w,C))
assert len(cases)==124

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
#include <tuple>
#include <vector>
using namespace std;
using clk=chrono::steady_clock;
using V=array<int,32>;
using W=array<int,11>;
using Key=pair<int,long long>;
struct Model{V v{};Key k;};
struct Quot{int m;W A;vector<W>aut,cyc;};
struct Case{int g;W w;vector<int>C;vector<Model>elite;vector<pair<int,int>>cycrank;};
Quot Q[2];vector<Case>F;vector<tuple<int,int,int>>links[124];
int old[31],nearw[32],gap[8192],ci;
mt19937 rng(173104);
long long trials=0,passed=0,epochs=0;
int rnd(int n){return rng()%n;}
double unit(){return (rng()+.5)/4294967296.;}
bool excluded(int i){return i==0||i==1||i==2||i==4||i==21||i==27||i==32||i==33;}
int screen(const V&v,int n){
    auto &f=F[ci];auto&q=Q[f.g];int bad=0;
    for(int C:f.C){
        int num=0;for(int j=0;j<n;j++)num+=C>>v[j]&1;
        if(num!=13)continue;
        int hits[11]={},req[11]={},k=0;
        for(int j=0;j<n;j++){int t=v[j];
            if(C>>t&1){
                int b=1<<k++;for(int z=q.A[t]&~C;z;z&=z-1)hits[__builtin_ctz((unsigned)z)]|=b;
            }else req[t]|=1<<k;
        }
        for(int t=0;t<q.m;t++)bad+=__builtin_popcount((unsigned)(req[t]&~gap[hits[t]]));
    }return bad;
}
double energy(const V&v,int n,double q){
    const W&A=Q[F[ci].g].A;double l[32],r[32],sum=0;
    for(int j=0;j<n;j++){
        l[j]=r[j]=1;int row=A[v[j]];
        for(int i=j-1;i>=0;i--){
            double x=r[i],y=l[i+1];
            if(!(row>>v[i]&1)){l[i]=y+q*x;r[i]=x+q*y;}else l[i]=y;
        }sum+=l[0];
    }
    for(int j=0;j<n;j++)sum+=r[j];
    return log(sum)/log(q);
}
Key exact(const V&v){
    const W&A=Q[F[ci].g].A;
    int L[32],R[32],z=0;long long lc[32],rc[32],cnt=0;
    auto add=[&](int k,long long c){if(k>z){z=k;cnt=0;}if(k==z)cnt+=c;};
    for(int j=0;j<32;j++){L[j]=R[j]=1;lc[j]=rc[j]=1;
        for(int i=j-1;i>=0;i--){
            int x=R[i],y=L[i+1];long long a=rc[i],b=lc[i+1];
            if(A[v[i]]>>v[j]&1){L[i]=y;lc[i]=b;continue;}
            L[i]=max(y,x+1);R[i]=max(x,y+1);
            lc[i]=(y>=x+1?b:0)+(x+1>=y?a:0);
            rc[i]=(x>=y+1?a:0)+(y+1>=x?b:0);
        }add(L[0],lc[0]);
    }
    for(int i=0;i<32;i++)add(R[i],rc[i]);
    return {z,cnt};
}
void save(const V&v){
    Key k=exact(v);auto&el=F[ci].elite;
    if(el.size()==6&&k>=el.back().k)return;
    for(auto&u:el){
        int dist=0;for(int j=0;j<32;j++)dist+=u.v[j]!=v[j];
        if(dist<=5){
            if(k>=u.k)return;u={v,k};
            sort(el.begin(),el.end(),[](auto&a,auto&b){return a.k<b.k;});return;
        }
    }
    el.push_back({v,k});sort(el.begin(),el.end(),[](auto&a,auto&b){return a.k<b.k;});
    if(el.size()>6)el.pop_back();
}
void mutate(V&v){
    int i=rnd(32),j=rnd(32);if(i>j)swap(i,j);
    switch(rnd(20)){
        case 0:case 1:reverse(v.begin()+i,v.begin()+j+1);break;
        case 2:case 3:case 4:rotate(v.begin()+i,v.begin()+j,v.begin()+j+1);break;
        case 5:case 6:case 7:rotate(v.begin()+i,v.begin()+i+1,v.begin()+j+1);break;
        case 8:case 9:if(i<31)swap(v[i],v[i+1]);break;
        case 10:case 11:{int k=i+rnd(j-i+1);rotate(v.begin()+i,v.begin()+k,v.begin()+j+1);break;}
        case 12:{int k=rnd(32);swap(v[i],v[k]);swap(v[j],v[k]);break;}
        case 13:{int k=min(32,i+2+rnd(5));shuffle(v.begin()+i,v.begin()+k,rng);break;}
        case 14:{int k=j;while(i>0&&v[i]==v[i-1])i--;while(j<31&&v[j]==v[j+1])j++;
            rotate(v.begin()+i,v.begin()+k,v.begin()+j+1);break;}
        default:swap(v[i],v[j]);
    }
}
V adapt(V v,int n){
    auto&f=F[ci];int m=Q[f.g].m;W c{};for(int i=0;i<n;i++)c[v[i]]++;
    double q=(rnd(2)?48.:256.);
    while(true){
        int pick=-1;V best{};double z=1e100;
        for(int i=0;i<n;i++)if(c[v[i]]>f.w[v[i]]){
            if(i&&v[i]==v[i-1])continue;
            V u=v;for(int j=i+1;j<n;j++)u[j-1]=u[j];
            double g=energy(u,n-1,q)+.15*unit();
            if(g<z){z=g;pick=i;best=u;}
        }
        if(pick<0)break;
        c[v[pick]]--;n--;v=best;
    }
    while(n<32){
        double worst=-1e100;int t0=-1;V next{};
        for(int t=0;t<m;t++)if(c[t]<f.w[t]){
            double mn=1e100;V best{};
            for(int i=0;i<=n;i++)if(!i||v[i-1]!=t){
                V u=v;for(int k=n;k>i;k--)u[k]=u[k-1];u[i]=t;
                double z=energy(u,n+1,q)+.8*screen(u,n+1)+.09*unit();
                if(z<mn){mn=z;best=u;}
            }
            double priority=mn+.25*unit();
            if(priority>worst){worst=priority;t0=t;next=best;}
        }
        c[t0]++;n++;v=next;
    }
    return v;
}
V startword(int mode){
    auto&f=F[ci];auto&q=Q[f.g];V u{};
    if(mode<28&&!f.elite.empty()){
        int j=rnd(f.elite.size());u=f.elite[j].v;
        if(rnd(2))for(int h=0,hh=1+rnd(6);h<hh;h++)mutate(u);
        return u;
    }
    if(mode<77){
        vector<tuple<double,int,int>>cand;
        for(auto [diff,j,pi]:links[ci])if(!F[j].elite.empty()){
            int r=F[j].elite[0].k.first;
            cand.emplace_back(r+.54*diff+.95*unit(),j,pi);
        }
        if(!cand.empty()){
            auto [unused,j,pi]=*min_element(cand.begin(),cand.end());
            auto&v=F[j].elite[rnd(3)?0:rnd(F[j].elite.size())].v;
            for(int i=0;i<32;i++)u[i]=q.aut[pi][v[i]];
            if(rnd(2))reverse(u.begin(),u.end());
            return adapt(u,32);
        }
    }
    if(mode<95&&!f.cycrank.empty()){
        int idx=f.cycrank[rnd(min(12,(int)f.cycrank.size()))].second;
        for(int i=0;i<31;i++)u[i]=q.cyc[idx][old[i]];
        if(rnd(2))reverse(u.begin(),u.begin()+31);
        return adapt(u,31);
    }
    int z=0;for(int t=0;t<q.m;t++)for(int k=0;k<f.w[t];k++)u[z++]=t;
    shuffle(u.begin(),u.end(),rng);return u;
}
void epoch(){
    epochs++;V v=startword(rnd(100));int bad=screen(v,32);
    double q=(array<double,5>{12,48,128,512,3072})[rnd(5)];
    double cost=energy(v,32,q),record=1e100;
    double temp=(array<double,4>{.09,.21,.42,.68})[rnd(4)];
    int steps=8500;double decay=pow(.004/temp,1./steps);
    for(int k=0;k<steps;k++,temp*=decay){
        if(!bad&&cost<record){record=cost;save(v);}
        V u=v;mutate(u);trials++;if(u==v)continue;
        int nb=screen(u,32);if(!bad&&nb)continue;
        if(!nb)passed++;
        double val=energy(u,32,q),delta=(nb-bad)*1.3+(val-cost)*(bad?.18:1.);
        if(delta<=0||unit()<exp(-delta/(bad?max(.16,temp):temp))){v=u;bad=nb;cost=val;}
    }
    if(!bad)save(v);
}
int main(){
    for(auto&q:Q){
        int na,nc;cin>>q.m>>na>>nc;for(int i=0;i<q.m;i++)cin>>q.A[i];
        q.aut.resize(na);for(auto&p:q.aut)for(int i=0;i<q.m;i++)cin>>p[i];
        q.cyc.resize(nc);for(auto&p:q.cyc)for(int i=0;i<5;i++)cin>>p[i];
    }
    for(int&i:old)cin>>i;for(int&i:nearw)cin>>i;
    F.resize(124);
    for(auto&f:F){
        int nc;cin>>f.g>>nc;auto&q=Q[f.g];
        for(int i=0;i<q.m;i++)cin>>f.w[i];f.C.resize(nc);for(int&c:f.C)cin>>c;
        for(int j=0;j<(int)q.cyc.size();j++){
            W c{};for(int t:old)c[q.cyc[j][t]]++;int keep=0;
            for(int i=0;i<q.m;i++)keep+=min(c[i],f.w[i]);
            f.cycrank.emplace_back(-keep,j);
        }sort(f.cycrank.begin(),f.cycrank.end());
    }
    for(int S=0;S<8192;S++)for(int g=0;g<14;g++){
        bool hit[2]={};for(int o=0;o<2;o++){
            int last=-1;for(int j=0;j<14;j++){
                int v=j%2?13-j/2:j/2;if(o)v=13-v;
                if(last>=0&&(last==g||v==g)){
                    int u=last==g?v:last;hit[o]|=(S>>(u-(u>g)))&1;
                }last=v;
            }
        }if(hit[0]&&hit[1])gap[S]|=1<<g;
    }
    for(int i=0;i<124;i++)for(int j=0;j<124;j++)if(i!=j&&F[i].g==F[j].g){
        auto&q=Q[F[i].g];int md=32;vector<int>picks;
        for(int k=0;k<(int)q.aut.size();k++){
            int d=0;for(int t=0;t<q.m;t++)d+=max(0,F[j].w[t]-F[i].w[q.aut[k][t]]);
            if(d<md){md=d;picks.clear();}if(d==md)picks.push_back(k);
        }
        for(int k:picks)if(md<=4)links[i].emplace_back(md,j,k);
    }
    ci=104;V v;copy(nearw,nearw+32,v.begin());assert(!screen(v,32));save(v);
    assert(F[104].elite[0].k==make_pair(14,76LL));
    auto now=clk::now();auto stop=now+chrono::seconds(239);
    vector<int>ord={0,1,2,4,21,27,32,33,104};
    for(int i=0;i<124;i++)if(find(ord.begin(),ord.end(),i)==ord.end())ord.push_back(i);
    for(int i:ord){
        ci=i;auto until=clk::now()+chrono::milliseconds(440);
        do{epoch();}while(clk::now()<until);
    }
    while(clk::now()<stop){
        vector<int>bag;
        for(int i=0;i<124;i++){
            int r=F[i].elite.empty()?32:F[i].elite[0].k.first;
            if(r<=13)goto finish;
            int k=r>14?(excluded(i)?20:7):(excluded(i)?0:2);
            for(int j=0;j<k;j++)bag.push_back(i);
        }
        ci=bag[rnd(bag.size())];epoch();
    }
    finish:
    cout<<"trials "<<trials<<" feasible proposals "<<passed<<" epochs "<<epochs<<endl;
    for(int i=0;i<124;i++)if(!F[i].elite.empty()){
        auto &a=F[i].elite[0];cout<<i<<" "<<a.k.first<<" "<<a.k.second;
        for(int x:a.v)cout<<" "<<x;cout<<endl;
    }
}
'''
def verify(i,v):
    g,w,C=cases[i]; m,adj,_,_=metadata[g]
    assert len(v)==32 and tuple(v.count(t) for t in range(m))==w
    blue=lambda a,b: (adj[v[a]]>>v[b])&1
    tour=tuple(x for t in range(7) for x in (t,13-t))
    checks=0
    for c in C:
        clq=[a for a in range(32) if c>>v[a]&1]
        assert len(clq)==13
        for j in set(range(32)).difference(clq):
            s=sorted(clq+[j])
            for seq in (tour,tuple(13-x for x in tour)):
                assert any(blue(s[a],s[b]) for a,b in zip(seq,seq[1:]))
                checks+=1
    # Independent DP keyed by the first directed edge, counting each longest
    # traversal at that edge exactly once (no interval boundary summation).
    lengths={}; counts={}
    for span in range(1,32):
        for a in range(32-span):
            b=a+span
            for i,j in ((a,b),(b,a)):
                if blue(i,j):continue
                nxt=[(j,k) for k in range(a+1,b) if (j,k) in lengths]
                l=max((lengths[e] for e in nxt),default=1)
                lengths[i,j]=l+1
                counts[i,j]=sum(counts[e] for e in nxt if lengths[e]==l) if nxt else 1
    ranks=tuple(max(n for (i,j),n in lengths.items() if (i>j)==o) for o in (True,False))
    mx=max(ranks)
    nums=tuple(sum(counts[i,j] for (i,j),n in lengths.items() if n==mx and (i>j)==o)
               for o in (True,False))
    mask=sum(blue(i,j)<<k for k,(i,j) in enumerate(combinations(range(32),2)))
    tri=sum(blue(i,j)&blue(j,k)&blue(i,k) for i,j,k in combinations(range(32),3))
    assert tri==0 and mask.bit_count()==194
    return ranks,nums,mask,tri,checks

with TemporaryDirectory(prefix="screened-opt194-") as tmp:
    path=Path(tmp);(path/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    data=[]
    for m,adj,aut,cyc in metadata:
        data.extend([m,len(aut),len(cyc),*adj])
        data.extend(t for p in aut for t in p);data.extend(t for p in cyc for t in p)
    data.extend(old+near)
    for g,w,C in cases:data.extend([g,len(C),*w,*C])
    p=subprocess.run([str(path/"s")],input=" ".join(map(str,data)),text=True,
                     capture_output=True,check=True,timeout=260)
    lines=p.stdout.splitlines();print(lines[0],flush=True)
    res={};best=None;hist=Counter()
    for line in lines[1:]:
        i,mx,num,*v=map(int,line.split())
        r,nums,mask,tri,checks=verify(i,v)
        assert mx==max(r) and num==sum(nums)
        hist[mx]+=1;res[i]=(r,nums,checks)
        item=(mx,num,i,r,nums,hex(mask),v,tri)
        if best is None or item<best:best=item
        if mx<=13:print("COUNTEREXAMPLE:",item,flush=True)
        if i in closed:
            print("Cap-13-exhausted case",i,"weights",cases[i][1],"verified rank pair",r,
                  "ordered type word","".join("0123456789A"[x] for x in v),flush=True)
    print("Independently checked",len(res),"screened words; rank histogram",dict(sorted(hist.items())),
          "clique traversal checks",sum(a[2] for a in res.values()))
    print("Previously exhausted cases with a matching rank-14 upper certificate:",
          sorted(i for i in closed if i in res and max(res[i][0])==14))
    print("Best observed (maximum rank, count at that rank, case, ranks, greatest/least counts,"
          " blue mask, type word, triangles of 4960):",best)
```
