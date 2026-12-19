```python
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import networkx as nx
import numpy as np

# Search orders, not colorings. Once an order passes every clique-plus-one
# test, accept only moves that still pass. Score by the exact interval ranks
# and counts at the end; the floating-point score is only a move heuristic.
cases = []
for g6 in ("G`UkbC", "J@JGirWwdE?"):
    G = nx.from_graph6_bytes(g6.encode())
    m = len(G)
    A = nx.to_numpy_array(G, nodelist=range(m), dtype=np.int16)
    cs = list(nx.find_cliques(nx.complement(G)))
    if m == 8:
        W = [(2,5,4,4,5,3,3,6),(2,5,4,5,5,3,3,5),(2,6,4,4,5,3,3,5)]
    else:
        ranges = [(1,1),(1,4),(1,4),(1,6),(2,6),(5,6),
                  (5,6),(1,6),(1,5),(1,1),(1,6)]
        W = np.array(list(product(*(range(a,b+1) for a,b in ranges))),np.int16)
        W = W[W.sum(1)==32]
        D = W@A
        H = (D==13).astype(np.int16)
        keep = (D.max(1)==13)&((W*D).sum(1)==388)&(((H@A)*H).sum(1)==0)
        for c in cs: keep &= W[:,c].sum(1)<=13
        aut = [list(f[i] for i in range(m))
               for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
        W = sorted({min(tuple(w[p].tolist()) for p in aut) for w in W[keep]})
    for w in W:
        C = [sum(1<<j for j in c) for c in cs if sum(w[j] for j in c)==13]
        adj = [sum(1<<j for j in G[i]) for i in range(m)]
        cases.append((g6,tuple(w),adj,C))
assert len(cases)==124

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <iostream>
#include <random>
#include <tuple>
#include <vector>
using namespace std;
using W=array<int,32>;
using Key=tuple<int,int,long long>;
using Clock=chrono::steady_clock;
int m,w[16],adj[16],nc,C[16],gap[8192];
int tour[2][14];
mt19937 rng(194032);
int ri(int n){return rng()%n;}
double unit(){return (rng()+0.5)/4294967296.;}
int screen(const W& v,bool quick){
    int bad=0;
    for(int h=0;h<nc;h++){
        int nb[16]={},need[16]={},p=0;
        for(int t:v){
            if(C[h]>>t&1){
                int z=adj[t]&~C[h],b=1<<p++;
                while(z){int j=__builtin_ctz((unsigned)z);z&=z-1;nb[j]|=b;}
            }else need[t]|=1<<p;
        }
        assert(p==13);
        for(int t=0;t<m;t++)if(need[t]){
            int k=need[t]&~gap[nb[t]];
            if(quick && k)return 1;
            bad+=__builtin_popcount((unsigned)k);
        }
    }
    return bad;
}
double soft(const W& v,double q){
    // Generating polynomial for the numbers of embedded red traversals.
    // The accumulator takes each orientation once per subset.
    double l[32],r[32],sum=0;
    for(int j=0;j<32;j++){
        l[j]=r[j]=1;
        int a=adj[v[j]];
        for(int i=j-1;i>=0;i--){
            double x=r[i],y=l[i+1];
            if(!(a>>v[i]&1)){l[i]=y+q*x;r[i]=x+q*y;}
            else l[i]=y;
        }
        sum+=l[0];
    }
    for(double z:r)sum+=z;
    return log(sum)/log(q);
}
struct Result{int l,r;long long nl,nr;};
Result exact(const W& v){
    int mxl=1,mxr=1,L[32],R[32];
    long long lc[32][15]={},rc[32][15]={},nl=0,nr=0;
    for(int j=0;j<32;j++){
        L[j]=R[j]=1;lc[j][1]=rc[j][1]=1;
        for(int i=j-1;i>=0;i--){
            int x=R[i],y=L[i+1];
            bool red=!(adj[v[i]]>>v[j]&1);
            L[i]=red?max(y,1+x):y;
            R[i]=red?max(x,1+y):x;
            mxl=max(mxl,L[i]);mxr=max(mxr,R[i]);
            for(int k=14;k>=2;k--){
                lc[i][k]=lc[i+1][k]+(red?rc[i][k-1]:0);
                if(red)rc[i][k]+=lc[i+1][k-1];
            }
        }
        nl+=lc[0][14];
    }
    for(int i=0;i<32;i++)nr+=rc[i][14];
    return {mxl,mxr,nl,nr};
}
void move(W& v){
    int i=ri(32),j=ri(32);
    if(i>j)swap(i,j);
    switch(ri(12)){
        case 0:case 1:reverse(v.begin()+i,v.begin()+j+1);break;
        case 2:case 3:rotate(v.begin()+i,v.begin()+j,v.begin()+j+1);break;
        case 4:case 5:rotate(v.begin()+i,v.begin()+i+1,v.begin()+j+1);break;
        case 6:{int k=ri(32);swap(v[i],v[k]);swap(v[j],v[k]);break;}
        case 7:case 8:if(i<31)swap(v[i],v[i+1]);break;
        default:swap(v[i],v[j]);
    }
}
int main(){
    for(int o=0;o<2;o++)for(int k=0;k<14;k++){
        int x=k%2?13-k/2:k/2;tour[o][k]=o?13-x:x;
    }
    for(int s=0;s<8192;s++)for(int k=0;k<14;k++){
        bool hit[2]={};
        for(int o=0;o<2;o++)for(int p=0;p<13;p++){
            int i=tour[o][p],j=tour[o][p+1];
            if(j==k)swap(i,j);
            if(i==k && (s>>(j-(j>k))&1))hit[o]=true;
        }
        if(hit[0]&&hit[1])gap[s]|=1<<k;
    }
    int N;cin>>N;
    vector<W> archive;
    vector<array<int,16>> profiles;
    vector<int> ms;
    for(int ci=0;ci<N;ci++){
        cin>>m>>nc;
        for(int i=0;i<m;i++)cin>>adj[i];
        for(int i=0;i<m;i++)cin>>w[i];
        for(int i=0;i<nc;i++)cin>>C[i];
        W base,best;
        int p=0;
        for(int i=0;i<m;i++)for(int k=0;k<w[i];k++)base[p++]=i;
        Key bestkey={100,100,0};
        Result br{0,0,0,0};
        vector<pair<int,int>> dist;
        for(int j=0;j<(int)archive.size();j++)if(ms[j]==m){
            int d=0;for(int t=0;t<m;t++)d+=abs(profiles[j][t]-w[t]);
            dist.emplace_back(d,j);
        }
        sort(dist.begin(),dist.end());
        auto until=Clock::now()+chrono::milliseconds(1700);
        int trials=0,feas=0;
        for(int epoch=0;Clock::now()<until;epoch++){
            W v=base;
            if(epoch%5==1 || (dist.empty() && get<0>(bestkey)==100))
                shuffle(v.begin(),v.end(),rng);
            else if(!dist.empty() && (epoch%3==0 || get<0>(bestkey)==100)){
                int j=dist[ri(min(4,(int)dist.size()))].second;
                v=archive[j];
                vector<int> surplus,missing;
                array<int,16> left=profiles[j];
                array<int,32> pos;
                for(int k=0;k<32;k++)pos[k]=k;
                shuffle(pos.begin(),pos.end(),rng);
                for(int k:pos)if(left[v[k]]>w[v[k]]){--left[v[k]];surplus.push_back(k);}
                for(int t=0;t<m;t++)for(int k=left[t];k<w[t];k++)missing.push_back(t);
                shuffle(missing.begin(),missing.end(),rng);
                for(int k=0;k<(int)missing.size();k++)v[surplus[k]]=missing[k];
            }else if(get<0>(bestkey)<100)v=best;
            double q=epoch%3==0?128.:epoch%3==1?16.:1024.;
            int bad=screen(v,false);
            double cost=soft(v,q),record=1e100;
            const int steps=9000;
            double temp=(epoch%5==2?.09:.47),decay=pow(.005/temp,1./steps);
            for(int st=0;st<steps;st++,temp*=decay){
                if(!bad && cost<record){
                    record=cost;
                    auto b=exact(v);
                    Key key={max(b.l,b.r),0,b.nl+b.nr};
                    if(key<bestkey){bestkey=key;best=v;br=b;}
                    if(get<0>(bestkey)<=13)break;
                }
                W u=v;move(u);trials++;
                if(u==v)continue;
                int nb=screen(u,bad==0);
                if(!bad && nb)continue;
                if(!nb)feas++;
                double val=soft(u,q);
                double delta=(nb-bad)*1.25+(val-cost)*(bad?.12:1.);
                if(delta<=0 || unit()<exp(-delta/(bad?max(.16,temp):temp))){
                    v=u;cost=val;bad=nb;
                }
            }
            if(get<0>(bestkey)<=13)break;
        }
        if(get<0>(bestkey)==100){
            cout<<ci<<" NO_SCREEN_MODEL "<<trials<<endl;continue;
        }
        assert(!screen(best,false));
        array<int,16> profile={};for(int t:best)profile[t]++;
        for(int i=0;i<m;i++)assert(profile[i]==w[i]);
        archive.push_back(best);profiles.push_back(profile);ms.push_back(m);
        cout<<ci<<" MODEL "<<br.l<<" "<<br.r<<" "<<br.nl<<" "<<br.nr<<" "
            <<trials<<" "<<feas;
        for(int t:best)cout<<" "<<t;
        cout<<endl;
        if(max(br.l,br.r)<=13)break;
    }
}
'''
def verify(case,v):
    g,w,A,C=case
    assert len(v)==32 and tuple(v.count(i) for i in range(len(w)))==w
    blue=lambda i,j: (A[v[i]]>>v[j])&1
    tour=[x for k in range(7) for x in (k,13-k)]
    for c in C:
        z=[i for i in range(32) if c>>v[i]&1]
        assert len(z)==13
        for j in set(range(32)).difference(z):
            sub=sorted(z+[j])
            for t in (tour,[13-x for x in tour]):
                assert any(blue(sub[x],sub[y]) for x,y in zip(t,t[1:]))
    L,R={},{}
    for i in reversed(range(32)):
        L[i,i]=R[i,i]=1
        for j in range(i+1,32):
            x,y=R[i,j-1],L[i+1,j]
            L[i,j],R[i,j]=(y,x) if blue(i,j) else (max(y,x+1),max(x,y+1))
    # Independent counting recurrence: prescribe the first two vertices,
    # then choose the third strictly between them. Counts each 14-subset
    # once for the given orientation, including when its path is extendible.
    D={(i,j):int(not blue(i,j)) for i in range(32) for j in range(32) if i!=j}
    for size in range(3,15):
        D={(i,j):sum(D[j,k] for k in range(min(i,j)+1,max(i,j))) if not blue(i,j) else 0
           for i,j in D}
    return (max(L.values()),max(R.values()),sum(x for (i,j),x in D.items() if i>j),
            sum(x for (i,j),x in D.items() if i<j))

with TemporaryDirectory(prefix="rank194-") as tmp:
    path=Path(tmp)
    (path/"run.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"run.cpp"),"-o",str(path/"run")],check=True)
    data=[str(len(cases))]
    for _,w,A,C in cases:
        data.append(" ".join(map(str,[len(w),len(C),*A,*w,*C])))
    result=subprocess.run([str(path/"run")],input="\n".join(data),text=True,
                          capture_output=True,check=True,timeout=245)

hist=Counter()
closest=None
missing=[]
tests=trials=0
for line in result.stdout.splitlines():
    f=line.split()
    i=int(f[0])
    if f[1]!="MODEL":
        missing.append(i)
        continue
    l,r,nl,nr,ntry,nfeas,*v=map(int,f[2:])
    assert verify(cases[i],v)==(l,r,nl,nr)
    tests+=38*len(cases[i][3])
    trials+=ntry
    hist[max(l,r)]+=1
    item=(max(l,r),nl+nr,i,l,r,nl,nr,v)
    if closest is None or item<closest: closest=item
print("Verified screen orders:",sum(hist.values()),"missing:",missing,
      "individual clique traversal checks:",tests,"proposed moves:",trials)
print("Histogram of best observed maximum rank (upper bounds only):",dict(sorted(hist.items())))
if closest:
    _,_,i,l,r,nl,nr,v=closest
    g,w,A,_=cases[i]
    blue=lambda a,b:(A[v[a]]>>v[b])&1
    mask=sum(blue(a,b)<<k for k,(a,b) in enumerate(combinations(range(32),2)))
    tri=sum(blue(a,b)&blue(a,c)&blue(b,c) for a,b,c in combinations(range(32),3))
    assert tri==0 and mask.bit_count()==194
    print("COUNTEREXAMPLE" if max(l,r)<=13 else "Closest screened order, NOT a counterexample",
          "case",i,"quotient",repr(g),"weights",w,"order",v,"blue mask",hex(mask),
          "max ranks greatest/least",l,r,"red 14-counts greatest/least",nl,nr,
          "blue triangles",tri,"of 4960")
```
