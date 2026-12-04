```python
from itertools import product, combinations
from tempfile import TemporaryDirectory
from pathlib import Path
from time import monotonic
from collections import Counter
import subprocess
import numpy as np
import networkx as nx

# Screen entire families of orders at once. For a cut S|T, let r(u) be the
# least-first red rank from u within S (greatest-first within T). The outward
# crossing-chain rank ending at u, minus one, is <= 13-r(u): the chains
# concatenate. It is also <= 2*i+1, with i the index inward from that end.
# Crossing red edges require two units each from their two endpoint ports.
# Thus clipping a port at 2*its crossing red degree is valid as well.
# Telescoping the ordinary interval ranks INSIDE each side gives:
#   F(S) = M(|S|)-2e_red(S)+sum(r(u)-1)
# where F is exterior-boundary deficit plus internal red-edge excess.
# F(S)+F(T) plus the unused crossing-port capacity is <= 8 for a 16|16 cut.
# The kernels below minimize rigorous lower bounds on these quantities, not
# heuristic scores. A split is never excluded solely because no order was found.
cases=[]
for g in ("G`UkbC","J@JGirWwdE?"):
    G=nx.from_graph6_bytes(g.encode())
    m=len(G)
    A=nx.to_numpy_array(G,nodelist=range(m),dtype=np.int16)
    cs=list(nx.find_cliques(nx.complement(G)))
    if m==8:
        W=[(2,5,4,4,5,3,3,6),(2,5,4,5,5,3,3,5),(2,6,4,4,5,3,3,5)]
    else:
        ran=[(1,1),(1,4),(1,4),(1,6),(2,6),(5,6),(5,6),(1,6),(1,5),(1,1),(1,6)]
        W=np.array(list(product(*(range(a,b+1) for a,b in ran))),np.int16)
        W=W[W.sum(1)==32]
        D=W@A;H=(D==13).astype(np.int16)
        keep=(D.max(1)==13)&((W*D).sum(1)==388)&(((H@A)*H).sum(1)==0)
        for c in cs:keep &= W[:,c].sum(1)<=13
        aut=[list(f[i] for i in range(m)) for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
        W=sorted({min(tuple(w[p].tolist()) for p in aut) for w in W[keep]})
    for w in W:
        cases.append((g,w,[sum(1<<j for j in G[i]) for i in range(m)]))
assert len(cases)==124

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
struct Data{
    unsigned char n=0,e=0,r[11]={};
    short tail=0,base=0,pre=0,half=0;
};
int M(int n){return n<=13?n*(n-1)/2:12*n-78;}
int main(){
    int m;cin>>m;
    int w[11],adj[11],s[11],nstate=1;
    for(int t=0;t<m;t++){cin>>w[t];s[t]=nstate;nstate*=1+w[t];}
    for(int t=0;t<m;t++)cin>>adj[t];
    vector<Data> d(nstate);
    array<int,11> a{};
    vector<int> halves;
    for(int p=1;p<nstate;p++){
        for(int t=0;t<m;t++){if(++a[t]<=w[t])break;a[t]=0;}
        auto& z=d[p];int n=0,mask=0;
        for(int t=0;t<m;t++)if(a[t]){n+=a[t];mask|=1<<t;}
        z.n=n;
        if(n>16)continue;
        int first=__builtin_ctz((unsigned)mask);
        int e=d[p-s[first]].e-1;
        for(int j=0;j<m;j++)if(!(adj[first]>>j&1))e+=a[j];
        z.e=e;
        int best=999,best16=999,prev=999;
        for(int t=0;t<m;t++)if(a[t]){
            auto &minus=d[p-s[t]];
            // Lower bound on the rank with type t as the specified endpoint.
            // Endpoints may be exchanged by reflecting the suborder. For
            // every possible opposite endpoint u, both subintervals give
            // lower bounds; when t-u is red the chain can cross that edge.
            int r=1;
            if(n>1){
                r=99;
                for(int u=0;u<m;u++)if(a[u]>(u==t)){
                    int val=d[p-s[u]].r[t];
                    if(!(adj[t]>>u&1))val=max(val,1+(int)minus.r[u]);
                    r=min(r,val);
                }
            }
            z.r[t]=r;
            best=min(best,minus.tail+r-1);
            best16=min(best16,minus.half+max(r-1,11-2*(16-n)));
            prev=min(prev,(int)minus.pre);
        }
        z.tail=best;z.half=best16;
        z.base=max(0,M(n)-2*e+best);
        z.pre=max(prev,(int)z.base);
        if(n==16)halves.push_back(p);
    }
    int all=nstate-1,minpre=999,minport=999,minstrong=999;
    int npre=0,nport=0,nstrong=0,ntest=0;
    for(int p:halves)if(p<=all-p){
        auto &x=d[p],&y=d[all-p];
        int b=x.pre+y.pre;minpre=min(minpre,b);ntest++;
        if(b>8)continue;
        npre++;
        int b0=max((int)x.pre,M(16)-2*x.e+x.half);
        int b1=max((int)y.pre,M(16)-2*y.e+y.half);
        // F(S) >= pre(S) and F(S)+slack(S) >= port bound.
        b=b0+b1;minport=min(minport,b);
        if(b>8)continue;
        nport++;
        // Optimize the port bound separately for these particular two
        // halves. Add a cap based on the red degree to the whole other half.
        // Perform the local DP only if some cap is actually stronger.
        auto side=[&](int id,int old){
            int h[11],q[11],stride[11],sz=1,clip[11];
            bool improve=false;
            for(int t=0;t<m;t++){
                h[t]=id/s[t]%(1+w[t]);q[t]=w[t]-h[t];
                stride[t]=sz;sz*=1+h[t];
            }
            for(int t=0;t<m;t++){
                int deg=0;for(int u=0;u<m;u++)if(!(adj[t]>>u&1))deg+=q[u];
                clip[t]=12-2*deg;
                if(h[t] && clip[t]>0)improve=true;
            }
            if(!improve)return old;
            vector<short> f(sz);
            int k=0,orig=0;
            array<int,11> a{};
            for(int z=1;z<sz;z++){
                for(int t=0;t<m;t++){
                    k++;orig+=s[t];
                    if(++a[t]<=h[t])break;
                    orig-=a[t]*s[t];k-=a[t];a[t]=0;
                }
                int v=999;
                for(int t=0;t<m;t++)if(a[t])
                    v=min(v,f[z-stride[t]]+max({(int)d[orig].r[t]-1,11-2*(16-k),clip[t]}));
                f[z]=v;
            }
            return max(old,M(16)-2*d[id].e+f.back());
        };
        b=side(p,b0)+side(all-p,b1);minstrong=min(minstrong,b);
        if(b<=8)nstrong++;
    }
    cout<<nstate<<" "<<ntest<<" "<<npre<<" "<<nport<<" "<<nstrong<<" "
        <<minpre<<" "<<minport<<" "<<minstrong<<endl;
}
'''
# Independent check of the cut accounting on small orders by applying the
# general formula with K equal to the true maximum rank of each sample.
def validate():
    import random
    r=random.Random(144)
    for n in range(3,14):
        for run in range(30):
            red={(i,j):r.randrange(2) for i,j in combinations(range(n),2)}
            def dp(seq):
                L={};R={}
                for j,u in enumerate(seq):
                    L[j,j]=R[j,j]=1
                    for i in range(j-1,-1,-1):
                        x,y=R[i,j-1],L[i+1,j]
                        L[i,j],R[i,j]=(max(y,x+1),max(x,y+1)) if red[tuple(sorted((seq[i],u)))] else (y,x)
                return L,R
            L,R=dp(list(range(n)));K=max(max(L.values()),max(R.values()))
            cut=r.randrange(1,n); val=0
            for seq,other in [(list(range(cut)),list(range(cut,n))),
                              (list(range(n-1,cut-1,-1)),list(range(cut)))]:
                _,rr=dp(seq)
                for i,u in enumerate(seq):
                    deg=sum(red[tuple(sorted((u,v)))] for v in other)
                    val+=min(K-rr[i,len(seq)-1],2*i+1,2*deg)
            assert val>=2*sum(red[i,j] for i in range(cut) for j in range(cut,n))
validate()
with TemporaryDirectory(prefix="cut194-") as tmp:
    path=Path(tmp);(path/"test.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"test.cpp"),"-o",str(path/"test")],check=True)
    start=monotonic();done=[];dead=[];tot=Counter()
    for i in list(dict.fromkeys([104,0,1,2,3,72,123]+list(range(124)))):
        if monotonic()-start>246:break
        g,w,A=cases[i]
        tm=monotonic()
        try:
            p=subprocess.run([str(path/"test")],input=" ".join(map(str,[len(w),*w,*A])),
                             text=True,capture_output=True,check=True,timeout=22)
        except subprocess.TimeoutExpired:
            print("case",i,"cut DP timeout, NOT excluded",flush=True)
            continue
        ns,nt,np0,np1,np2,m0,m1,m2=map(int,p.stdout.split())
        done.append(i)
        if not np2:dead.append(i)
        tot.update(dict(cuts=nt,after_prefix=np0,after_position=np1,after_degree=np2))
        if len(done)<=10 or not np2:
            print("case",i,"states",ns,"unordered 16|16 splits",nt,"survive bounds",np0,np1,np2,
                  "minimum charges",m0,m1,m2,"sec",round(monotonic()-tm,2),flush=True)
    print("Completed",len(done),"of 124. Counts",dict(tot),"rigorous order exclusions",dead,
          "incomplete",[i for i in range(124) if i not in done],flush=True)
```
