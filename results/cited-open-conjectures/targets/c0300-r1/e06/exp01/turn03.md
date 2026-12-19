```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Each run has a fresh filesystem. Regenerate all levels from the octahedron.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;
using L=uint64_t;
using Faces=array<array<unsigned char,3>,28>;
using Dom=array<L,28>;
int pc(U x){return __builtin_popcount(x);}
int pl(L x){return __builtin_popcountll(x);}
int bit(U x){return __builtin_ctz(x);}
int low(L x){return __builtin_ctzll(x);}

struct Tri {
    int m,n,at[16][16]{},deg[16]{},rev[84]{},type[28]{};
    U adj[28]{}, primal[16]{};
    Tri(const Faces& F,int n):m(2*n-4),n(n){
        for(int i=0;i<m;i++)for(int j=0;j<3;j++){
            int u=F[i][j],v=F[i][(j+1)%3];
            at[u][v]=3*i+j; deg[u]++; primal[u]|=1u<<v;
        }
        for(int i=0;i<m;i++){
            int d[3];
            for(int j=0;j<3;j++){
                int u=F[i][j],v=F[i][(j+1)%3];
                d[j]=deg[u];
                int r=at[v][u];
                rev[3*i+j]=r;
                adj[i]|=1u<<(r/3);
            }
            sort(d,d+3);
            type[i]=(d[0]*16+d[1])*16+d[2];
        }
    }
    void check()const{
        for(int u=0;u<n;u++){
            assert(pc(primal[u])==deg[u] && deg[u]>=4 && !(primal[u]>>u&1));
            for(U s=primal[u];s;s&=s-1){
                int v=bit(s);
                assert((primal[v]>>u&1) && pc(primal[u]&primal[v])==2);
            }
        }
        for(int u=0;u<m;u++){
            assert(pc(adj[u])==3 && !(adj[u]>>u&1));
            for(U s=adj[u];s;s&=s-1){
                int v=bit(s);
                assert((adj[v]>>u&1) && !(adj[u]&adj[v]));
            }
        }
    }
    string key(int& aut,int& hits)const{
        int freq=100,chosen=-1;
        for(int i=0;i<m;i++){
            int c=count(type,type+m,type[i]);
            if(c<freq || (c==freq && type[i]<chosen)){freq=c; chosen=type[i];}
        }
        string best;
        int last=-1;
        aut=hits=0;
        for(int f=0;f<m;f++)if(type[f]==chosen)
          for(int k0=0;k0<3;k0++)for(int step:{1,2}){
            signed char lab[28]; memset(lab,-1,m);
            unsigned char q[28]; q[0]=3*f+k0; lab[f]=0;
            char code[84];
            int tail=1,t=0;
            for(int h=0;h<tail;h++){
                int base=(q[h]/3)*3,k=q[h]%3;
                for(int j=0;j<3;j++){
                    int r=rev[base+k],v=r/3;
                    if(lab[v]<0){lab[v]=tail;q[tail++]=r;}
                    code[t++]=lab[v];
                    k+=step; if(k>=3)k-=3;
                }
            }
            assert(tail==m);
            int cmp=best.empty()?-1:memcmp(code,best.data(),t);
            if(cmp<0){best.assign(code,t);aut=hits=0;last=-1;}
            if(cmp<=0){aut++;if(last!=f){hits++;last=f;}}
          }
        return best;
    }
    int alpha(U left)const{
        if(!left)return 0;
        int v=-1,high=-1;
        for(U s=left;s;s&=s-1){
            int u=bit(s),d=pc(adj[u]&left);
            if(d<=1)return 1+alpha(left&~((1u<<u)|adj[u]));
            if(d>high){high=d;v=u;}
        }
        U rest=left^(1u<<v);
        return max(alpha(rest),1+alpha(rest&~adj[v]));
    }
};

int triple[56],ix[256]; L compatible[56]{};
long long budget;
Dom sol;
bool dfs(const Tri& T,const Dom& dom,U left){
    if(!left){sol=dom;return true;}
    if(budget<=0)return false;
    --budget;
    int v=-1,small=100,tie=-1;
    for(U s=left;s;s&=s-1){
        int u=bit(s),k=pl(dom[u]),d=pc(T.adj[u]&left);
        if(k<small || (k==small && d>tie)){v=u;small=k;tie=d;}
    }
    U rest=left^(1u<<v),ns=T.adj[v]&rest;
    pair<int,int> opts[56]; int z=0;
    for(L x=dom[v];x;x&=x-1){
        int k=low(x),score=0; bool ok=true;
        for(U s=ns;s;s&=s-1){
            L a=dom[bit(s)]&compatible[k];
            if(!a){ok=false;break;} score+=pl(a);
        }
        if(ok)opts[z++]={-score,k};
    }
    sort(opts,opts+z);
    for(int j=0;j<z && budget>0;j++){
        int k=opts[j].second;
        Dom a=dom;a[v]=1ull<<k;
        for(U s=ns;s;s&=s-1)a[bit(s)]&=compatible[k];
        if(dfs(T,a,rest))return true;
    }
    return false;
}
bool cover(const Tri& T,array<U,8>& rows){
    Dom a; a.fill((1ull<<56)-1);
    a[0]=1ull<<ix[7]; a[bit(T.adj[0])]=1ull<<ix[56];
    budget=3000;
    if(!dfs(T,a,(1u<<T.m)-1))return false;
    rows.fill(0);
    for(int v=0;v<T.m;v++){
        assert(pl(sol[v])==1);
        int colors=triple[low(sol[v])];
        for(int c=0;c<8;c++)if(colors>>c&1)rows[c]|=1u<<v;
    }
    for(int v=0;v<T.m;v++){
        int cnt=0;
        for(U row:rows)if(row>>v&1){cnt++;assert(!(row&T.adj[v]));}
        assert(cnt==3);
    }
    return true;
}

vector<Faces> grow(const vector<Faces>& level,int n){
    int m=2*n-4;
    unordered_map<string,Faces> out;
    for(const auto& F:level){
        int nxt[16][16],wedge[16][16],deg[16]{},first[16];
        fill(first,first+n,100);
        for(int f=0;f<m;f++)for(int k=0;k<3;k++){
            int u=F[f][k],v=F[f][(k+1)%3];
            nxt[u][v]=F[f][(k+2)%3];wedge[u][v]=f;
            deg[u]++;first[u]=min(first[u],v);
        }
        for(int u=0;u<n;u++){
            int cyc[16],v=first[u],d=deg[u];
            for(int i=0;i<d;i++){cyc[i]=v;v=nxt[u][v];}
            assert(v==first[u]);
            for(int i=0;i<d;i++)for(int j=i+2;j<d;j++){
                if(j-i==d-1)continue;
                Faces C=F;
                for(int h=i;h<j;h++)
                    for(auto& x:C[wedge[u][cyc[h]]])if(x==u)x=n;
                C[m]={(unsigned char)u,(unsigned char)cyc[i],(unsigned char)n};
                C[m+1]={(unsigned char)n,(unsigned char)cyc[j],(unsigned char)u};
                int au,hi;
                out.try_emplace(Tri(C,n+1).key(au,hi),C);
            }
        }
    }
    vector<decltype(out)::const_iterator> order;
    for(auto i=out.cbegin();i!=out.cend();++i)order.push_back(i);
    sort(order.begin(),order.end(),[](auto a,auto b){return a->first<b->first;});
    vector<Faces> result;result.reserve(order.size());
    for(auto i:order)result.push_back(i->second);
    return result;
}
int main(){
    int z=0;
    for(int x=0;x<256;x++)if(pc(x)==3){ix[x]=z;triple[z++]=x;}
    assert(z==56);
    for(int i=0;i<56;i++)for(int j=0;j<56;j++)
        if(!(triple[i]&triple[j]))compatible[i]|=1ull<<j;
    Faces oct{};
    for(int i=0;i<4;i++){
        unsigned char a=i,b=(i+1)%4;
        oct[2*i]={4,a,b};oct[2*i+1]={5,b,a};
    }
    vector<Faces> level{oct};
    for(int n=7;n<=16;n++){
        level=grow(level,n-1);
        if(n<8)continue;
        int m=2*n-4,vt=0,passed=0,retry=0;long long rooted=0;
        map<int,int> hist;bool printed=false;
        for(int i=0;i<(int)level.size();i++){
            auto& F=level[i];Tri T(F,n);T.check();
            int aut,hits;T.key(aut,hits);
            assert(6*m%aut==0);rooted+=6*m/aut;
            int a=T.alpha((1u<<m)-1);
            assert(8*a>=3*m);
            if(hits==m){vt++;continue;}
            hist[a]++;
            array<U,8> rows;
            if(cover(T,rows)){
                passed++;
                if(8*a==3*m && !printed){
                    printed=true;
                    cout<<"SHARP dual-order="<<m<<" index="<<i<<" alpha="<<a<<" edges=";
                    for(int u=0;u<m;u++)for(int v=u+1;v<m;v++)
                        if(T.adj[u]>>v&1)cout<<u<<"-"<<v<<",";
                    cout<<" rows=";for(auto row:rows)cout<<row<<",";cout<<endl;
                }
            }else{
                retry++;
                cout<<"RETRY "<<n<<" "<<i;
                for(int f=0;f<m;f++)for(auto x:F[f])cout<<" "<<int(x);
                cout<<endl;
            }
        }
        cout<<"ORDER "<<m<<" classes="<<level.size()<<" flag-rooted="<<rooted
            <<" VT="<<vt<<" verified-eight-covers="<<passed<<" retries="<<retry
            <<" nonVT-alpha: ";
        for(auto [a,h]:hist)cout<<a<<":"<<h<<" ";cout<<endl;
    }
}
'''
def resolve(n, idx, flat):
    from itertools import combinations
    from fractions import Fraction as Q
    from functools import cache
    from math import lcm
    import networkx as nx
    import numpy as np
    from scipy.optimize import linprog
    from pysat.solvers import Minisat22
    F = list(zip(flat[::3],flat[1::3],flat[2::3]))
    m = len(F)
    G = nx.Graph()
    G.add_nodes_from(range(m))
    owner = {}
    for i,t in enumerate(F):
        for e in combinations(sorted(t),2):
            if e in owner:
                G.add_edge(i,owner[e])
            else:
                owner[e]=i
    def var(v,c): return 8*v+c+1
    with Minisat22() as sat:
        for v in G:
            for six in combinations(range(8),6):
                sat.add_clause([var(v,c) for c in six])
        for u,v in G.edges:
            for c in range(8):
                sat.add_clause([-var(u,c),-var(v,c)])
        for v,start in [(0,0),(min(G[0]),3)]:
            for c in range(8):
                sat.add_clause([var(v,c)*(1 if start<=c<start+3 else -1)])
        sat.conf_budget(20000)
        if sat.solve_limited() is True:
            pos=set(sat.get_model())
            cols=[tuple(c for c in range(8) if var(v,c) in pos)[:3] for v in range(m)]
            assert all(len(s)==3 for s in cols)
            assert all(set(cols[u]).isdisjoint(cols[v]) for u,v in G.edges)
            return "extra-eight-cover"
    aut=list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    orbits=sorted({tuple(sorted({a[v] for a in aut})) for v in G})
    sizes=[len(o) for o in orbits]
    cliques=list(nx.find_cliques(nx.complement(G)))
    profiles=sorted({tuple(len(set(o).intersection(I)) for o in orbits) for I in cliques})
    B=np.array(profiles)
    r=linprog(-np.array(sizes),A_ub=B,b_ub=np.ones(len(B)),bounds=(0,None),method="highs")
    assert r.success
    for limit in (1000,100000,10000000):
        w=[Q(float(x)).limit_denominator(limit) for x in r.x]
        y=[Q(float(-x)).limit_denominator(limit) for x in r.ineqlin.marginals]
        if min(w+y)<0: continue
        if any(sum(a*b for a,b in zip(w,P))>1 for P in profiles): continue
        if any(sum(t*P[k] for t,P in zip(y,profiles))<s for k,s in enumerate(sizes)): continue
        q=sum(s*x for s,x in zip(sizes,w))
        if q!=sum(y): continue
        print("EXACT LP",m,idx,str(q),flush=True)
        if 3*q>8:
            den=lcm(*(x.denominator for x in w))
            weights=[0]*m
            for o,x in zip(orbits,w):
                for v in o: weights[v]=int(den*x)
            nb=[sum(1<<u for u in G[v]) for v in range(m)]
            @cache
            def mwis(mask):
                if not mask: return 0
                b=mask&-mask; v=b.bit_length()-1
                return max(mwis(mask^b),weights[v]+mwis((mask^b)&~nb[v]))
            A=mwis((1<<m)-1)
            assert 8*A<3*sum(weights)
            print("WITNESS cubic edges",sorted(tuple(sorted(e)) for e in G.edges),
                  "triangulation edges",sorted(owner),"weights",weights,"W",sum(weights),"A",A,flush=True)
        return "rational-LP"
    raise ArithmeticError(("uncertified LP",n,idx,F))

from collections import Counter
with TemporaryDirectory(prefix="ht06-") as tmp:
    root=Path(tmp)
    (root/"search.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(root/"search.cpp"),"-o",str(root/"search")],check=True)
    retries=[]
    with subprocess.Popen([str(root/"search")],stdout=subprocess.PIPE,text=True) as p:
        for line in p.stdout:
            if line.startswith("RETRY "):
                n,idx,*flat=map(int,line.split()[1:])
                retries.append((n,idx,flat))
            else:
                print(line.rstrip(),flush=True)
        assert p.wait()==0
    print("Fallback instances:",len(retries),flush=True)
    counts=Counter()
    for n,idx,flat in retries:
        counts[2*n-4,resolve(n,idx,flat)]+=1
    print("Fallback results:",dict(counts),flush=True)
```
