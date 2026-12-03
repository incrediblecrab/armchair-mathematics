```python
import os, tempfile, subprocess, shutil, itertools, collections, time
import networkx as nx

# Project each witness onto its ACTUAL two high subsets, not just their
# sizes. For each projection test whether the prescribed mixed degrees
# can be realized separately in each 9x8 block, with the rectangle's
# implied zeros. Then propagate compatible profiles along every tree.
# The surviving low-low shape from turn 2 is a three-edge matching.
work = tempfile.mkdtemp(prefix="insert17-", dir=".")
print("workspace", work, flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <vector>
#include <cstdio>
#include <cstring>
#include <unordered_map>
using namespace std;
int bc(int m){return __builtin_popcount((unsigned)m);}
int ix(int m){return __builtin_ctz((unsigned)m);}
struct P{int m,a,o;};
struct Option{P z[2];};
struct Edge{int u,v,lo,hi; vector<Option> ops;};
int H[2][9],F[2][9],mark[2],id[9][9],deg[18];
vector<int> adj[18];
vector<Edge> es;
int uni[2][512],req[2][512];
unsigned allowmix[2][512];
unordered_map<unsigned long long,unsigned> cachemix;
int sizes[18],leaves[18],par[18],pe[18];
vector<int> ords[3];

unsigned mixed(int side,int m){
    // A capacitated Hall test for a 9x8 matrix. Selected low columns
    // forbid rows m. For i rows inside m and j outside, only the rows
    // of largest demands in each group need be tested.
    int a[9],b[9],na=0,nb=0;
    for(int v=0;v<9;v++){
        int d=5-bc(H[side][v]);
        if(m>>v&1)a[na++]=d;else b[nb++]=d;
    }
    sort(a,a+na,greater<int>());sort(b,b+nb,greater<int>());
    unsigned long long key=1;
    for(int i=0;i<na;i++)key=key*7+a[i];
    key=key*7+6;
    for(int i=0;i<nb;i++)key=key*7+b[i];
    auto it=cachemix.find(key);if(it!=cachemix.end())return it->second;
    int sa[10]={},sb[10]={};
    for(int i=0;i<na;i++)sa[i+1]=sa[i]+a[i];
    for(int i=0;i<nb;i++)sb[i+1]=sb[i]+b[i];
    unsigned res=0;
    for(int k=0;k<=3;k++)for(int l=0;l<=5;l++){
        bool ok=true;
        for(int i=0;i<=na&&ok;i++)for(int j=0;j<=nb;j++){
            int cap=k*min(3,j)+(3-k)*min(3,i+j)+l*min(4,j)+(5-l)*min(4,i+j);
            if(sa[i]+sb[j]>cap){ok=false;break;}
        }
        if(ok)res|=1u<<(6*k+l);
    }
    return cachemix[key]=res;
}
int profile(P z){return (z.m*4+z.a)*6+z.o;}
int stamp[512*24],tick=0;
vector<P> solve(int v){
    int side=v/9,d=bc(H[side][v%9]),cap=3+d;
    vector<P> states={{0,0,0}};
    for(int e:adj[v]){
        if(e==pe[v])continue;
        int w=es[e].u+9+es[e].v-v;
        auto offer=solve(w);
        if(offer.empty())return {};
        vector<P> nxt;
        ++tick;
        for(P s:states)for(P t:offer){
            P u={s.m|t.m,s.a+t.a,s.o+t.o};
            if((s.m&t.m)||u.a>3||u.o>5||u.a+u.o>cap)continue;
            int k=profile(u);
            if(stamp[k]!=tick){stamp[k]=tick;nxt.push_back(u);}
        }
        states.swap(nxt);if(states.empty())return {};
    }
    if(pe[v]<0)return {{0,0,0}};
    vector<P> out;
    ++tick;
    for(auto &op:es[pe[v]].ops){
        P t=op.z[1-side],own=op.z[side];
        int k=profile(own);if(stamp[k]==tick)continue;
        for(P s:states)if(!(s.m&t.m)&&s.a+t.a<=3&&s.o+t.o<=5&&s.a+s.o+t.a+t.o<=cap){
            stamp[k]=tick;out.push_back(own);break;
        }
    }
    return out;
}
extern "C" int screen(const int *rows,int a,int b){
    es.clear();for(auto& x:adj)x.clear();
    memset(F,0,sizeof(F)); memset(id,-1,sizeof(id));
    for(int i=0;i<9;i++){
        F[0][i]=rows[i];
        for(int j=0;j<9;j++)if(rows[i]>>j&1){
            F[1][j]|=1<<i; int e=es.size();id[i][j]=e;
            es.push_back({i,j,4,11,{}});adj[i].push_back(e);adj[9+j].push_back(e);
        }
    }
    memcpy(H,F,sizeof(F));H[0][a]|=1<<b;H[1][b]|=1<<a;
    mark[0]=a;mark[1]=b;
    fill(par,par+18,-2);fill(pe,pe+18,-1);
    int nc=0;
    for(int r=0;r<18;r++)if(par[r]==-2){
        auto& order=ords[nc++];order.clear();order.push_back(r);par[r]=-1;
        for(unsigned t=0;t<order.size();t++){
            int v=order[t];sizes[v]=1;leaves[v]=(adj[v].size()==1);
            for(int e:adj[v]){
                int w=es[e].u+9+es[e].v-v;
                if(w==par[v])continue;
                par[w]=v;pe[w]=e;order.push_back(w);
            }
        }
        for(int t=order.size()-1;t>0;t--){
            int v=order[t],p=par[v];sizes[p]+=sizes[v];leaves[p]+=leaves[v];
        }
        for(unsigned t=1;t<order.size();t++){
            int v=order[t],l=max(4,1+sizes[v]+2*leaves[v]);
            int h=min(11,14-(sizes[r]-sizes[v])-2*(leaves[r]-leaves[v]));
            auto& e=es[pe[v]];
            if(v<9){e.lo=l;e.hi=h;}else{e.lo=15-h;e.hi=15-l;}
        }
    }
    for(int s=0;s<2;s++){
        int base[512]={};
        req[s][0]=uni[s][0]=0;
        for(int m=1;m<512;m++){
            int i=ix(m),prev=m&(m-1);
            uni[s][m]=uni[s][prev]|H[s][i];
            base[m]=base[prev]|F[s][i];
            // Expansion in the BASE already holds without the new cell.
            int z=bc(m)+3-bc(base[m]);
            for(int bits=m;bits;bits&=bits-1)z=max(z,req[s][m^(bits&-bits)]);
            req[s][m]=z;
            allowmix[s][m]=mixed(s,m);
        }
    }
    for(int I=1;I<512;I++){
        int free=511^uni[0][I],r=bc(I);
        for(int ys=uni[0][I];ys;ys&=ys-1){
            int y=ix(ys),hit=I&H[1][y];
            if(bc(hit)!=1)continue;
            int x=ix(hit),ei=id[x][y];if(ei<0)continue;
            auto& e=es[ei];
            for(int sub=free;;sub=(sub-1)&free){
                int J=sub|(1<<y),c=bc(J);
                for(int t=max(r,e.lo);t<=min(15-c,e.hi);t++){
                    int p=t-r,q=15-t-c;
                    if(p>8||q>8||req[0][I]>8-q||req[1][J]>8-p)continue;
                    for(int pr=max(0,p-5);pr<=min(3,p);pr++){
                        if(p&&p+3-pr>9-c)continue;
                        if(!(allowmix[1][J]>>(pr*6+p-pr)&1))continue;
                        for(int qc=max(0,q-5);qc<=min(3-pr,q);qc++){
                            if(q&&q+3-qc>9-r)continue;
                            if(!(allowmix[0][I]>>(qc*6+q-qc)&1))continue;
                            e.ops.push_back({{{I,pr,p-pr},{J,qc,q-qc}}});
                        }
                    }
                }
                if(!sub)break;
            }
        }
    }
    for(auto &e:es)if(e.ops.empty())return 0;
    for(int k=0;k<nc;k++)if(solve(ords[k][0]).empty())return 1;
    return 2;
}
'''
cpp=os.path.join(work,"projection.cpp")
with open(cpp,"w") as f:f.write(src)
so=os.path.join(work,"projection.so")
subprocess.run([shutil.which("g++") or "c++","-std=c++17","-O3","-shared","-fPIC",cpp,"-o",so],check=True)
import ctypes as ct
screen=ct.CDLL(os.path.abspath(so)).screen
A=ct.c_int*9
screen.argtypes=[ct.POINTER(ct.c_int),ct.c_int,ct.c_int]
def code(adj,c,v,p):
    return c[v],tuple(sorted(code(adj,c,w,v) for w in adj[v] if w!=p))
groups=collections.defaultdict(list)
for n in range(1,10):
    for G in ([nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)):
        adj=tuple(tuple(G[v]) for v in range(n))
        if max(map(len,adj))>4 or n+2*sum(len(l)==1 for l in adj)>13:continue
        centers=nx.center(G);c0=nx.bipartite.color(G);seen=set()
        for flip in range(2):
            col=tuple(c0[v]^flip for v in range(n))
            key=min(code(adj,col,v,-1) for v in centers)
            if key in seen:continue
            seen.add(key)
            rr=[i for i in range(n) if col[i]==0];cc=[i for i in range(n) if col[i]==1]
            rows=tuple(sum(1<<j for j,y in enumerate(cc) if y in adj[x]) for x in rr)
            opts=[];used=set()
            for a,b in itertools.product([-1]+rr,[-1]+cc):
                if a>=0 and b in adj[a]:continue
                mc=tuple(2*col[v]+int(v in (a,b)) for v in range(n))
                mk=min(code(adj,mc,v,-1) for v in centers)
                if mk in used:continue
                used.add(mk);opts.append((mk,rr.index(a) if a>=0 else -1,cc.index(b) if b>=0 else -1))
            groups[n].append((key,rows,len(cc),opts))
stats=collections.Counter(); parts=collections.defaultdict(collections.Counter)
out=os.path.join(work,"survivors.txt")
with open(out,"w") as ff:
    for ns in itertools.combinations_with_replacement(range(1,10),3):
        if sum(ns)!=18:continue
        for g in itertools.product(*(groups[n] for n in ns)):
            if sum(len(t[1]) for t in g)!=9 or any(ns[i]==ns[i+1] and g[i][0]>g[i+1][0] for i in (0,1)):continue
            ro=[0,len(g[0][1]),len(g[0][1])+len(g[1][1])]
            co=[0,g[0][2],g[0][2]+g[1][2]]
            rows=tuple(z<<co[i] for i in range(3) for z in g[i][1])
            arr=A(*rows)
            for op in itertools.product(*(t[3] for t in g)):
                if any(g[i][0]==g[i+1][0] and op[i][0]>op[i+1][0] for i in (0,1)):continue
                aa=[ro[i]+z[1] for i,z in enumerate(op) if z[1]>=0]
                bb=[co[i]+z[2] for i,z in enumerate(op) if z[2]>=0]
                if len(aa)!=1 or len(bb)!=1:continue
                a,b=aa[0],bb[0]
                rc=screen(arr,a,b); stats[rc]+=1;parts[ns][rc]+=1
                if rc==2:print(*rows,a,b,file=ff)
        if ns in parts:print(ns,sorted(parts[ns].items()),flush=True)
print("0=no individual rectangle, 1=no joint packing, 2=survivor:",dict(stats))
print("first five survivors as 9 F-row masks then marked row/col:")
with open(out) as f:print("".join(itertools.islice(f,5)))
```
