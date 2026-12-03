```python
import os, subprocess, tempfile, time
from itertools import combinations
import networkx as nx
from pysat.solvers import Glucose3, Minisat22

# Group lobes by their suppressed cubic base. One Tait coloring certifies
# EVERY marked edge of that base, not just the edges of one color:
# rename the marked edge's color to P. Keep the two non-P classes ordinary.
# Replace uv in P by ur,rv. The conflict graph of this new matching-like
# set is connected, has maximum degree four, and ur,rv have degree <=3.
# Greedy in reverse spanning-tree order rooted at ur gives four colors.
# The stub sees only ur,rv among strong edges, so can take a third color.
# For non-Tait bases check every marked-edge orbit directly instead.

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
using namespace std;
using U=uint32_t;using W=uint64_t;
inline U b(int i){return U(1)<<i;} inline int lo(U x){return __builtin_ctz(x);}
inline int sz(U x){return __builtin_popcount(x);}
inline W f(int i){return W(1)<<i;} inline int lw(W x){return __builtin_ctzll(x);}
void must(bool t){if(!t){puts("ERROR invariant");fflush(stdout);exit(3);}}
int n,g;U A[26]; int od[26],lab[26], eu[40],ev[40],ix[26][26],par[40],m;
int findp(int a){return par[a]==a?a:par[a]=findp(par[a]);}
bool autmode;
bool cmpbfs(int i,int p,int k,U seen){
    if(i==p){
        if(autmode) for(int j=0;j<m;j++){
            int h=ix[od[eu[j]]][od[ev[j]]];
            par[findp(j)]=findp(h);
        }
        return false;
    }
    if(i==k || od[i]>=p) return false;
    U a=A[od[i]],fresh=a&~seen,s=(b(sz(fresh))-1)<<k;
    for(U t=a&seen;t;t&=t-1)s|=b(lab[lo(t)]);
    U d=s^A[i];if(d)return (s&(d&-d))!=0;
    int j=k;for(U t=fresh;t;t&=t-1){int v=lo(t);od[j]=v;lab[v]=j++;}
    if(cmpbfs(i+1,p,j,seen|fresh))return true;
    if(j==k+2){
        swap(od[k],od[k+1]);lab[od[k]]=k;lab[od[k+1]]=k+1;
        if(cmpbfs(i+1,p,j,seen|fresh))return true;
    }
    return false;
}
int cy[10];
bool orient(int p){
    U seen=0;for(int i=0;i<g;i++){od[i]=cy[i];lab[od[i]]=i;seen|=b(od[i]);}
    return cmpbfs(0,p,g,seen);
}
bool own(int p){
    for(int s=0;s<g;s++)for(int dir:{1,-1}){
        for(int i=0;i<g;i++)cy[i]=(s+dir*i+g)%g;
        if(orient(p))return false;
    }
    return true;
}
bool cycles(int i,U seen){
    int u=cy[i-1];
    if(i==g)return (A[u]&b(cy[0])) && orient(n);
    U options=A[u]&~seen;
    if(i==g-1)options&=A[cy[0]];
    for(;options;options&=options-1){
        int v=lo(options);cy[i]=v;if(cycles(i+1,seen|b(v)))return true;
    }
    return false;
}
W inc[26],N1[40],N2[40];int q[40],mask[26];
bool paint3(int j){
    if(j==m)return true;
    int u=eu[j],v=ev[j],opts=(~(mask[u]|mask[v]))&7;
    if(!u)opts&=b(j);
    for(;opts;opts&=opts-1){
        int t=opts&-opts;q[j]=lo(t);
        mask[u]^=t;mask[v]^=t;
        if(paint3(j+1))return true;
        mask[u]^=t;mask[v]^=t;
    }
    return false;
}
bool hasbridge(){
    int num[26]{},low[26]{},t=0;bool br=false;
    auto dfs=[&](auto&& self,int v,int p)->void{
        low[v]=num[v]=++t;
        for(U x=A[v];x;x&=x-1){
            int w=lo(x);if(w==p)continue;
            if(num[w])low[v]=min(low[v],num[w]);else{
                self(self,w,v);low[v]=min(low[v],low[w]);if(low[w]>num[v])br=true;
            }
        }
    };dfs(dfs,0,-1);return br;
}
int col[40],dom[40],calls;
bool solve(W todo,int used){
    if(!todo)return true;
    if(++calls>3500)return false;
    int k=-1,best=7,score=-1;
    for(W x=todo;x;x&=x-1){
        int j=lw(x),d=sz(dom[j]);if(d>best)continue;
        int s=__builtin_popcountll(N2[j]&todo);
        if(d<best||s>score){best=d;score=s;k=j;}
    }
    int opts=dom[k];
    for(int p:{3,60}){int u=p&~used;opts&=~(u&(u-1));}
    todo^=f(k);
    for(;opts;opts&=opts-1){
        int t=opts&-opts,c=lo(t);W hit=0;bool ok=true;
        for(W z=(c<2?N1[k]:N2[k])&todo;z;z&=z-1){
            int h=lw(z);if(dom[h]&t){hit|=f(h);dom[h]^=t;if(!dom[h]){ok=false;break;}}
        }
        col[k]=c;if(ok&&solve(todo,used|t))return true;
        for(;hit;hit&=hit-1)dom[lw(hit)]|=t;
        if(calls>3500)break;
    }
    return false;
}
int su[40],sv[40],mm;
void checkword(){
    must(col[mm-1]==2);
    for(int c=0;c<6;c++){
        U V=0;
        for(int j=0;j<mm;j++)if(col[j]==c){
            U e=b(su[j])|b(sv[j]);must(!(e&V));V|=e;
        }
        if(c>=2)for(int j=0;j<mm;j++)if((V&b(su[j]))&&(V&b(sv[j])))must(col[j]==c);
    }
}
long long bases,Ibase,Nbase,Iroot,Nroot,hard,brbase,brroot,directI,visits;
uint64_t sig;
void mark(int k,bool tait,bool force){
    if(tait&&!force)return;
    mm=0;memset(inc,0,sizeof inc);
    auto edge=[](int u,int v,int c){
        su[mm]=u;sv[mm]=v;col[mm]=c;inc[u]|=f(mm);inc[v]|=f(mm++);
    };
    for(int j=0;j<m;j++)if(j!=k){
        int c=-1;
        if(tait && q[j]!=q[k])c=(q[j]-q[k]+3)%3-1;
        edge(eu[j],ev[j],c);
    }
    edge(eu[k],n,-1);edge(ev[k],n,-1);edge(n,n+1,2);
    for(int j=0;j<mm;j++)N1[j]=(inc[su[j]]|inc[sv[j]])&~f(j);
    for(int j=0;j<mm;j++){
        W h=N1[j];for(W x=N1[j];x;x&=x-1)h|=N1[lw(x)];N2[j]=h&~f(j);
    }
    if(tait){
        W todo=0;for(int j=0;j<mm-1;j++)if(col[j]<0)todo|=f(j);
        int order[40],len=1;order[0]=mm-3;W seen=f(mm-3);
        for(int j=0;j<len;j++){
            int e=order[j];W nb=N2[e]&todo;
            must(__builtin_popcountll(nb)<=(j==0?3:4));
            for(W x=nb&~seen;x;x&=x-1){order[len++]=lw(x);seen|=x&-x;}
        }
        must(seen==todo);
        while(len){
            int e=order[--len],opt=60;
            for(W x=N2[e]&todo;x;x&=x-1)if(col[lw(x)]>=2)opt&=~b(col[lw(x)]);
            must(opt);col[e]=lo(opt);
        }
        W h=N2[mm-1]&todo;must(sz(uint32_t(0))==0 && __builtin_popcountll(h)==2);
        int t=60;for(;h;h&=h-1)t&=~b(col[lw(h)]);
        int c=lo(t);col[mm-1]=c;
        for(int j=0;j<mm;j++)if(col[j]==2)col[j]=c;else if(col[j]==c)col[j]=2;
        ++directI;
    }else{
        fill(dom,dom+mm,63);
        for(W x=N2[mm-1];x;x&=x-1)dom[lw(x)]^=4;
        calls=0;
        if(!solve(f(mm-1)-1,4)){
            ++hard;
            printf("SAT %d",n+2);for(int j=0;j<mm;j++)printf(" %d %d",su[j],sv[j]);
            puts("");fflush(stdout);return;
        }
    }
    checkword();
    for(int j=0;j<mm;j++)sig=(sig^uint64_t(6*(26*su[j]+sv[j])+col[j]))*1099511628211ULL;
}
void hit(){
    m=0;
    for(int i=0;i<n;i++)for(U s=A[i]&~(b(i+1)-1);s;s&=s-1){
        int j=lo(s);eu[m]=i;ev[m]=j;ix[i][j]=ix[j][i]=m;par[m]=m;++m;
    }
    autmode=true;
    for(int s=0;s<n;s++){
        cy[0]=s;if(cycles(1,b(s))){autmode=false;return;}
    }
    autmode=false;++bases;
    bool bridge=hasbridge(),tait=false;
    if(!bridge){memset(mask,0,sizeof mask);tait=paint3(0);}
    if(tait){
        ++Ibase;
        for(int i=0;i<n;i++){int qmask=0;for(U s=A[i];s;s&=s-1)qmask|=b(q[ix[i][lo(s)]]);
                              must(qmask==7);}
    }else ++Nbase;
    if(bridge)++brbase;
    for(int j=0;j<m;j++)if(findp(j)==j){
        if(tait)++Iroot;else ++Nroot;
        if(bridge)++brroot;
        mark(j,tait,Ibase<=32||!(Ibase%8192));
    }
}
inline void toggle(int i,int j){A[i]^=b(j);A[j]^=b(i);}
U ball(int i,int d){
    U V=b(i),front=V;
    while(front&&d-->0){
        U z=0;for(;front;front&=front-1)z|=A[lo(front)];front=z&~V;V|=front;
    }
    return V;
}
void gen(int i,int k){
    ++visits;
    if(i==k){if(k==n)hit();return;}
    int d=3-sz(A[i]);must(d>=0&&d<=2);
    U pool=(b(k)-1)&~(b(i+1)-1)&~A[i];
    for(U x=pool;x;x&=x-1)if(sz(A[lo(x)])==3)pool^=x&-x;
    if(d&&pool&&g>3)pool&=~ball(i,g-2);
    auto step=[&](U old,int fresh){
        if(k+fresh>n)return;
        U add=old|((b(fresh)-1)<<k);
        for(U x=add;x;x&=x-1)toggle(i,lo(x));
        // A repeated canonical check is unnecessary on deterministic rows.
        if((!d && i+1<n)||own(i+1))gen(i+1,k+fresh);
        for(U x=add;x;x&=x-1)toggle(i,lo(x));
    };
    step(0,d);
    if(d)for(U x=pool;x;x&=x-1){
        U a=x&-x;step(a,d-1);
        if(d==2){
            U y=x^a;if(g>3&&y)y&=~ball(lo(a),g-3);
            for(;y;y&=y-1)step(a|(y&-y),0);
        }
    }
}
int main(int argc,char**argv){
    n=atoi(argv[1]);g=atoi(argv[2]);
    for(int j=0;j<g;j++)toggle(j,(j+1)%g);
    int st=0,k=g;
    if(g>=5){
        if(2*g>n){printf("DONE n=%d girth=%d bases=0\n",n,g);return 0;}
        for(int i=0;i<g;i++)toggle(i,k++);
        st=g;
    }
    sig=14695981039346656037ULL;
    gen(st,k);
    printf("DONE n=%d girth=%d bases=%lld Tait=%lld nonTait=%lld bridgeBases=%lld "
           "rootedTait=%lld rootedNonTait=%lld rootedBridge=%lld "
           "greedyWitnesses=%lld SATfallback=%lld nodes=%lld fnv=%016llx\n",
           n,g,bases,Ibase,Nbase,brbase,Iroot,Nroot,brroot,directI,hard,visits,(unsigned long long)sig);
}
'''

def cnf(E, fixed=None):
    G=nx.Graph(E)
    L=nx.line_graph(G)
    ix={tuple(sorted(e)):i for i,e in enumerate(E)}
    C=[]
    for e in L:
        i=ix[tuple(sorted(e))]
        row=list(range(6*i+1,6*i+7))
        C.append(row)
        C.extend([-a,-b] for a,b in combinations(row,2))
        for h,d in nx.single_source_shortest_path_length(L,e,cutoff=2).items():
            j=ix[tuple(sorted(h))]
            if j>i:
                C.extend([-row[c],-(6*j+c+1)] for c in range(0 if d==1 else 2,6))
    return C+([[6*fixed+3]] if fixed is not None else [])

def fallback(line):
    a=list(map(int,line.split()[1:]));N=a[0];E=list(zip(a[1::2],a[2::2]))
    C=cnf(E,len(E)-1)
    with Glucose3(bootstrap_with=C) as s:
        if s.solve():
            pos=set(s.get_model())
            word=[next(c for c in range(6) if 6*i+c+1 in pos) for i in range(len(E))]
            assert word[-1]==2
            for c in range(6):
                F={e for e,v in zip(E,word) if v==c}
                V={v for e in F for v in e}
                assert len(V)==2*len(F)
                assert c<2 or {e for e in E if set(e)<=V}==F
            return
    n=N-1;r=n-1
    H=[(k*n+u,k*n+v) for k in range(3) for u,v in E[:-1]]+[(k*n+r,3*n) for k in range(3)]
    print("FAILED",n,r,E[:-1],flush=True)
    C=cnf(H)
    with Glucose3(bootstrap_with=C,with_proof=True) as s:
        assert not s.solve()
        proof=s.get_proof() or []
    with Minisat22(bootstrap_with=C) as v:
        count=0
        for line in proof+["0"]:
            if line.startswith("d"):continue
            q=list(map(int,line.split()));assert q.pop()==0
            ok,_=v.propagate(assumptions=[-x for x in q]);assert not ok
            v.add_clause(q);count+=1
    print("unrestricted hub",3*n+1,"vertices",len(H),"edges",len(C),"clauses",count,"RUP",flush=True)
    raise SystemExit

import threading
work=tempfile.mkdtemp(prefix="strongstub_cycles_")
path=os.path.join(work,"cycles")
with open(path+".cpp","x") as f:f.write(src)
subprocess.run(["g++","-O3","-std=c++17",path+".cpp","-o",path],check=True)
print("workspace",work,flush=True)
start=time.monotonic()
def run(n,g,seconds):
    t=time.monotonic();done=False
    with subprocess.Popen([path,str(n),str(g)],stdout=subprocess.PIPE,text=True) as p:
        alarm=threading.Timer(seconds,lambda:p.kill() if p.poll() is None else None)
        alarm.start()
        try:
            cnt=0
            for line in p.stdout:
                if line.startswith("SAT "):
                    fallback(line);cnt+=1
                else:
                    print(line.strip(),"verifiedFallback",cnt,"seconds",round(time.monotonic()-t,2),flush=True)
                    done=line.startswith("DONE")
            if p.wait() not in (0,-9):raise RuntimeError(p.returncode)
        finally:
            alarm.cancel()
    if not done:print("PARTIAL not counted",n,g,"seconds",round(time.monotonic()-t,2),flush=True)
    return done
for n in (10,14):
    for g in (3,4,5,6):
        assert run(n,g,12)
for g in (7,6,5,4,3):
    left=255-(time.monotonic()-start)
    if left<1 or not run(22,g,left):break
```
