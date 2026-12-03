```python
from itertools import combinations as C, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

start = monotonic()
wings = sorted((int(x,16) for x in """
1eccc71fc0804068211c87cd018406200ff4139
1ecf9042488698260a1a124022d13cc490e11ed
1ecf904249309850c2189240239139c490e11cd
1ecf904249309850c2189240239139c490e11cf
1ecf904249309850c2189240639039c490e11cf
1ecf904286489810e4c5122021b13d4488e10dd
1ecf9042864898260a1c126021d13cc488e10ed
1ecf914249309850c2189240239139c490e11cd
1ecf944249309850c2189240239139c490e11cd
1f4c766025188c5843088940139299c250e09cd
1fbc2128525386218a80079c072500e0396a01f
1fc45c2246478c230a80071c072500e0396a41f
1fc45c2246478c230a80071c072500e0796a01f
""".split()),key=lambda x:(x.bit_count(),x))

# A blue degree-six pair with identical closed blue neighbourhoods has
# 18 common red neighbours A and five common blue neighbours Y. All
# unfixed edges are A x Y. Test every possible internal Y (up to iso).
# For a red k-set in Y, its cut masks must jointly hit each red
# (5-k)-set in A. These are precisely the remaining red K5 clauses.
def adj(n,h):
    B=[0]*n
    for k,(i,j) in enumerate(C(range(n),2)):
        if h>>k&1:
            B[i]|=1<<j
            B[j]|=1<<i
    return B

def redsets(B,k):
    return [p for p in C(range(len(B)),k) if all(not(B[i]>>j&1) for i,j in C(p,2))]

def sub(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m^=t

def redmax(B):
    dp=bytearray(1<<len(B))
    for h in range(1,len(dp)):
        b=h&-h
        q=h^b
        dp[h]=max(dp[q],1+dp[q&~B[b.bit_length()-1]])
    return dp

def transversals(dp,r):
    full=len(dp)-1
    return [m for m in range(full+1) if dp[full^m]<r and
            all(dp[(full^m)|(1<<j)]>=r for j in sub(m))]

shapes=[]
for G in nx.graph_atlas_g():
    if len(G)!=5:
        continue
    E=list(C(range(5),2))
    b=sum(1<<k for k,p in enumerate(E) if G.has_edge(*p))
    D=adj(5,b)
    # A red K5 is impossible, as is a blue K4 (both twins join it).
    if not b or any(all(D[i]>>j&1 for i,j in C(p,2)) for p in C(range(5),4)):
        continue
    auto=tuple(p for p in permutations(range(5)) if all(
        ((D[i]>>j)^(D[p[i]]>>p[j]))&1==0 for i,j in E))
    Q=[(p,5-k) for k in (2,3,4) for p in redsets(D,k)]
    shapes.append((b,D,auto,Q))

# The ordered extremal bound gives e_B(A+y)<=66. For a red k-set of Y
# the total incidence is at least the minimum corresponding transversal.
@lru_cache(None)
def profiles(ea,b,e,tau):
    _,D,aut,Q=next(z for z in shapes if z[0]==b)
    n=e-11-ea-b.bit_count()
    lo=[max(0,4-h.bit_count()) for h in D]
    hi=66-ea
    seq=[0]*5
    ans=[]
    def visit(i,left):
        if i==5:
            w=tuple(seq)
            if not left and all(sum(w[v] for v in p)>=tau[r-1] for p,r in Q):
                if all(w<=tuple(w[i] for i in perm) for perm in aut):
                    ans.append(w)
            return
        for v in range(max(lo[i],left-hi*(4-i)),min(hi,left-sum(lo[i+1:]))+1):
            seq[i]=v
            visit(i+1,left-v)
    visit(0,n)
    return tuple(ans)

# Exact exhaustion for small domains; timeouts have their own status.
# Enumerate mask choices for cut degrees, not arbitrary 90-bit graphs.
# Each projection is pruned only by a monotone necessary condition.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
int lo(int h){return h&-h;} int ix(int h){return __builtin_ctz((unsigned)h);}
int wt(int h){return __builtin_popcount((unsigned)h);}
const int full=(1<<18)-1;
bool clique(const array<int,25>& B,int h,int k){
    if(k==0)return true;
    while(wt(h)>=k){int v=lo(h);h^=v;if(clique(B,h&B[ix(v)],k-1))return true;}
    return false;
}
struct Core{
    int B[18],e,def;
    vector<int> T[4];
    // dist[r][m] = fewest extra bits needed to cover every red r-set.
    vector<unsigned char> dist[4];
    void init(){
        def=0;
        for(int i=0;i<18;i++)if(wt(B[i])==5)def|=1<<i;
        for(int k=1;k<=3;k++){
            dist[k].assign(full+1,19);
            for(int t:T[k])dist[k][t]=0;
            for(int j=0;j<18;j++)for(int h=0;h<=full;h++)if(h&(1<<j))
                dist[k][h]=min(dist[k][h],dist[k][h^(1<<j)]);
            for(int j=0;j<18;j++)for(int h=0;h<=full;h++)if(!(h&(1<<j)))
                dist[k][h]=min(int(dist[k][h]),1+dist[k][h|(1<<j)]);
        }
    }
};
struct Rule{int set,r;};
struct Job{
    Core& A;int b,e,k[5],D[5]{},mask[5]{},pre[5]{};
    vector<Rule> Q;vector<int> dom[5];
    long long nodes=0,leaves=0,mincut=0,fullmin=0,neigh=0;
    bool stopped=false;
    static int printed;
    Job(Core& A,int b,int e):A(A),b(b),e(e){}
    void init(){
        int t=0;
        for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,t++)if(b>>t&1){D[i]|=1<<j;D[j]|=1<<i;}
        for(int s=0;s<32;s++)if(wt(s)>=2&&wt(s)<=4){
            bool red=true;for(int q=s;q;q^=lo(q))if(D[ix(q)]&s)red=false;
            if(red)Q.push_back({s,5-wt(s)});
        }
        // Only break symmetries of true/false Y-twins of equal cut size.
        for(int i=0;i<5;i++)for(int j=0;j<i;j++)
            if(k[i]==k[j]&&!((D[i]^D[j])&~((1<<i)|(1<<j))))pre[i]|=1<<j;
    }
    void check(){
        leaves++;
        for(int i=0;i<5;i++)for(int q=mask[i];q;q^=lo(q)){
            int bit=lo(q);bool essential=false;
            for(auto R:Q)if(R.set&(1<<i)){
                int u=mask[i]^bit;
                for(int s=R.set^(1<<i);s;s^=lo(s))u|=mask[ix(s)];
                if(A.dist[R.r][u]){essential=true;break;}
            }
            if(!essential)return;
        }
        mincut++;
        array<int,25>B{},R{};
        for(int i=0;i<18;i++)B[i]=A.B[i];
        auto edge=[&](int i,int j){B[i]|=1<<j;B[j]|=1<<i;};
        edge(23,24);
        for(int i=0;i<5;i++){
            int v=18+i;edge(v,23);edge(v,24);
            for(int j=0;j<i;j++)if(D[i]>>j&1)edge(v,18+j);
            for(int q=mask[i];q;q^=lo(q))edge(v,ix(q));
        }
        int sum=0,d6=0;
        for(int i=0;i<25;i++){
            int d=wt(B[i]);sum+=d;if(d==6)d6|=1<<i;
            R[i]=((1<<25)-1)^B[i]^(1<<i);
        }
        assert(sum==2*e&&!clique(R,(1<<25)-1,5));
        for(int i=0;i<25;i++)for(int q=B[i]&((1<<i)-1);q;q^=lo(q))
            if(!clique(R,R[i]&R[ix(q)],3))return;
        fullmin++;
        if(clique(B,(1<<25)-1,6))return;
        for(int q=d6;q;q^=lo(q)){
            int v=ix(q);
            if(!(B[v]&d6))return;
            int ea=0;
            for(int p=R[v];p;p^=lo(p))ea+=wt(R[v]&B[ix(p)]);
            if(ea<116||ea>2*(e-29))return;
        }
        neigh++;
        if(printed++<10){
            cout<<"G "<<e;for(int h:B)cout<<" "<<h;cout<<endl;
        }
    }
    void dfs(int assigned,int U){
        if(++nodes>150000){stopped=true;return;}
        if(assigned==31){if(!(A.def&~U))check();return;}
        int left=0;for(int s=31^assigned;s;s^=lo(s))left+=k[ix(s)];
        if(wt(A.def&~U)>left)return;
        int available=31^assigned;
        int best=-1,score=-1000000,un[32]{},need[32]{};
        for(auto R:Q){
            int z=0,d=0;
            for(int s=R.set;s;s^=lo(s)){
                int v=ix(s);if(assigned>>v&1)z|=mask[v];else d+=k[v];
            }
            un[R.set]=z;need[R.set]=d;
            if(A.dist[R.r][z]>d)return;
        }
        for(int s=available;s;s^=lo(s)){
            int v=ix(s);
            if(pre[v]&available)continue;
            int c=-12*k[v];
            for(auto R:Q)if(R.set&(1<<v)){
                int slack=need[R.set]-A.dist[R.r][un[R.set]];
                c+=max(0,6-slack)*(1+wt(R.set&assigned));
            }
            if(c>score){score=c;best=v;}
        }
        assert(best>=0);
        // Generate the most restrictive cover residual instead of scanning
        // all k-subsets when the other vertices of a clause are assigned.
        const vector<int>* domain=&dom[best];vector<int> small;
        int lower=0;
        for(int q=pre[best];q;q^=lo(q))lower=max(lower,mask[ix(q)]);
        for(auto R:Q)if((R.set&available)==(1<<best)){
            int room=k[best]-A.dist[R.r][un[R.set]];
            if(room==0){
                for(int t:A.T[R.r]){
                    int h=t&~un[R.set];if(wt(h)==k[best])small.push_back(h);
                }
                sort(small.begin(),small.end());small.erase(unique(small.begin(),small.end()),small.end());
                domain=&small;break;
            }
        }
        for(int h:*domain){
            if(h<lower)continue;
            bool ok=true;
            for(auto R:Q)if(R.set&(1<<best)){
                if(A.dist[R.r][un[R.set]|h]>need[R.set]-k[best]){ok=false;break;}
            }
            if(!ok)continue;
            mask[best]=h;dfs(assigned|(1<<best),U|h);
            if(stopped)return;
        }
    }
};
int Job::printed=0;
int main(){
    vector<vector<int>> by(19);
    for(int h=0;h<=full;h++)by[wt(h)].push_back(h);
    int n;cin>>n;
    vector<Core> A(n);
    for(auto& c:A){
        cin>>c.e;for(int& h:c.B)cin>>h;
        for(int k=1;k<=3;k++){int t;cin>>t;c.T[k].resize(t);for(int& h:c.T[k])cin>>h;}
        c.init();
    }
    int jobs;cin>>jobs;
    auto clock=chrono::steady_clock::now();
    for(int id=0;id<jobs;id++){
        int g,b,e;cin>>g>>b>>e;Job x(A[g],b,e);
        for(int& v:x.k)cin>>v;x.init();
        // Pre-screen each single mask against all exact transversal tables.
        for(int i=0;i<5;i++)for(int h:by[x.k[i]]){
            bool ok=true;
            for(auto R:x.Q)if(R.set&(1<<i)){
                int avail=0;for(int t=R.set^(1<<i);t;t^=lo(t))avail+=x.k[ix(t)];
                if(A[g].dist[R.r][h]>avail){ok=false;break;}
            }
            if(ok)x.dom[i].push_back(h);
        }
        if(all_of(begin(x.dom),end(x.dom),[](auto& d){return !d.empty();}))x.dfs(0,0);
        cout<<"J "<<id<<" "<<x.stopped<<" "<<x.nodes<<" "<<x.leaves<<" "
            <<x.mincut<<" "<<x.fullmin<<" "<<x.neigh<<"\n";
        if(chrono::duration<double>(chrono::steady_clock::now()-clock).count()>184)break;
    }
}
'''
data=[str(len(wings))]
jobs=[]
screen=Counter()
for gid,h in enumerate(wings):
    A=adj(18,h)
    dp=redmax(A)
    trans=[transversals(dp,r) for r in (1,2,3)]
    tau=tuple(min(m.bit_count() for m in L) for L in trans)
    data.append(" ".join(map(str,(h.bit_count(),*A))))
    data.extend(" ".join(map(str,(len(L),*L))) for L in trans)
    for b,D,aut,Q in shapes:
        for e in (89,90):
            Z=profiles(h.bit_count(),b,e,tau)
            screen[e,"all_internal_shapes"]+=1
            if Z:
                screen[e,"live_internal_shapes"]+=1
            for w in Z:
                jobs.append((gid,b,e,*w))
print("twin projected blockers: 13 catalogued A, internal Y shapes",len(shapes),
      "degree-shape screening",dict(screen),"degree-profile jobs",len(jobs),flush=True)
# Start with the tightest degrees and interleave wings: do not infer
# exhaustion for a shape merely because its first splitting case failed.
jobs.sort(key=lambda t:(sum(t[3:]),max(t[3:]),t[1],t[3:],t[0],t[2]))
data.append(str(len(jobs)))
data.extend(" ".join(map(str,p)) for p in jobs)
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
with TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"twins")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-","-o",exe],input=src,text=True,check=True)
    res=subprocess.run([exe],input="\n".join(data)+"\n",text=True,capture_output=True,check=True,timeout=206)
counts=defaultdict(Counter)
pending=Counter((g,b,e) for g,b,e,*_ in jobs)
examples=[]
for line in res.stdout.splitlines():
    tag,*z=line.split()
    z=list(map(int,z))
    if tag=="G":
        examples.append(z)
    else:
        id,stopped,*M=z
        gid,b,e,*w=jobs[id]
        c=counts[e]
        c["partial" if stopped else "finished"]+=1
        if not stopped:
            pending[gid,b,e]-=1
        for key,x in zip(("nodes","feasible_full_cuts","minimal_cuts","globally_minimal","pass_neighbourhoods"),M):
            c[key]+=x
print("results by budget",dict(counts))
print("fully processed (wing,Y,budget) incl degree-screened, by budget",
      Counter(e for g in range(len(wings)) for b,*_ in shapes for e in (89,90) if not pending[g,b,e]))
for e,*B in examples[:4]:
    mask=sum(1<<k for k,(i,j) in enumerate(C(range(25),2)) if B[i]>>j&1)
    print("unordered candidate only: blue lex mask",hex(mask),"budget",e)
print("elapsed",round(monotonic()-start,2))
```
