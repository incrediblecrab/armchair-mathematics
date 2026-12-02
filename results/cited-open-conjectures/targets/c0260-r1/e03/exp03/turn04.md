```python
from pathlib import Path
from tempfile import TemporaryDirectory
import itertools, shutil, subprocess
import networkx as nx
from pysat.solvers import Minisat22

# Search for the missing seed in two symmetry classes. The two rings are
# fixed; neither ring will be used as a substitute for the full line graph.
src = r"""
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
constexpr int n=17, N=1<<n;
using Perm=array<int,n>;
Perm p,inv;
int ix[N], adjmask[n], image[5000];
bool interval[N];
struct Pattern {
    int S=0, starts=0, parent=0, edge=0;
    array<int,n> other{}, parity{};
};
vector<Pattern> P;
long long tested=0,cutfree=0;
int bit(int x){return 1<<x;}
int low(int x){return __builtin_ctz(x);}
void init(){
    fill(ix,ix+N,-1);
    P.emplace_back(); ix[0]=0;
    for(int k=1;k<=8;k++) for(int m=1;m<N;m++){
        if(__builtin_popcount((unsigned)m)!=k) continue;
        int rot=((m<<1)&(N-1))|(m>>16);
        if(m&rot) continue;
        Pattern t;
        t.S=m|rot; t.starts=m; t.edge=low(m);
        t.parent=ix[t.S^(bit(t.edge)|bit((t.edge+1)%n))];
        if(t.parent<0 || ix[t.S]!=-1) abort();
        for(int i=0;i<n;i++) if(m&bit(i)){
            int a=(i+1)%n,b=(a+1)%n;
            while(!(m&bit(b))) b=(b+1)%n;
            t.other[a]=b; t.other[b]=a;
            t.parity[a]=t.parity[b]=((b+n-a)%n)&1;
        }
        ix[t.S]=(int)P.size(); P.push_back(t);
    }
    for(int i=0;i<n;i++){
        int s=bit(i);
        for(int k=2;k<=8;k++){
            s|=bit((i+k-1)%n);
            interval[s]=true;
        }
    }
}
bool even_complement(const Pattern& a,const Pattern& b){
    int todo=a.S;
    while(todo){
        int start=low(todo),v=start,parity=0;
        do {
            int w=a.other[v],z=p[w];
            todo^=bit(v)|bit(w);
            parity^=a.parity[v]^b.parity[z];
            v=inv[b.other[z]];
        }while(v!=start);
        if(parity) return false;
    }
    return true;
}
void test(const char* type){
    tested++;
    for(int i=0;i<n;i++){
        int s=bit(p[i]);
        for(int k=2;k<=8;k++){
            s|=bit(p[(i+k-1)%n]);
            if(interval[s]) return;
        }
    }
    // A cyclic cut of size <=4 must split both rings into intervals
    // and cross no spokes. The smaller interval has length 2..8.
    cutfree++;
    for(int i=0;i<n;i++){
        inv[p[i]]=i;
        adjmask[i]=bit(p[i])|bit(p[(i+1)%n]);
    }
    // A cubic graph is Tait-colorable iff some perfect matching has
    // even-cycle complement. The omitted spokes' endpoints must be
    // exactly the endpoints of disjoint matching edges in EACH ring.
    // The all-spokes matching has odd complement, so start at j=1.
    for(int j=1;j<(int)P.size();j++){
        const auto& a=P[j];
        int t=image[j]=image[a.parent]|adjmask[a.edge];
        if(ix[t]>=0 && even_complement(a,P[ix[t]])) return;
    }
    printf("SEED %s",type); for(int v:p) printf(" %d",v);
    printf("\n"); fflush(stdout); exit(0);
}
bool square_at(int i){
    for(int j:{(i+1)%n,(i+n-1)%n})
        if(p[j]>=0 && (abs(p[i]-p[j])==1 || abs(p[i]-p[j])==16)) return true;
    return false;
}
void invol(int freebits){
    if(!freebits){test("ring-exchange");return;}
    int i=low(freebits); freebits^=bit(i);
    p[i]=i;
    if(!square_at(i)) invol(freebits);
    p[i]=-1;
    for(int r=freebits;r;r&=r-1){
        int j=low(r);
        p[i]=j; p[j]=i;
        if(!square_at(i) && !square_at(j)) invol(freebits^bit(j));
        p[i]=p[j]=-1;
    }
}
int main(){
    init();
    array<int,8> q={1,2,3,4,5,6,7,8};
    do {
        for(int s=0;s<256;s+=2){
            p[0]=0;
            for(int i=1;i<=8;i++){
                p[i]=(s&bit(i-1))?n-q[i-1]:q[i-1];
                p[n-i]=n-p[i];
            }
            test("ring-reflection");
        }
    }while(next_permutation(q.begin(),q.end()));
    printf("Reflection complete: %lld parametrizations, %lld without cyclic cuts <5\n",
           tested,cutfree); fflush(stdout);
    p.fill(-1); p[0]=0; tested=cutfree=0;
    invol(N-2);
    printf("Exchange complete: %lld square-free parametrizations, %lld without cyclic cuts <5\n",
           tested,cutfree);
}
"""

with TemporaryDirectory() as tmp:
    cc = shutil.which("g++") or shutil.which("clang++")
    rows = []
    if cc:
        cpp, exe = Path(tmp)/"rings.cpp", Path(tmp)/"rings"
        cpp.write_text(src)
        subprocess.run([cc,"-std=c++17","-O3",str(cpp),"-o",str(exe)],check=True)
        try:
            rows = subprocess.check_output([str(exe)],timeout=235,text=True).splitlines()
        except subprocess.TimeoutExpired as e:
            rows = (e.stdout or b"").decode().splitlines()
            print("Seed search timed out; no inference from unfinished symmetry class.")
        print("\n".join(rows),flush=True)
    else:
        print("No local C++ compiler.")

def check_instance(p):
    n=17
    E=([(i,(i+1)%n) for i in range(n)] +
       [(n+i,n+(i+1)%n) for i in range(n)] +
       [(i,n+p[i]) for i in range(n)])
    L=nx.Graph()
    L.add_nodes_from(range(51))
    L.add_edges_from((i,j) for i,j in itertools.combinations(range(51),2)
                     if set(E[i]) & set(E[j]))
    D=dict(nx.all_pairs_shortest_path_length(L))
    for i,j in itertools.product(range(n),repeat=2):
        H=list(range(34,51))+[i,17+j]
        with Minisat22() as s:
            for a,h in enumerate(H):
                X=[4*a+c+1 for c in range(4)]
                s.add_clause(X)
                for x,y in itertools.combinations(X,2):
                    s.add_clause([-x,-y])
                for b in range(a):
                    if D[H[b]][h]<=2:
                        for c in range(4):
                            s.add_clause([-(4*a+c+1),-(4*b+c+1)])
            if not s.solve():
                continue
            model=set(s.get_model())
        C=[None]*51
        for a,h in enumerate(H):
            C[h]=next(c+2 for c in range(4) if 4*a+c+1 in model)
        for k in range(1,n):
            C[(i+k)%n]=C[n+(j+k)%n]=(k-1)%2
        mins=[min((D[e][f] for e,f in itertools.combinations(range(51),2)
                   if C[e]==C[f]==c),default=100) for c in range(6)]
        assert all(m>=(2 if c<2 else 3) for c,m in enumerate(mins))
        return (i,j),"".join(map(str,C)),mins
    raise AssertionError("All 289 gap pairs failed despite the universal lower bound.")

for line in rows:
    if line.startswith("SEED "):
        seed=tuple(map(int,line.split()[2:]))
        for swap in range(-1,17):
            p=list(seed)
            if swap>=0:
                t=(swap+1)%17
                p[swap],p[t]=p[t],p[swap]
            print("swap",swap,*check_instance(p),flush=True)
```
