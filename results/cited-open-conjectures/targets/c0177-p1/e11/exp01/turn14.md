```python
# Exhaust depths 5 and 6. Quotient half-words only by seed automorphisms
# and commuting disjoint rungs; closing permutations are still unrestricted.
import itertools, pathlib, tempfile, subprocess, time
from functools import lru_cache
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Minisat22

codes=r"""
Dhc FTpAG F]_IG F[UAG Hko`G_P HNaI?C` HN_GKD_ Hdp?HCo H}GGGCP
Jxd?oG@?GG_ J{CZ?O@?GG_ Jr`oOC@?GO_ Jr`_gO@?GO_ Jr`PGO@?GO_ Jr@sOO@?GO_ Jb`t?O@?GO_ Jhf__C@?GO_ Jhf@?C@@Go? J@dECH_H?o? JtT_OC@?GG_ JtPg_C@?GO_ JtPHG_@?GO_ JtOi?C@@Go? JlU_OC@?GG_
Lk_GaK_?H?aOB? LhoGdCQ@??_@@@ LhD@G]??G?o@E? LIo`KMGC??_@C@ LIo`G]?_G_?@C@ LpQO`XG?_?_@?` LIc`Iq??G?o@@_ LIc`IM??G?o@E? LPq?jHGC??_@?` Lgogl_O?G?_@?` LgoGK_cGOcA??` Lg_gl`??G?`@C_ L_ogl`??G?c@C_ LgOGka?AHGCGC_ Lgogl?O?G?a@?o Lgo_lCO?G?a@B? LgogLCO?G?a@C_ LgogkC`C??_@C@ Lg_glDGC??_@C@ L_oglD_C??_@C@ LgOglEGC??_@C@
LxOWSgA?G?_@?` LxOWS_D?_?_@?` LxOWCgI?_?_@?` LxOOSgK?_?_@?` LxOWSGP?_?_@?` LxOWSGO?GA_O?` LwOWSgo?_?_@?` LwOWSg_?G__O?`
LHFED_G?G?`@@_ LHFEL_G?G?_@A@ LHFEL?PA??_@A@ LHBEL_WA??_@A@ LHFEK_`A??_@A@ LHFCL`AA??_@A@ L@FEL`_A??_@A@
LLJKAoA?G?_@?` LLJKA_H?_?_@?` LLJCAoK?_?_@?` LLJGAqA?_?_@?` LLHKAqC?_?_@?` LHFELOO?G?_@A@ LHBELOWC??_@A@ LHBELOOAG_?@A@ LHFEKO_?W_?@A@ LxU?GsC?G?_@?` LxU??sE@??_@?` LxQ?GsO?G?`@@_ LwU?GcoA??_H@_ LwU?Gs_?G?a@@_ LFw_MCC?G?_@?` LCO_MEGS@_D?@_ LMo`KoC?G?_@?`
LhEM`OC?G?_@?P LhEM`GG?G?_@?P LhEE@?QB?Q?_?P LhEM@GO?G?_PAO LhEM@WO?G?_@?` LhEM?W`C??_@?` LgEM?WoG?Aa??` LgEM`G_?G_`??P LgEM`W_?G?_@C@ L_AM?X_K@AB?C_ LgCM`YCG??_@C@ LgCM`Y??G?_`K? LhCM`Y??G?_@@@
LlO[PGA?G?_@?P LlO[PCC?G?_@?P LkO[@KoA??_@?` LkOC@CoD?W@O@O LMs`KGA?G?_@?P LMs`CKC?G?_@?` LMs_CCa@??_P@O LEs`KL??G?_@G@ LlgGiGA?G?_@?P Llg?iKG?G?_@@@ Ll_GiK_?G?_@A@ LhELQ_C?G?_@?P LhAKA?aE?a@O@O
""".split()
assert len(set(codes))==len(codes)==104
ops=list(itertools.combinations(range(5),2))
gs=[nx.from_graph6_bytes(s.encode()) for s in codes]
perms=list(itertools.permutations(range(5)))
@lru_cache(None)
def trace(w):
    if not w:return ()
    i=min((i for i in range(len(w)) if all(set(ops[w[j]]).isdisjoint(ops[w[i]]) for j in range(i))),key=w.__getitem__)
    return (w[i],)+trace(w[:i]+w[i+1:])
@lru_cache(None)
def reps(group,depth):
    return sorted({min(trace(tuple(a[i] for i in w)) for a in group)
                   for w in itertools.product(range(10),repeat=depth)})
def half(idx,w):
    g=gs[idx].copy();p=sorted(u for u,d in g.degree() if d==2)
    for k in w:
        i,j=ops[k];x=len(g)
        g.add_edges_from(((p[i],x),(x,x+1),(x+1,p[j])))
        p[i],p[j]=x,x+1
    return g,p
data=[str(len(gs))]
for g in gs:
    p=sorted(u for u,d in g.degree() if d==2)
    data.append(" ".join(map(str,[len(g),len(g.edges),*p,*(v for e in g.edges for v in e)])))
words={}
for d in (2,3):
    fam=[]
    for i,g in enumerate(gs):
        p=sorted(u for u,dg in g.degree() if dg==2)
        group=tuple(sorted({tuple(ops.index(tuple(sorted((p.index(a[p[j]]),p.index(a[p[k]]))))) for j,k in ops)
                            for a in GraphMatcher(g,g).isomorphisms_iter()}))
        fam.extend((i,w) for w in reps(group,d))
    words[d]=fam
    data.append(str(len(fam)))
    data.extend(" ".join(map(str,(i,*w))) for i,w in fam)
    print("half-depth",d,"trace and seed-automorphism representatives",len(fam),"of",104*10**d,flush=True)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;using A=array<int,5>;
const int R[]={1,1,2,3},P[]={1,10,100,1000,10000};
vector<pair<int,int>> op;int lo[120][1000],hi[120][100],stamp[100000],tag=0;
struct G{int n;A p;vector<pair<int,int>>e;};
vector<int> rows(const G&g){
    int n=g.n,ds[20][20],M[4][20]{},occ[4]{},ord[20]{},front=0,used=0;
    assert(n<=20);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=(i==j?0:99);
    for(auto[u,v]:g.e)ds[u][v]=ds[v][u]=1;
    for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int r=1;r<=3;r++)if(ds[i][j]<=r)M[r][i]|=1<<j;
    int k=0;for(int u:g.p){ord[k++]=u;front|=M[1][u];used|=1<<u;}
    int boundary=__builtin_popcount(front);
    for(;k<n;k++){
        int best=-1,score=-1;
        for(int u=0;u<n;u++)if(!(used>>u&1)){
            int a=1000*(front>>u&1)+8*__builtin_popcount(used&M[1][u])+__builtin_popcount(used&M[2][u]);
            if(a>score){best=u;score=a;}
        }ord[k]=best;used|=1<<best;
    }
    auto complete=[&](auto&self,int k)->bool{
        if(k==n)return true;int u=ord[k],b=1<<u;
        for(int c=0;c<4;c++)if(!(M[R[c]][u]&occ[c])){
            occ[c]^=b;bool ok=self(self,k+1);occ[c]^=b;if(ok)return true;
        }return false;
    };
    vector<int> out;++tag;
    auto rec=[&](auto&self,int k)->void{
        if(k==boundary){
            int s=0;for(int i=0;i<5;i++){
                int u=g.p[i],b=1<<u;
                int a=(occ[2]&b)?8:4*bool(occ[1]&b)+2*bool(M[1][u]&occ[2]);
                s+=(a+bool(M[1][u]&occ[3]))*P[i];
            }
            if(stamp[s]!=tag&&complete(complete,k)){stamp[s]=tag;out.push_back(s);}return;
        }
        int u=ord[k],b=1<<u;
        for(int c=0;c<(k<5?3:4);c++)if(!(M[R[c]][u]&occ[c])){
            occ[c]^=b;self(self,k+1);occ[c]^=b;
        }
    };rec(rec,0);return out;
}
bool compat(int a,int b){return a/4!=b/4&&!(a&b&1)&&!(a>=8&&(b&2))&&!(b>=8&&(a&2));}
struct Batch{
    int n,K;vector<U>T;
    Batch(const vector<vector<int>>&right,int first,int end):n(end-first),K((n+63)/64),T(100000*K){
        for(int j=0;j<n;j++)for(int s:right[first+j])T[s*K+j/64]|=U(1)<<(j%64);
        vector<U>V(T.size());
        for(int d:P){
            fill(V.begin(),V.end(),0);
            for(int a=0;a<10;a++)for(int b=0;b<10;b++)if(compat(a,b))
                for(int s=0;s<100000;s+=10*d){
                    U*dst=V.data()+(s+a*d)*K,*src=T.data()+(s+b*d)*K;
                    for(int j=0;j<d*K;j++)dst[j]|=src[j];
                }
            T.swap(V);
        }
    }
};
void run(const vector<vector<int>>&left,const vector<vector<int>>&right,int dep){
    int n=right.size();
    // Two-level exact acceptance index. A group bit means that a SINGLE
    // left profile can close against EVERY member (with possibly different
    // right colourings). Expand unresolved groups, never reject from a summary.
    const int block=64;
    int groups=(n+block-1)/block,topK=(groups+63)/64;
    vector<U>top(100000*topK);vector<int>score(100000);
    vector<U>leaf(100000LL*groups);
    for(int first=0;first<n;first+=2048){
        int end=min(n,first+2048);Batch b(right,first,end);
        for(int s=0;s<100000;s++)for(int k=0;k<b.K;k++){
            int g=first/block+k;U mask=b.T[s*b.K+k];leaf[size_t(s)*groups+g]=mask;
            score[s]+=__builtin_popcountll(mask);
            U full=(g==groups-1&&n%64)?(U(1)<<(n%64))-1:~U(0);
            if(mask==full)top[s*topK+g/64]|=U(1)<<(g%64);
        }
    }
    vector<U>miss(topK);long long zeros=0,fallback=0;
    vector<int> permrows;
    for(size_t i=0;i<left.size();i++){
        auto a=left[i];sort(a.begin(),a.end(),[&](int s,int t){return score[s]>score[t];});
        for(int k=0;k<120;k++){
            fill(miss.begin(),miss.end(),~U(0));
            if(groups%64)miss.back()=(U(1)<<(groups%64))-1;
            // Do not expend every row on group-level coverage when a few
            // hard members make the exact leaf test cheaper.
            for(int h=0;h<min(16,int(a.size()));h++){
                int s=a[h],z=lo[k][s%1000]+hi[k][s/1000];bool pending=false;
                for(int j=0;j<topK;j++)pending|=bool(miss[j]&=~top[z*topK+j]);
                if(!pending)break;
            }
            bool first=true;
            for(int j=0;j<topK;j++)for(U bits=miss[j];bits;bits&=bits-1){
                int g=64*j+__builtin_ctzll(bits);fallback++;
                U v=(g==groups-1&&n%64)?(U(1)<<(n%64))-1:~U(0);
                if(first){permrows.clear();first=false;}
                for(size_t h=0;v&&h<a.size();h++){
                    if(h==permrows.size())permrows.push_back(lo[k][a[h]%1000]+hi[k][a[h]/1000]);
                    v&=~leaf[size_t(permrows[h])*groups+g];
                }
                for(;v;v&=v-1){
                    cout<<"FULL "<<dep<<" "<<i<<" "<<64*g+__builtin_ctzll(v)<<" "<<k<<endl;zeros++;
                }
            }
        }
    }
    cout<<"DEPTH "<<dep<<" representative-layouts "<<120LL*left.size()*right.size()<<" leaf group expansions "<<fallback
        <<" without-no-D-witness "<<zeros<<endl;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)op.emplace_back(i,j);
    A p={0,1,2,3,4};int k=0;do{
        for(int s=0;s<1000;s++){int v=s;for(int i=0;i<3;i++,v/=10)lo[k][s]+=(v%10)*P[p[i]];}
        for(int s=0;s<100;s++)hi[k][s]=s%10*P[p[3]]+s/10*P[p[4]];k++;
    }while(next_permutation(p.begin(),p.end()));
    int n;cin>>n;vector<G> seeds(n);
    for(auto&g:seeds){
        int m;cin>>g.n>>m;for(int&v:g.p)cin>>v;
        for(int j=0,u,v;j<m;j++){cin>>u>>v;g.e.emplace_back(u,v);}
    }
    vector<vector<int>> level[2];
    for(int d=2;d<=3;d++){
        int M;cin>>M;auto&L=level[d-2];L.reserve(M);long long sum=0;
        for(int h=0,i;h<M;h++){cin>>i;G g=seeds[i];
            for(int z=0,j;z<d;z++){cin>>j;auto[u,v]=op[j];int x=g.n;
                g.e.emplace_back(g.p[u],x);g.e.emplace_back(x,x+1);g.e.emplace_back(x+1,g.p[v]);
                g.p[u]=x;g.p[v]=x+1;g.n+=2;}
            L.push_back(rows(g));sum+=L.back().size();
        }
        cout<<"generated half-depth "<<d<<" exact no-D profiles "<<sum<<endl;
    }
    run(level[1],level[0],5);run(level[1],level[1],6);
}
'''
def fullcheck(line):
    dep,i,j,k=map(int,line.split()[1:])
    l,w=words[3][i];r,z=words[dep-3][j]
    a,p=half(l,w);b,q=half(r,z)
    g=nx.disjoint_union(a,b)
    g.add_edges_from((u,len(a)+q[perms[k][i]]) for i,u in enumerate(p))
    assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
    cs=[]
    for u,ds in nx.all_pairs_shortest_path_length(g):
        row=[4*u+c+1 for c in range(4)]
        cs.append(row);cs.extend([-x,-y] for x,y in itertools.combinations(row,2))
        for v,d in ds.items():
            if v<u:cs.extend([-row[c],-(4*v+c+1)] for c,radius in enumerate((1,1,2,3)) if d<=radius)
    with Minisat22(bootstrap_with=cs) as sol:
        if sol.solve():return
    assert len(g)!=10
    print("COUNTEREXAMPLE",codes[l],w,codes[r],z,perms[k],sorted(g.edges()),"full-distance CNF clauses",len(cs),flush=True)
    raise RuntimeError("verified non-Petersen zero")

with tempfile.TemporaryDirectory(prefix="six-rungs-") as td:
    path=pathlib.Path(td)
    (path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    with (path/"in").open("w") as f:f.write("\n".join(data)+"\n")
    with (path/"in").open() as f, subprocess.Popen([str(path/"s")],stdin=f,stdout=subprocess.PIPE,text=True) as proc:
        for line in proc.stdout:
            if line.startswith("FULL "):fullcheck(line)
            else:print(line.rstrip(),flush=True)
        assert not proc.wait()
print("labelled layouts",[(d,104**2*120*10**d) for d in (5,6)])
```
