```python
# Exhaust words of lengths 0..4, splitting each word at its middle cut.
# A right-hand growth step is the same rung read backwards; conjugate its
# pair by the closing permutation. Thus no word or bijection is lost.
import itertools, pathlib, tempfile, subprocess, time
import networkx as nx
from pysat.solvers import Minisat22

codes=r"""Dhc FTpAG F]_IG F[UAG Hko`G_P HNaI?C` HN_GKD_ Hdp?HCo H}GGGCP Jxd?oG@?GG_ J{CZ?O@?GG_ Jr`oOC@?GO_ Jr`_gO@?GO_ Jr`PGO@?GO_ Jr@sOO@?GO_ Jb`t?O@?GO_ Jhf__C@?GO_ Jhf@?C@@Go? J@dECH_H?o? JtT_OC@?GG_ JtPg_C@?GO_ JtPHG_@?GO_ JtOi?C@@Go? JlU_OC@?GG_ Lk_GaK_?H?aOB? LhoGdCQ@??_@@@ LhD@G]??G?o@E? LIo`KMGC??_@C@ LIo`G]?_G_?@C@ LpQO`XG?_?_@?` LIc`Iq??G?o@@_ LIc`IM??G?o@E? LPq?jHGC??_@?` Lgogl_O?G?_@?` LgoGK_cGOcA??` Lg_gl`??G?`@C_ L_ogl`??G?c@C_ LgOGka?AHGCGC_ Lgogl?O?G?a@?o Lgo_lCO?G?a@B? LgogLCO?G?a@C_ LgoglCO?G?_@C@ LgogkC`C??_@C@ Lg_glDGC??_@C@ L_oglD_C??_@C@ LgOglEGC??_@C@ LxOWSgA?G?_@?` LxOWS_D?_?_@?` LxOWCgI?_?_@?` LxOOSgK?_?_@?` LxOWSGP?_?_@?` LxOWSGO?GA_O?` LwOWSgo?_?_@?` LwOWSg_?G__O?` LHFED_G?G?`@@_ LHFEL_G?G?_@A@ LHFEL?PA??_@A@ LHBEL_WA??_@A@ LHFEK_`A??_@A@ LHFCL`AA??_@A@ L@FEL`_A??_@A@ LLJKAoA?G?_@?` LLJKA_H?_?_@?` LLJCAoK?_?_@?` LLJGAqA?_?_@?` LLHKAqC?_?_@?` LHFELOO?G?_@A@ LHBELOWC??_@A@ LHBELOOAG_?@A@ LHFEKO_?W_?@A@ LxU?GsC?G?_@?` LxU??sE@??_@?` LxQ?GsO?G?`@@_ LwU?GcoA??_H@_ LwU?Gs_?G?a@@_ LFw_MCC?G?_@?` LCO_MEGS@_D?@_ LMo`KoC?G?_@?` LhEM`OC?G?_@?P LhEM`GG?G?_@?P LhEE@?QB?Q?_?P LhEM@GO?G?_PAO LhEM@WO?G?_@?` LhEM?W`C??_@?` LgEM?WoG?Aa??` LgEM`G_?G_`??P LgEM`W_?G?_@C@ L_AM?X_K@AB?C_ LgCM`YCG??_@C@ LgCM`Y??G?_`K? LhCM`Y??G?_@@@ LlO[PGA?G?_@?P LlO[PCC?G?_@?P LkO[@KoA??_@?` LkOC@CoD?W@O@O LMs`KGA?G?_@?P LMs`CKC?G?_@?` LMs_CCa@??_P@O LEs`KL??G?_@G@ LlgGiGA?G?_@?P Llg?iKG?G?_@@@ Ll_GiK_?G?_@A@ LhELQ_C?G?_@?P LhAKA?aE?a@O@O""".split()
gs=[nx.from_graph6_bytes(s.encode()) for s in codes]
assert len(gs)==104
ops=list(itertools.combinations(range(5),2))
perms=list(itertools.permutations(range(5)))
inputs=[str(len(gs))]
for g in gs:
    p=sorted(u for u,d in g.degree() if d==2)
    assert len(p)==5
    inputs.append(" ".join(map(str,[len(g),len(g.edges),*p,*(v for e in g.edges for v in e)])))

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using A=array<int,5>;
const int R[]={1,1,2,3}, POW[]={1,10,100,1000,10000};
vector<pair<int,int>> op;
vector<A> ps;
vector<array<int,1000>> lo;
vector<array<int,100>> hi;
int stamp[100000],tag=0;
auto beginTime=chrono::steady_clock::now();
double secs(){return chrono::duration<double>(chrono::steady_clock::now()-beginTime).count();}
struct G{
    int n=0,id=0,w=-1; A p; vector<pair<int,int>> e; vector<int> prof;
};
G grow(const G&g,int k){
    G h;h.n=g.n+2;h.id=g.id;h.w=g.w<0?k:10*g.w+k;h.p=g.p; h.e=g.e;
    auto [i,j]=op[k];int x=g.n,y=x+1;
    h.e.emplace_back(g.p[i],x);h.e.emplace_back(x,y);h.e.emplace_back(y,g.p[j]);h.p[i]=x;h.p[j]=y;return h;
}
struct Enumerator{
    G&g;int n,mask[4][20]{},occ[4]{},ord[20]{},t=0;
    Enumerator(G&g):g(g),n(g.n){
        int ds[20][20];for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=(i==j?0:99);
        for(auto [u,v]:g.e)ds[u][v]=ds[v][u]=1;
        for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int r=1;r<=3;r++)if(ds[i][j]<=r)mask[r][i]|=1<<j;
        // First assign ports and their neighbours, which determine this filter;
        // test extendibility on the rest of the actual graph using full distances.
        int used=0,front=0;
        for(int p:g.p){ord[t++]=p;used|=1<<p;front|=mask[1][p];}
        for(int k=5;k<n;k++){
            int best=-1,score=-1;
            for(int u=0;u<n;u++)if(!(used>>u&1)){
                int s=100*(front>>u&1)+8*__builtin_popcount(used&mask[1][u])+__builtin_popcount(used&mask[2][u]);
                if(s>score){best=u;score=s;}
            }
            ord[k]=best;used|=1<<best;if(front>>best&1)t++;
        }
        ++tag;enumerate(0);
    }
    bool complete(int k){
        if(k==n)return true;
        int u=ord[k],b=1<<u;
        for(int c=0;c<4;c++)if(!(mask[R[c]][u]&occ[c])){
            occ[c]^=b;bool ok=complete(k+1);occ[c]^=b;if(ok)return true;
        }
        return false;
    }
    void enumerate(int k){
        if(k==t){
            int s=0;for(int i=0;i<5;i++){
                int u=g.p[i],b=1<<u;
                int a=(occ[2]&b)?8:((occ[1]&b)?4:0)+((mask[1][u]&occ[2])?2:0);
                s+=POW[i]*(a+bool(mask[1][u]&occ[3]));
            }
            if(stamp[s]!=tag&&complete(k)){stamp[s]=tag;g.prof.push_back(s);}
            return;
        }
        int u=ord[k],b=1<<u;
        for(int c=0;c<(k<5?3:4);c++)if(!(mask[R[c]][u]&occ[c])){
            occ[c]^=b;enumerate(k+1);occ[c]^=b;
        }
    }
};
bool compat(int a,int b){
    return a/4!=b/4 && !(a&b&1) && !(a>=8&&(b&2)) && !(b>=8&&(a&2));
}
struct Index{
    int K;vector<U>T;vector<int>score;
    Index(const vector<G>&right):K((right.size()+63)/64),T(size_t(100000)*K),score(100000){
        for(int j=0;j<int(right.size());j++)for(int s:right[j].prof)T[size_t(s)*K+j/64]|=U(1)<<(j%64);
        vector<U>h(T.size());
        for(int d:POW){
            fill(h.begin(),h.end(),0);
            for(int a=0;a<10;a++)for(int b=0;b<10;b++)if(compat(a,b))
                for(int s=0;s<100000;s+=10*d){
                    U*dst=h.data()+size_t(s+a*d)*K;U*src=T.data()+size_t(s+b*d)*K;
                    for(int j=0;j<d*K;j++)dst[j]|=src[j];
                }
            T.swap(h);
        }
        for(int s=0;s<100000;s++)for(int j=0;j<K;j++)score[s]+=__builtin_popcountll(T[size_t(s)*K+j]);
    }
};
// Exact unrestricted checker. Try budgets 1,2,... on D ports only after
// all no-D profiles have failed. Never declare a zero from the filter.
struct Full{
    int n,limit,colour[40];U N[4][40]{},cut=0,occ[4]{},all;
    Full(const G&a,const G&b,A p):n(a.n+b.n),all((U(1)<<n)-1){
        int ds[40][40];for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=(i==j?0:99);
        for(auto [u,v]:a.e)ds[u][v]=ds[v][u]=1;
        for(auto [u,v]:b.e)ds[u+a.n][v+a.n]=ds[v+a.n][u+a.n]=1;
        for(int i=0;i<5;i++){
            int u=a.p[i],v=a.n+b.p[p[i]];ds[u][v]=ds[v][u]=1;cut|=(U(1)<<u)|(U(1)<<v);
        }
        for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int c=0;c<4;c++)if(ds[i][j]<=R[c])N[c][i]|=U(1)<<j;
    }
    bool solve(U rem,int d){
        if(!rem)return true;
        int best=-1,bs=999,dom=0;
        for(U z=rem;z;z&=z-1){
            int u=__builtin_ctzll(z),m=0;
            for(int c=0;c<4;c++)if(!(N[c][u]&occ[c])&&!(c==3&&d==limit&&(cut>>u&1)))m|=1<<c;
            if(!m)return false;
            int s=16*__builtin_popcount(m)-__builtin_popcountll(N[0][u]&rem);
            if(s<bs){bs=s;best=u;dom=m;}
        }
        U b=U(1)<<best;
        for(int c=0;c<4;c++)if(dom>>c&1){
            occ[c]|=b;colour[best]=c;
            if(solve(rem^b,d+int(c==3&&bool(cut&b))))return true;
            occ[c]^=b;
        }
        return false;
    }
    int check(){
        for(limit=1;limit<=10;limit++){
            if(solve(all,0)){
                assert((occ[0]|occ[1]|occ[2]|occ[3])==all);
                for(int u=0;u<n;u++)assert((N[colour[u]][u]&occ[colour[u]])==(U(1)<<u));
                return limit;
            }
            // Each matching edge can contain at most one D.
            if(limit==5)break;
        }
        return 0;
    }
};
void run(const vector<G>&left,const vector<G>&right,const Index&ix,int depth){
    long long total=120LL*left.size()*right.size(),hist[6]{},zero=0;
    vector<U>miss(ix.K);vector<int>active(ix.K);
    bool example=false;
    for(const G&g:left){
        vector<int>rows;
        for(int s:g.prof){
            int a=s;while(a&&a%10>=8)a/=10;
            if(a%10<4)rows.push_back(s);
        }
        sort(rows.begin(),rows.end(),[&](int a,int b){return ix.score[a]>ix.score[b];});
        for(int k=0;k<120;k++){
            int na=ix.K;
            for(int j=0;j<na;j++){miss[j]=~U(0);active[j]=j;}
            if(right.size()%64)miss.back()=(U(1)<<(right.size()%64))-1;
            for(int s:rows){
                if(!na)break;
                int t=lo[k][s%1000]+hi[k][s/1000];const U*acc=ix.T.data()+size_t(t)*ix.K;
                int w=0;
                for(int z=0;z<na;z++){int j=active[z];if((miss[j]&=~acc[j]))active[w++]=j;}
                na=w;
            }
            for(int z=0;z<na;z++){
                int j=active[z];
                for(U zz=miss[j];zz;zz&=zz-1){
                    int v=64*j+__builtin_ctzll(zz);Full f(g,right[v],ps[k]);int d=f.check();
                    if(!d){
                        zero++;cout<<"ZERO "<<depth<<" "<<g.id<<" "<<g.w<<" "<<right[v].id<<" "<<right[v].w<<" "<<k<<endl;
                    }else{
                        hist[d]++;
                        if(!example){cout<<"FORCED_EXAMPLE "<<depth<<" "<<g.id<<" "<<g.w<<" "<<right[v].id<<" "<<right[v].w<<" "<<k<<" "<<d<<" ";
                            for(int u=0;u<f.n;u++)cout<<"ABCD"[f.colour[u]];cout<<endl;example=true;}
                    }
                }
            }
        }
    }
    hist[0]=total-zero;for(int k=1;k<=5;k++)hist[0]-=hist[k];
    cout<<"DEPTH "<<depth<<" layouts "<<total<<" UNSAT "<<zero<<" min_D_on_middle_cut_hist";
    for(auto h:hist)cout<<" "<<h;cout<<" seconds "<<secs()<<endl;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)op.emplace_back(i,j);
    A p={0,1,2,3,4};do{
        ps.push_back(p);array<int,1000>a{};array<int,100>b{};
        for(int s=0;s<1000;s++){int v=s;for(int j=0;j<3;j++,v/=10)a[s]+=(v%10)*POW[p[j]];}
        for(int s=0;s<100;s++)b[s]=(s%10)*POW[p[3]]+(s/10)*POW[p[4]];
        lo.push_back(a);hi.push_back(b);
    }while(next_permutation(p.begin(),p.end()));
    int M;cin>>M;vector<G> levels[3];levels[0].resize(M);
    for(int i=0;i<M;i++){
        G&g=levels[0][i];g.id=i;int m;cin>>g.n>>m;for(int&v:g.p)cin>>v;
        for(int j=0,u,v;j<m;j++){cin>>u>>v;g.e.emplace_back(u,v);}
        Enumerator tmp(g);
    }
    for(int d=0;d<3;d++){
        Index ix(levels[d]);run(levels[d],levels[d],ix,2*d);
        if(d==2)break;
        auto& next=levels[d+1];next.reserve(levels[d].size()*10);
        long long profiles=0;
        for(const G&g:levels[d])for(int j=0;j<10;j++){
            next.push_back(grow(g,j));Enumerator tmp(next.back());profiles+=next.back().prof.size();
        }
        cout<<"built half-depth "<<d+1<<" pieces "<<next.size()<<" no-D joint profile count "<<profiles<<" seconds "<<secs()<<endl;
        run(next,levels[d],ix,2*d+1);
    }
}
'''
def half(i,word,d):
    g=gs[i].copy()
    p=sorted(u for u,k in g.degree() if k==2)
    digits=[] if not d else ([word] if d==1 else list(divmod(word,10)))
    for k in digits:
        a,b=ops[k];n=len(g)
        g.add_edges_from(((p[a],n),(n,n+1),(n+1,p[b])))
        p[a],p[b]=n,n+1
    return g,p

def checkzero(line):
    dep,l,w,r,z,k=map(int,line.split()[1:])
    a,p=half(l,w,(dep+1)//2);b,q=half(r,z,dep//2)
    h=nx.disjoint_union(a,b)
    h.add_edges_from((u,len(a)+q[perms[k][i]]) for i,u in enumerate(p))
    assert nx.is_connected(h) and all(v==3 for _,v in h.degree())
    clauses=[]
    for u,ds in nx.all_pairs_shortest_path_length(h):
        row=[4*u+c+1 for c in range(4)]
        clauses.append(row)
        clauses.extend([-x,-y] for x,y in itertools.combinations(row,2))
        for v,d in ds.items():
            if v<u:
                clauses.extend([-row[c],-(4*v+c+1)] for c,rr in enumerate((1,1,2,3)) if d<=rr)
    with Minisat22(bootstrap_with=clauses) as s: assert not s.solve()
    if not nx.is_isomorphic(h,nx.petersen_graph()):
        print("COUNTEREXAMPLE",codes[l],w,codes[r],z,perms[k],
              "graph6",nx.to_graph6_bytes(h,header=False).decode().strip(),"edges",sorted(h.edges()),flush=True)
        return False
    return True

with tempfile.TemporaryDirectory(prefix="middle-") as td:
    path=pathlib.Path(td)
    (path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    with subprocess.Popen([str(path/"s")],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as proc:
        proc.stdin.write("\n".join(inputs)+"\n");proc.stdin.close()
        verified=0
        for line in proc.stdout:
            if line.startswith("ZERO"):
                if not checkzero(line):
                    proc.terminate();break
                verified+=1
            else:
                print(line.rstrip(),flush=True)
        else:
            assert proc.wait()==0
            print("full-distance CNF UNSAT and Petersen isomorphism verified for",verified,"zeros")
```
