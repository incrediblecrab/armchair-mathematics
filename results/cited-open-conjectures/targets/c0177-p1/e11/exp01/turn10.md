```python
# Test a stronger sufficient condition for arbitrary word length: allow D
# in either end block (seed plus one rung), but try to colour all intervening
# rungs with A,B,C. This gives a small nondeterministic boundary automaton.
import itertools, pathlib, subprocess, tempfile
import networkx as nx

codes = r"""
Dhc FTpAG F]_IG F[UAG Hko`G_P HNaI?C` HN_GKD_ Hdp?HCo H}GGGCP
Jxd?oG@?GG_ J{CZ?O@?GG_ Jr`oOC@?GO_ Jr`_gO@?GO_ Jr`PGO@?GO_ Jr@sOO@?GO_ Jb`t?O@?GO_ Jhf__C@?GO_ Jhf@?C@@Go? J@dECH_H?o? JtT_OC@?GG_ JtPg_C@?GO_ JtPHG_@?GO_ JtOi?C@@Go? JlU_OC@?GG_
Lk_GaK_?H?aOB? LhoGdCQ@??_@@@ LhD@G]??G?o@E? LIo`KMGC??_@C@ LIo`G]?_G_?@C@ LpQO`XG?_?_@?` LIc`Iq??G?o@@_ LIc`IM??G?o@E? LPq?jHGC??_@?` Lgogl_O?G?_@?` LgoGK_cGOcA??` Lg_gl`??G?`@C_ L_ogl`??G?c@C_ LgOGka?AHGCGC_ Lgogl?O?G?a@?o Lgo_lCO?G?a@B? LgogLCO?G?a@C_ LgoglCO?G?_@C@ LgogkC`C??_@C@ Lg_glDGC??_@C@ L_oglD_C??_@C@ LgOglEGC??_@C@
LxOWSgA?G?_@?` LxOWS_D?_?_@?` LxOWCgI?_?_@?` LxOOSgK?_?_@?` LxOWSGP?_?_@?` LxOWSGO?GA_O?` LwOWSgo?_?_@?` LwOWSg_?G__O?`
LHFED_G?G?`@@_ LHFEL_G?G?_@A@ LHFEL?PA??_@A@ LHBEL_WA??_@A@ LHFEK_`A??_@A@ LHFCL`AA??_@A@ L@FEL`_A??_@A@
LLJKAoA?G?_@?` LLJKA_H?_?_@?` LLJCAoK?_?_@?` LLJGAqA?_?_@?` LLHKAqC?_?_@?` LHFELOO?G?_@A@ LHBELOWC??_@A@ LHBELOOAG_?@A@ LHFEKO_?W_?@A@
LxU?GsC?G?_@?` LxU??sE@??_@?` LxQ?GsO?G?`@@_ LwU?GcoA??_H@_ LwU?Gs_?G?a@@_ LFw_MCC?G?_@?` LCO_MEGS@_D?@_ LMo`KoC?G?_@?`
LhEM`OC?G?_@?P LhEM`GG?G?_@?P LhEE@?QB?Q?_?P LhEM@GO?G?_PAO LhEM@WO?G?_@?` LhEM?W`C??_@?` LgEM?WoG?Aa??` LgEM`G_?G_`??P LgEM`W_?G?_@C@ L_AM?X_K@AB?C_ LgCM`YCG??_@C@ LgCM`Y??G?_`K? LhCM`Y??G?_@@@
LlO[PGA?G?_@?P LlO[PCC?G?_@?P LkO[@KoA??_@?` LkOC@CoD?W@O@O LMs`KGA?G?_@?P LMs`CKC?G?_@?` LMs_CCa@??_P@O LEs`KL??G?_@G@ LlgGiGA?G?_@?P Llg?iKG?G?_@@@ Ll_GiK_?G?_@A@ LhELQ_C?G?_@?P LhAKA?aE?a@O@O
""".split()
assert len(set(codes)) == len(codes) == 104
ops=list(itertools.combinations(range(5),2))
gs=[nx.from_graph6_bytes(s.encode()) for s in codes]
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
#include <deque>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using A=array<int,5>;using U=uint64_t;
const int N=3125,K=(N+63)/64,P[]={1,5,25,125,625},R[]={1,1,2,3};
using B=array<U,K>;
int code(int h,int c){return h==2?4:2*h+(c==2);}
int col(int a){return a/2;}
int clr(int a){return a==4?0:1+(a&1);}
vector<A> ps;vector<pair<int,int>> ops;
int perm[120][N];vector<int> succ[10][N];
auto t0=chrono::steady_clock::now();
double secs(){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}
bool has(const B&b,int s){return b[s/64]>>(s%64)&1;}
void put(B&b,int s){b[s/64]|=U(1)<<(s%64);}
int sizeB(const B&b){int n=0;for(U u:b)n+=__builtin_popcountll(u);return n;}
template<class F> void each(const B&b,F f){
    for(int i=0;i<K;i++)for(U u=b[i];u;u&=u-1)f(64*i+__builtin_ctzll(u));
}
B reorder(const B&b,int k){B z{};each(b,[&](int s){put(z,perm[k][s]);});return z;}
bool subset(const B&a,const B&b){
    for(int i=0;i<K;i++)if(a[i]&~b[i])return false;return true;
}
void down(B&b){
    // Within a fixed port-colour word, a farther C can simulate a nearer C.
    for(int p:P)for(int s=0;s<N;s++)if((s/p%5==1||s/p%5==3)&&has(b,s))put(b,s-p);
}
void init(){
    A p={0,1,2,3,4};do{ps.push_back(p);}while(next_permutation(p.begin(),p.end()));
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)ops.emplace_back(i,j);
    for(int s=0;s<N;s++){
        A a;for(int i=0;i<5;i++)a[i]=s/P[i]%5;
        for(int k=0;k<120;k++)for(int i=0;i<5;i++)perm[k][s]+=a[ps[k][i]]*P[i];
        for(int k=0;k<10;k++){
            auto [i,j]=ops[k];int u=a[i],v=a[j];
            for(int x=0;x<3;x++)for(int y=0;y<3;y++){
                if(x==y||x==col(u)||y==col(v))continue;
                if((x==2&&(clr(u)<2||clr(v)<1))||(y==2&&(clr(v)<2||clr(u)<1)))continue;
                int r=code(x,x==2?0:(y==2||col(u)==2?1:2));
                int t=code(y,y==2?0:(x==2||col(v)==2?1:2));
                succ[k][s].push_back(s+(r-u)*P[i]+(t-v)*P[j]);
            }
        }
    }
}
struct G{int n;A p;vector<pair<int,int>> e;};
G grow(G g,int k){
    auto[i,j]=ops[k];int n=g.n;
    g.e.emplace_back(g.p[i],n);g.e.emplace_back(n,n+1);g.e.emplace_back(n+1,g.p[j]);
    g.p[i]=n;g.p[j]=n+1;g.n+=2;return g;
}
struct End{B far{},free{};int id,k;};
End enumerate(const G&g,int id,int op){
    int n=g.n,ds[20][20],M[4][20]{},occ[4]{},ord[20],used=0;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=(i==j?0:99);
    for(auto[u,v]:g.e)ds[u][v]=ds[v][u]=1;
    for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int r=1;r<=3;r++)if(ds[i][j]<=r)M[r][i]|=1<<j;
    int k=0,front=0;for(int p:g.p){ord[k++]=p;used|=1<<p;front|=M[1][p];}
    for(int i=0;i<n;i++)if(!(used>>i&1))ord[k++]=i;
    End z;z.id=id;z.k=op;
    auto rec=[&](auto&self,int k)->void{
        if(k==n){
            int s=0;for(int i=0;i<5;i++){
                int u=g.p[i],h=0;while(!(occ[h]>>u&1))h++;
                s+=P[i]*code(h,M[1][u]&occ[2]?1:2);
            }
            put(z.free,s);if(!(front&occ[3]))put(z.far,s);return;
        }
        int u=ord[k],b=1<<u;
        for(int c=0;c<(k<5?3:4);c++)if(!(occ[c]&M[R[c]][u])){
            occ[c]^=b;self(self,k+1);occ[c]^=b;
        }
    };rec(rec,0);
    down(z.free);down(z.far);return z;
}
B transition(const B&b,int k){
    B z{};each(b,[&](int s){for(int v:succ[k][s])put(z,v);});down(z);return z;
}
B accept(const B&in){
    B a=in;
    for(int p:P){
        B b{};each(a,[&](int s){
            int t=s/p%5;
            for(int x=0;x<5;x++)if(col(t)!=col(x)&&clr(t)+clr(x)>=2)put(b,s+(x-t)*p);
        });a=b;
    }return a;
}
struct Family{B b;int id,k;string w;};
struct SetOrbit{vector<B> orbit;int size;int id,k;string w;};
deque<SetOrbit> lib;
bool covered(const B&b,int n){
    for(const auto&h:lib)if(h.size<=n)for(const auto&t:h.orbit)if(subset(t,b))return true;
    return false;
}
void insert(const Family&f,int n){
    SetOrbit h;h.size=n;h.id=f.id;h.k=f.k;h.w=f.w;
    std::set<B> orb;for(int k=0;k<120;k++)orb.insert(reorder(f.b,k));
    h.orbit.push_back(f.b);for(const auto&b:orb)if(b!=f.b)h.orbit.push_back(b);
    lib.push_back(move(h));
}
struct Challenge{B b;int id,op,k;};
vector<Challenge> cap;
bool closes(const B&b,int&fail){
    for(int j=0;j<int(cap.size());j++){
        bool ok=false;for(int i=0;i<K;i++)if(b[i]&cap[j].b[i]){ok=true;break;}
        if(!ok){fail=j;return false;}
    }return true;
}
void game(vector<Family> starts,bool doclose,const string&name){
    lib.clear();sort(starts.begin(),starts.end(),[](auto&a,auto&b){return sizeB(a.b)<sizeB(b.b);});
    int fail,empty=0;int unsafe=0;bool example=false;
    for(auto&f:starts){
        int n=sizeB(f.b);if(!n)empty++;
        if(doclose&&!closes(f.b,fail))unsafe++;
    }
    cout<<name<<" starts "<<starts.size()<<" empty "<<empty<<" immediate closure misses "<<unsafe<<endl;
    if(empty||unsafe)return;
    for(auto&f:starts){int n=sizeB(f.b);if(!covered(f.b,n))insert(f,n);}
    cout<<"initial template count "<<lib.size()<<endl;
    size_t i=0,last=lib.size();int depth=0;
    while(i<last){
        for(;i<last;i++){
            const auto&h=lib[i];
            for(int k=0;k<10;k++){
                B b=transition(h.orbit[0],k);int n=sizeB(b);
                if(covered(b,n))continue;
                string w=h.w+char('0'+k);
                if(!n||(doclose&&!closes(b,fail))){
                    cout<<"RESTRICTED FAILURE left "<<h.id<<" first rung "<<h.k<<" subsequent word "<<w
                        <<" possible rows "<<n;
                    if(n&&doclose)cout<<" right "<<cap[fail].id<<" rung "<<cap[fail].op<<" match index "<<cap[fail].k;
                    cout<<" completed intermediate depth "<<depth<<endl;return;
                }
                insert({b,h.id,h.k,w},n);
            }
            if(lib.size()>6000||secs()>190){
                cout<<"TRUNCATED intermediate depth "<<depth<<" library "<<lib.size()<<endl;return;
            }
        }
        cout<<"intermediate depth "<<++depth<<" new templates "<<lib.size()-last<<" total "<<lib.size()<<endl;
        last=lib.size();
    }
    cout<<"INDUCTIVE "<<name<<" all lengths"<<endl;
}
int main(){
    init();int n;cin>>n;vector<End> ends;
    for(int i=0;i<n;i++){
        G g;int m;cin>>g.n>>m;for(int&v:g.p)cin>>v;
        for(int j=0,u,v;j<m;j++){cin>>u>>v;g.e.emplace_back(u,v);}
        for(int k=0;k<10;k++)ends.push_back(enumerate(grow(g,k),i,k));
    }
    // A cap challenge is an accepted set of left single-colouring
    // signatures. Keep harder subsets only, retaining the witness index.
    vector<Challenge> cs;set<B> seen;
    for(auto&e:ends){
        auto a=accept(e.free);
        for(int k=0;k<120;k++){
            B b=reorder(a,k);if(seen.insert(b).second)cs.push_back({b,e.id,e.k,k});
        }
    }
    sort(cs.begin(),cs.end(),[](auto&a,auto&b){return sizeB(a.b)<sizeB(b.b);});
    for(auto&c:cs){
        bool redundant=false;for(auto&h:cap)if(subset(h.b,c.b)){redundant=true;break;}
        if(!redundant)cap.push_back(c);
    }
    cout<<"one-rung cap acceptance sets distinct "<<seen.size()<<" inclusion-minimal "<<cap.size()<<endl;
    vector<Family>far,free;
    for(auto&e:ends){far.push_back({e.far,e.id,e.k,""});free.push_back({e.free,e.id,e.k,""});}
    game(far,true,"left D clearance >=2, right >=1, capped");
    game(free,false,"left D clearance >=1, uncapped");
    // All possible initial configurations: a failure here identifies a
    // word that intrinsically needs D, regardless of both end pieces.
    B all{};for(int s=0;s<N;s++)put(all,s);
    game({{all,-1,-1,""}},false,"arbitrary initial profiles, uncapped");
}
'''
with tempfile.TemporaryDirectory(prefix="abc-interior-") as td:
    path=pathlib.Path(td)
    (path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    subprocess.run([str(path/"s")],input="\n".join(inputs),text=True,check=True)
```
