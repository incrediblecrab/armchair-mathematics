```python
# Test an all-depth sufficient condition, not a depth extrapolation.
# Can one keep ONE actual boundary colouring online, choosing the two new
# colours after seeing each rung, and still close against every hard cap?
import itertools, pathlib, tempfile, subprocess
import networkx as nx

codes=r"""Dhc FTpAG F]_IG F[UAG Hko`G_P HNaI?C` HN_GKD_ Hdp?HCo H}GGGCP Jxd?oG@?GG_ J{CZ?O@?GG_ Jr`oOC@?GO_ Jr`_gO@?GO_ Jr`PGO@?GO_ Jr@sOO@?GO_ Jb`t?O@?GO_ Jhf__C@?GO_ Jhf@?C@@Go? J@dECH_H?o? JtT_OC@?GG_ JtPg_C@?GO_ JtPHG_@?GO_ JtOi?C@@Go? JlU_OC@?GG_ Lk_GaK_?H?aOB? LhoGdCQ@??_@@@ LhD@G]??G?o@E? LIo`KMGC??_@C@ LIo`G]?_G_?@C@ LpQO`XG?_?_@?` LIc`Iq??G?o@@_ LIc`IM??G?o@E? LPq?jHGC??_@?` Lgogl_O?G?_@?` LgoGK_cGOcA??` Lg_gl`??G?`@C_ L_ogl`??G?c@C_ LgOGka?AHGCGC_ Lgogl?O?G?a@?o Lgo_lCO?G?a@B? LgogLCO?G?a@C_ LgoglCO?G?_@C@ LgogkC`C??_@C@ Lg_glDGC??_@C@ L_oglD_C??_@C@ LgOglEGC??_@C@ LxOWSgA?G?_@?` LxOWS_D?_?_@?` LxOWCgI?_?_@?` LxOOSgK?_?_@?` LxOWSGP?_?_@?` LxOWSGO?GA_O?` LwOWSgo?_?_@?` LwOWSg_?G__O?` LHFED_G?G?`@@_ LHFEL_G?G?_@A@ LHFEL?PA??_@A@ LHBEL_WA??_@A@ LHFEK_`A??_@A@ LHFCL`AA??_@A@ L@FEL`_A??_@A@ LLJKAoA?G?_@?` LLJKA_H?_?_@?` LLJCAoK?_?_@?` LLJGAqA?_?_@?` LLHKAqC?_?_@?` LHFELOO?G?_@A@ LHBELOWC??_@A@ LHBELOOAG_?@A@ LHFEKO_?W_?@A@ LxU?GsC?G?_@?` LxU??sE@??_@?` LxQ?GsO?G?`@@_ LwU?GcoA??_H@_ LwU?Gs_?G?a@@_ LFw_MCC?G?_@?` LCO_MEGS@_D?@_ LMo`KoC?G?_@?` LhEM`OC?G?_@?P LhEM`GG?G?_@?P LhEE@?QB?Q?_?P LhEM@GO?G?_PAO LhEM@WO?G?_@?` LhEM?W`C??_@?` LgEM?WoG?Aa??` LgEM`G_?G_`??P LgEM`W_?G?_@C@ L_AM?X_K@AB?C_ LgCM`YCG??_@C@ LgCM`Y??G?_`K? LhCM`Y??G?_@@@ LlO[PGA?G?_@?P LlO[PCC?G?_@?P LkO[@KoA??_@?` LkOC@CoD?W@O@O LMs`KGA?G?_@?P LMs`CKC?G?_@?` LMs_CCa@??_P@O LEs`KL??G?_@G@ LlgGiGA?G?_@?P Llg?iKG?G?_@@@ Ll_GiK_?G?_@A@ LhELQ_C?G?_@?P LhAKA?aE?a@O@O""".split()
gs=[nx.from_graph6_bytes(s.encode()) for s in codes]
assert len(gs)==104
inp=[str(len(gs))]
for g in gs:
    p=sorted(u for u,d in g.degree() if d==2)
    inp.append(" ".join(map(str,[len(g),len(g.edges),*p,*(v for e in g.edges for v in e)])))

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using A=array<int,5>;using U=uint64_t;
const int B=17,N=B*B*B*B*B,R[]={1,1,2,3},P[]={1,17,289,4913,83521};
int col[B],dc[B],dd[B],idx[4][3][4],sw[B],bit[5][5],mn[1024];
vector<A> perm; vector<int> canonPerm[1024];vector<pair<int,int>> op;
vector<A> digits;
void init(){
    int z=0;
    for(int h=0;h<4;h++)for(int c=0;c<=2;c++)for(int d=0;d<=3;d++)
        if((h==2)==(c==0)&&(h==3)==(d==0)){
            col[z]=h;dc[z]=c;dd[z]=d;idx[h][c][d]=z++;
        }
    assert(z==B);
    for(int a=0;a<B;a++)sw[a]=idx[col[a]<2?(col[a]^1):col[a]][dc[a]][dd[a]];
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
        bit[i][j]=bit[j][i]=1<<op.size();op.emplace_back(i,j);
    }
    A a={0,1,2,3,4};do{perm.push_back(a);}while(next_permutation(a.begin(),a.end()));
    for(int E=0;E<1024;E++){
        mn[E]=1024;
        for(int k=0;k<120;k++){
            int t=0;auto q=perm[k];for(auto [i,j]:op)if(E&bit[q[i]][q[j]])t|=bit[i][j];
            if(t<mn[E]){canonPerm[E].clear();mn[E]=t;}
            if(mn[E]==t)canonPerm[E].push_back(k);
        }
    }
    digits.resize(N);for(int s=0;s<N;s++){int t=s;for(int&i:digits[s]){i=t%B;t/=B;}}
}
int rearr(const A&a,const A&q){int s=0;for(int i=0;i<5;i++)s+=P[i]*a[q[i]];return s;}
U canonical(int E,const A&a){
    int best=N;
    for(int k:canonPerm[E]){
        A q=perm[k];int s=0,t=0;
        for(int i=0;i<5;i++){int v=a[q[i]];s+=P[i]*v;t+=P[i]*sw[v];}
        best=min({best,s,t});
    }
    return U(mn[E])*N+best;
}
struct Seed{
    int n,m,E=0; A p;int M[4][16]{},occ[4]{},ord[16],mask=0;
    unordered_set<int> rows;
    void read(){
        cin>>n>>m;int ds[16][16];
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=(i==j?0:99);
        for(int&v:p){cin>>v;mask|=1<<v;}
        for(int k=0,u,v;k<m;k++){cin>>u>>v;ds[u][v]=ds[v][u]=1;}
        for(auto [i,j]:op)if(ds[p[i]][p[j]]==1)E|=bit[i][j];
        for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int r=1;r<=3;r++)if(ds[i][j]<=r)M[r][i]|=1<<j;
        int k=0;for(int v:p)ord[k++]=v;for(int i=0;i<n;i++)if(!(mask>>i&1))ord[k++]=i;
        rec(0);
    }
    void rec(int k){
        if(k==n){
            int s=0;for(int i=0;i<5;i++){
                int u=p[i],h=0;while(!(occ[h]>>u&1))h++;
                int c=h==2?0:(M[1][u]&occ[2]?1:2);
                int d=h==3?0:(M[1][u]&occ[3]?1:M[2][u]&occ[3]?2:3);
                s+=P[i]*idx[h][c][d];
            }
            rows.insert(s);return;
        }
        int u=ord[k],b=1<<u;
        for(int c=0;c<4;c++)if(!(M[R[c]][u]&occ[c])){
            occ[c]^=b;rec(k+1);occ[c]^=b;
        }
    }
};
int newE(int E,int i,int j){
    int e=bit[i][j];for(auto [a,b]:op)
        if(a!=i&&a!=j&&b!=i&&b!=j&&(E&bit[a][b]))e|=bit[a][b];return e;
}
int numD(const A&s){int h=0;for(int a:s)h+=col[a]==3;return h;}
template<class F> void advance(const A&s,int E,int i,int j,F save){
    int u=s[i],v=s[j];
    if(col[u]==3&&col[v]==3)return;
    for(int x=0;x<4;x++)for(int y=0;y<4;y++){
        if(x==y||x==col[u]||y==col[v])continue;
        if((x==2&&(dc[u]<2||dc[v]<1))||(y==2&&(dc[v]<2||dc[u]<1)))continue;
        if((x==3&&(dd[u]<3||dd[v]<2))||(y==3&&(dd[v]<3||dd[u]<2)))continue;
        A a=s;
        auto at=[](int x,int y,int u,int v){
            int c=min({2,dc[u]+1,dc[v]+2,x==2?0:9,y==2?1:9});
            int d=min({3,dd[u]+1,dd[v]+2,x==3?0:9,y==3?1:9});
            return idx[x][c][d];
        };
        a[i]=at(x,y,u,v);a[j]=at(y,x,v,u);
        for(int k=0;k<5;k++)if(k!=i&&k!=j){
            int d=dd[s[k]];
            if(x==3&&(E&bit[k][i]))d=min(d,2);
            if(y==3&&(E&bit[k][j]))d=min(d,2);
            a[k]=idx[col[s[k]]][dc[s[k]]][d];
        }
        save(a);
    }
}
unordered_map<U,int> ids;vector<U> states;
int intern(U k){
    auto [it,ok]=ids.emplace(k,int(states.size()));if(ok)states.push_back(k);return it->second;
}
using Moves=array<vector<int>,10>;
vector<Moves> moves;
vector<vector<int>> starts[2];
vector<vector<int>> caps[2];
bool ok(int a,int b){return col[a]!=col[b]&&dc[a]+dc[b]>=2&&dd[a]+dd[b]>=3;}
void build(vector<Seed>&gs){
    for(auto&g:gs){
        vector<int> ss,rr;
        for(int s:g.rows)if(numD(digits[s])<=1){
            ss.push_back(intern(canonical(g.E,digits[s])));rr.push_back(s);
        }
        starts[0].push_back(ss);caps[0].push_back(rr);
        for(auto [i,j]:op){
            unordered_set<int> seen,st;int E=newE(g.E,i,j);
            for(int s:g.rows)advance(digits[s],g.E,i,j,[&](const A&a){
                if(numD(a)>1)return;
                int t=rearr(a,perm[0]);if(seen.insert(t).second)st.insert(intern(canonical(E,a)));
            });
            starts[1].emplace_back(st.begin(),st.end());caps[1].emplace_back(seen.begin(),seen.end());
        }
    }
    for(size_t k=0;k<states.size();k++){
        U state=states[k];int E=state/N;A s=digits[state%N];Moves m;
        for(int t=0;t<10;t++){
            auto [i,j]=op[t];int e=newE(E,i,j);
            advance(s,E,i,j,[&](const A&a){
                if(numD(a)<=1)m[t].push_back(intern(canonical(e,a)));
            });
            auto&v=m[t];sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
        }
        moves.push_back(move(m));
    }
    cout<<"reachable canonical single-colouring states "<<states.size()<<endl;
}
// Process cap libraries 64 pieces at a time: tensor transform on 5 wires.
// Both rows have at most one D port, so a path crossing the cut twice
// cannot introduce a D-D conflict on either side.
vector<char> accepts(const vector<vector<int>>&lib){
    vector<char> yes(N,1);vector<U>T(N),V(N);
    for(size_t b=0;b<lib.size();b+=64){
        fill(T.begin(),T.end(),0);
        int k=min(size_t(64),lib.size()-b);
        for(int j=0;j<k;j++)for(int s:lib[b+j])T[s]|=U(1)<<j;
        for(int d:P){
            fill(V.begin(),V.end(),0);
            for(int i=0;i<B;i++)for(int j=0;j<B;j++)if(ok(i,j))
                for(int s=0;s<N;s+=B*d){
                    U*dst=V.data()+s+i*d;U*src=T.data()+s+j*d;
                    for(int t=0;t<d;t++)dst[t]|=src[t];
                }
            T.swap(V);
        }
        U need=k==64?~U(0):(U(1)<<k)-1;
        for(int s=0;s<N;s++)if(T[s]!=need)yes[s]=0;
    }
    vector<char>safe(states.size(),1);
    for(size_t i=0;i<states.size();i++){
        const A&a=digits[states[i]%N];
        for(auto&q:perm)if(!yes[rearr(a,q)]){safe[i]=0;break;}
    }
    return safe;
}
void game(vector<char> safe,const char*name){
    cout<<name<<" kernel sizes";
    for(;;){
        cout<<" "<<count(safe.begin(),safe.end(),char(1));
        auto next=safe;
        for(size_t i=0;i<safe.size();i++)if(safe[i]){
            for(auto&v:moves[i])if(none_of(v.begin(),v.end(),[&](int j){return bool(safe[j]);})){
                next[i]=0;break;
            }
        }
        if(next==safe)break;
        safe.swap(next);
    }
    cout<<endl;
    for(int d=0;d<=1;d++){
        int n=0;vector<int>bad;
        for(auto&ss:starts[d]){
            if(none_of(ss.begin(),ss.end(),[&](int i){return bool(safe[i]);}))bad.push_back(n);
            n++;
        }
        cout<<"initial half-depth "<<d<<" hitting kernel "<<n-bad.size()<<"/"<<n;
        if(!bad.empty())cout<<" first miss "<<bad.front();cout<<endl;
    }
}
int main(){
    init();int n;cin>>n;vector<Seed>g(n);for(auto&s:g)s.read();build(g);
    game(vector<char>(states.size(),1),"indefinite growth only");
    game(accepts(caps[0]),"all 104 bare caps");
    game(accepts(caps[1]),"all 1040 one-rung caps");
}
'''
with tempfile.TemporaryDirectory(prefix="port-game-") as td:
    d=pathlib.Path(td)
    (d/"t.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17","-march=native",str(d/"t.cpp"),"-o",str(d/"t")],check=True)
    subprocess.run([str(d/"t")],input="\n".join(inp),text=True,check=True)
```
