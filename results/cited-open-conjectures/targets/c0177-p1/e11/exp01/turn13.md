```python
# Arbitrary words on THREE active rails, still with five-port caps. Keep
# both inactive-wire requirements tied to the same colouring as the active
# triple. Their no-D closing codes cannot worsen: no new vertex is adjacent
# to an inactive port. After a step the active-port graph is a single edge.
import pathlib, subprocess, tempfile
import networkx as nx

codes=r"""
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
assert len(codes)==len(set(codes))==104
inputs=[str(len(codes))]
for s in codes:
    g=nx.from_graph6_bytes(s.encode())
    p=sorted(u for u,d in g.degree() if d==2)
    inputs.append(" ".join(map(str,[len(g),len(g.edges),*p,*(v for e in g.edges for v in e)])))

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using A=array<int,5>;using U=uint64_t;using X=__uint128_t;
const int B=17,N=B*B*B,R[]={1,1,2,3},P[]={1,10,100,1000,10000};
struct D{int h,c,d;};D dig[B];int id[4][3][4],code[B],pr[]={1,B,B*B};
vector<pair<int,int>> op,op3={{0,1},{0,2},{1,2}};
vector<A> orders,ps;int lo[120][1000],hi[120][100],weak[B][2];
struct To{int n=0,v[12];};To tr[8][3][N];using V=vector<X>;
auto t0=chrono::steady_clock::now();
double secs(){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}
void init(){
    int z=0;
    for(int h=0;h<4;h++)for(int c=0;c<3;c++)for(int d=0;d<4;d++)if((h==2)==(c==0)&&(h==3)==(d==0)){
        id[h][c][d]=z;dig[z]={h,c,d};
        code[z++]=h==3?-1:(h==2?8:4*h+2*(c==1))+(d==1);
    }
    assert(z==B);
    for(int i=0;i<B;i++){
        auto[h,c,d]=dig[i];
        weak[i][0]=c==2?id[h][1][d]:i;weak[i][1]=d>=2?id[h][c][d-1]:i;
    }
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
        op.emplace_back(i,j);A p;int k=0;
        for(int u=0;u<5;u++)if(u!=i&&u!=j)p[k++]=u;
        p[3]=i;p[4]=j;orders.push_back(p);
    }
    A p={0,1,2,3,4};do{ps.push_back(p);}while(next_permutation(p.begin(),p.end()));
    for(int k=0;k<120;k++){
        for(int s=0;s<1000;s++){int v=s;for(int j=0;j<3;j++,v/=10)lo[k][s]+=v%10*P[ps[k][j]];}
        for(int s=0;s<100;s++)hi[k][s]=s%10*P[ps[k][3]]+s/10*P[ps[k][4]];
    }
    for(int E=0;E<8;E++)for(int k=0;k<3;k++)for(int s=0;s<N;s++){
        int a[]={s%B,s/B%B,s/B/B};auto[i,j]=op3[k];int h=3-i-j;
        auto u=dig[a[i]],v=dig[a[j]],t=dig[a[h]];
        if(u.h==3&&v.h==3)continue;
        auto edge=[&](int i,int j){if(i>j)swap(i,j);return E&(1<<(i==0?j-1:2));};
        for(int x=0;x<4;x++)for(int y=0;y<4;y++){
            if(x==y||x==u.h||y==v.h)continue;
            if((x==2&&(u.c<2||v.c<1))||(y==2&&(v.c<2||u.c<1)))continue;
            if((x==3&&(u.d<3||v.d<2))||(y==3&&(v.d<3||u.d<2)))continue;
            auto at=[](int x,int y,D u,D v){
                return id[x][min({2,u.c+1,v.c+2,x==2?0:9,y==2?1:9})]
                            [min({3,u.d+1,v.d+2,x==3?0:9,y==3?1:9})];
            };
            int dd=t.d;if((x==3&&edge(i,h))||(y==3&&edge(j,h)))dd=min(dd,2);
            int b=at(x,y,u,v)*pr[i]+at(y,x,v,u)*pr[j]+id[t.h][t.c][dd]*pr[h];
            auto&dst=tr[E][k][s];dst.v[dst.n++]=b;
        }
    }
}
void down(V&v){
    // Codes increase with either clearance within each fixed port colour.
    for(int p:pr)for(int s=N-1;s>=0;s--)if(v[s]){
        int a=s/p%B;
        for(int b:weak[a])if(b!=a)v[s+(b-a)*p]|=v[s];
    }
}
V step(const V&v,int E,int k){
    V t(N);for(int s=0;s<N;s++)if(v[s]){
        auto&dest=tr[E][k][s];for(int j=0;j<dest.n;j++)t[dest.v[j]]|=v[s];
    }down(t);return t;
}
struct G{int n;A p;vector<pair<int,int>>e;};
vector<A> profiles(const G&g){
    int n=g.n,ds[20][20],M[4][20]{},occ[4]{};
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=(i==j?0:99);
    for(auto[u,v]:g.e)ds[u][v]=ds[v][u]=1;
    for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int r=1;r<=3;r++)if(ds[i][j]<=r)M[r][i]|=1<<j;
    set<A> out;
    auto rec=[&](auto&self,int k)->void{
        if(k==n){
            A a;for(int z=0;z<5;z++){int u=g.p[z],h=0;while(!(occ[h]>>u&1))h++;
                a[z]=id[h][h==2?0:(M[1][u]&occ[2]?1:2)][h==3?0:(M[1][u]&occ[3]?1:M[2][u]&occ[3]?2:3)];
            }out.insert(a);return;
        }
        for(int c=0;c<4;c++)if(!(M[R[c]][k]&occ[c])){
            occ[c]^=1<<k;self(self,k+1);occ[c]^=1<<k;
        }
    };rec(rec,0);return {out.begin(),out.end()};
}
G grow(G g,int z){
    auto[i,j]=op[z];int n=g.n;g.e.emplace_back(g.p[i],n);g.e.emplace_back(n,n+1);
    g.e.emplace_back(n+1,g.p[j]);g.n+=2;g.p[i]=n;g.p[j]=n+1;return g;
}
vector<int> nod(const vector<A>&rows){
    set<int>out;for(auto&a:rows){
        int s=0;for(int i=0;i<5;i++){if(code[a[i]]<0){s=-1;break;}s+=code[a[i]]*P[i];}
        if(s>=0)out.insert(s);
    }return {out.begin(),out.end()};
}
struct Index{
    int n,K;vector<U>T;vector<int>score;
    Index(const vector<vector<int>>&rows):n(rows.size()),K((n+63)/64),T(100000*K),score(100000){
        for(int i=0;i<n;i++)for(int s:rows[i])T[s*K+i/64]|=U(1)<<(i%64);
        vector<U>V(T.size());
        for(int d:P){
            fill(V.begin(),V.end(),0);
            for(int a=0;a<10;a++)for(int b=0;b<10;b++)if(a/4!=b/4&&!(a&b&1)&&!(a>=8&&(b&2))&&!(b>=8&&(a&2)))
                for(int s=0;s<100000;s+=10*d){
                    U*dst=V.data()+(s+a*d)*K,*src=T.data()+(s+b*d)*K;
                    for(int j=0;j<d*K;j++)dst[j]|=src[j];
                }
            T.swap(V);
        }
        for(int s=0;s<100000;s++)for(int j=0;j<K;j++)score[s]+=__builtin_popcountll(T[s*K+j]);
    }
    long long closed(vector<int>rows){
        sort(rows.begin(),rows.end(),[&](int a,int b){return score[a]>score[b];});
        long long misses=0;
        for(int k=0;k<120;k++){
            vector<U>miss(K,~U(0));if(n%64)miss.back()=(U(1)<<(n%64))-1;
            for(int s:rows){
                bool more=false;int z=lo[k][s%1000]+hi[k][s/1000];
                for(int j=0;j<K;j++)more|=bool(miss[j]&=~T[z*K+j]);if(!more)break;
            }
            for(U v:miss)misses+=__builtin_popcountll(v);
        }return 120LL*n-misses;
    }
};
bool weaker(int b,int a){return a/4==b/4&&(b|a)==b;}
int main(){
    init();int n;cin>>n;vector<G>gs(n);vector<vector<A>>raw;vector<vector<int>>bare,rung;
    for(auto&g:gs){
        int m;cin>>g.n>>m;for(int&v:g.p)cin>>v;
        for(int i=0,u,v;i<m;i++){cin>>u>>v;g.e.emplace_back(u,v);}
        raw.push_back(profiles(g));bare.push_back(nod(raw.back()));
        for(int k=0;k<10;k++)rung.push_back(nod(profiles(grow(g,k))));
    }
    Index c0(bare),c1(rung);long long good0=0,good1=0,univ0=0,univ1=0,empty=0;map<int,int> rounds;
    for(int gi=0;gi<n;gi++)for(auto p:orders){
        auto&g=gs[gi];int E=0;
        for(int k=0;k<3;k++){
            auto[i,j]=op3[k];int a=g.p[p[i]],b=g.p[p[j]];
            for(auto[u,v]:g.e)if((a==u&&b==v)||(a==v&&b==u))E|=1<<k;
        }
        V initial(N);
        for(auto&a:raw[gi]){
            int b=code[a[p[3]]],c=code[a[p[4]]];if(b<0||c<0)continue;
            X flags=0;for(int x=0;x<10;x++)if(weaker(x,b))for(int y=0;y<10;y++)if(weaker(y,c))flags|=X(1)<<(x+10*y);
            initial[a[p[0]]+B*a[p[1]]+B*B*a[p[2]]]|=flags;
        }
        down(initial);array<V,3> t;for(int k=0;k<3;k++)t[k]=step(initial,E,k);
        // t[k] consists of guarantees for EVERY nonempty history ending
        // in k. Each bit is one fixed joint requirement on both bypasses.
        int r=0;
        for(;;){
            auto next=t;
            for(int k=0;k<3;k++)for(int j=0;j<3;j++){
                auto v=step(t[j],1<<j,k);for(int s=0;s<N;s++)next[k][s]&=v[s];
            }
            if(next==t)break;t.swap(next);r++;
        }
        rounds[r]++;
        for(int k=0;k<3;k++){
            set<int>rows;
            for(int s=0;s<N;s++)if(t[k][s]){
                int a=code[s%B],b=code[s/B%B],c=code[s/B/B];if(min({a,b,c})<0)continue;
                int low=a+10*b+100*c;
                for(int z=0;z<100;z++)if(t[k][s]>>z&1)rows.insert(low+1000*z);
            }
            vector<int> v(rows.begin(),rows.end());
            empty+=v.empty();auto n0=c0.closed(v),n1=c1.closed(v);
            good0+=n0;good1+=n1;univ0+=n0==120LL*c0.n;univ1+=n1==120LL*c1.n;
        }
    }
    long long fam=30LL*n;
    cout<<"fixed families (seed,active triple,last pair) "<<fam<<" empty no-D projection "<<empty<<endl;
    cout<<"strict refinement rounds per seed/triple";for(auto[k,v]:rounds)cout<<" "<<k<<":"<<v;cout<<endl;
    cout<<"arbitrary-length families certified vs bare caps "<<good0<<"/"<<fam*120*c0.n
        <<" closing vs EVERY bare cap and matching "<<univ0<<"/"<<fam<<endl;
    cout<<"arbitrary-length families certified vs one-rung caps "<<good1<<"/"<<fam*120*c1.n
        <<" closing vs EVERY one-rung cap and matching "<<univ1<<"/"<<fam<<endl;
    cout<<"seconds "<<secs()<<endl;
}
'''
with tempfile.TemporaryDirectory(prefix="three-live-") as td:
    path=pathlib.Path(td)
    (path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17","-march=native",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    subprocess.run([str(path/"s")],input="\n".join(inputs),text=True,check=True)
```
