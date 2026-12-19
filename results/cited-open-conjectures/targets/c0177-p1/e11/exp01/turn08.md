```python
# Subsumption search: a piece can replace another for EVERY suffix if it
# realizes each of the other's simultaneous clearance guarantees and has
# no extra port edges. Unlike intersection by geometry, this keeps a
# library of alternatives. One rung is reserved on the closing-cap side.
import pathlib, subprocess, tempfile
import networkx as nx

codes=r"""Dhc FTpAG F]_IG F[UAG Hko`G_P HNaI?C` HN_GKD_ Hdp?HCo H}GGGCP Jxd?oG@?GG_ J{CZ?O@?GG_ Jr`oOC@?GO_ Jr`_gO@?GO_ Jr`PGO@?GO_ Jr@sOO@?GO_ Jb`t?O@?GO_ Jhf__C@?GO_ Jhf@?C@@Go? J@dECH_H?o? JtT_OC@?GG_ JtPg_C@?GO_ JtPHG_@?GO_ JtOi?C@@Go? JlU_OC@?GG_ Lk_GaK_?H?aOB? LhoGdCQ@??_@@@ LhD@G]??G?o@E? LIo`KMGC??_@C@ LIo`G]?_G_?@C@ LpQO`XG?_?_@?` LIc`Iq??G?o@@_ LIc`IM??G?o@E? LPq?jHGC??_@?` Lgogl_O?G?_@?` LgoGK_cGOcA??` Lg_gl`??G?`@C_ L_ogl`??G?c@C_ LgOGka?AHGCGC_ Lgogl?O?G?a@?o Lgo_lCO?G?a@B? LgogLCO?G?a@C_ LgoglCO?G?_@C@ LgogkC`C??_@C@ Lg_glDGC??_@C@ L_oglD_C??_@C@ LgOglEGC??_@C@ LxOWSgA?G?_@?` LxOWS_D?_?_@?` LxOWCgI?_?_@?` LxOOSgK?_?_@?` LxOWSGP?_?_@?` LxOWSGO?GA_O?` LwOWSgo?_?_@?` LwOWSg_?G__O?` LHFED_G?G?`@@_ LHFEL_G?G?_@A@ LHFEL?PA??_@A@ LHBEL_WA??_@A@ LHFEK_`A??_@A@ LHFCL`AA??_@A@ L@FEL`_A??_@A@ LLJKAoA?G?_@?` LLJKA_H?_?_@?` LLJCAoK?_?_@?` LLJGAqA?_?_@?` LLHKAqC?_?_@?` LHFELOO?G?_@A@ LHBELOWC??_@A@ LHBELOOAG_?@A@ LHFEKO_?W_?@A@ LxU?GsC?G?_@?` LxU??sE@??_@?` LxQ?GsO?G?`@@_ LwU?GcoA??_H@_ LwU?Gs_?G?a@@_ LFw_MCC?G?_@?` LCO_MEGS@_D?@_ LMo`KoC?G?_@?` LhEM`OC?G?_@?P LhEM`GG?G?_@?P LhEE@?QB?Q?_?P LhEM@GO?G?_PAO LhEM@WO?G?_@?` LhEM?W`C??_@?` LgEM?WoG?Aa??` LgEM`G_?G_`??P L_AM?X_K@AB?C_ LgCM`YCG??_@C@ LgCM`Y??G?_`K? LhCM`Y??G?_@@@ LlO[PGA?G?_@?P LlO[PCC?G?_@?P LkO[@KoA??_@?` LkOC@CoD?W@O@O LMs`KGA?G?_@?P LMs`CKC?G?_@?` LMs_CCa@??_P@O LEs`KL??G?_@G@ LlgGiGA?G?_@?P Llg?iKG?G?_@@@ Ll_GiK_?G?_@A@ LhELQ_C?G?_@?P LhAKA?aE?a@O@O""".split()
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
#include <chrono>
#include <cstdint>
#include <deque>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;using H=uint16_t;using A=array<int,5>;
using Row=pair<H,H>;using Table=array<vector<H>,1024>;
const int R[]={1,1,2,3},P10[]={1,10,100,1000,10000};
vector<A> ps;vector<pair<int,int>> ops;
int bit[5][5],pe[120][1024],mn[1024],best[1024],swapw[1024],sig[1024];
H pw[120][1024],pm[120][32768];vector<int> maps[32][32];
int lo[120][1000],hi[120][100];int geoId[1024];
auto t0=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}
void init(){
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){bit[i][j]=bit[j][i]=1<<ops.size();ops.emplace_back(i,j);}
    A p={0,1,2,3,4};do{ps.push_back(p);}while(next_permutation(p.begin(),p.end()));
    fill(mn,mn+1024,1024);
    for(int k=0;k<120;k++){
        auto q=ps[k];
        for(int w=0;w<1024;w++){
            for(int i=0;i<5;i++)pw[k][w]|=((w>>(2*q[i]))&3)<<(2*i);
            int e=0;for(auto [i,j]:ops)if(w&bit[q[i]][q[j]])e|=bit[i][j];
            pe[k][w]=e;if(e<mn[w]){mn[w]=e;best[w]=k;}
        }
        for(int m=0;m<32768;m++)for(int i=0;i<5;i++)pm[k][m]|=((m>>(3*q[i]))&7)<<(3*i);
        for(int s=0;s<1000;s++){int v=s;for(int j=0;j<3;j++,v/=10)lo[k][s]+=(v%10)*P10[q[j]];}
        for(int s=0;s<100;s++)hi[k][s]=s%10*P10[q[3]]+s/10*P10[q[4]];
    }
    for(int w=0;w<1024;w++)for(int i=0;i<5;i++){
        int h=w>>(2*i)&3;swapw[w]|=(h<2?h^1:h)<<(2*i);
    }
    vector<int> geo={1,20,28};
    for(int i=0;i<3;i++)geoId[geo[i]]=i;
    for(int a:geo)for(int b:geo)for(int k=0;k<120;k++)
        if((pe[k][a]&b)==b)maps[geoId[a]][geoId[b]].push_back(k);
}
void add(vector<H>&v,int m){
    for(int a:v)if((a&m)==m)return;
    v.erase(remove_if(v.begin(),v.end(),[m](int a){return (a&m)==a;}),v.end());v.push_back(m);
}
struct D{int h,c,d;};using S=array<D,5>;
S unpack(int w,int m){
    S s;for(int i=0;i<5;i++,w>>=2,m>>=3){
        int h=w&3;s[i]={h,h==2?0:1+(m&1),h==3?0:1+bool(m&2)+bool(m&4)};
    }return s;
}
void put(Table&t,const S&s){
    int w=0,m=0;for(int i=0;i<5;i++){
        auto [h,c,d]=s[i];
        w|=h<<(2*i);m|=((c==2)+2*(d>=2)+4*(d==3))<<(3*i);
    }add(t[min(w,swapw[w])],m);
}
struct Piece{
    int E=0,nw=0,id=-1;
    vector<int> word;vector<Row> rows;
};
Piece pack(const Table&t,int E,bool canonical){
    Piece q;int k=canonical?best[E]:0;q.E=pe[k][E];
    for(int w=0;w<1024;w++)if(!t[w].empty()){
        int h=pw[k][w];h=min(h,swapw[h]);q.nw++;
        for(int m:t[w])q.rows.emplace_back(h,pm[k][m]);
    }
    // Test the most demanding guarantees first in subsumption queries.
    sort(q.rows.begin(),q.rows.end(),[](Row a,Row b){
        int x=__builtin_popcount(a.second),y=__builtin_popcount(b.second);
        return x==y?a<b:x>y;
    });return q;
}
Piece seed(int id){
    int n,m;cin>>n>>m;A p;for(int&v:p)cin>>v;
    int ds[16][16],M[4][16]{},occ[4]{},ord[16],E=0,used=0;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=(i==j?0:99);
    for(int k=0,u,v;k<m;k++){cin>>u>>v;ds[u][v]=ds[v][u]=1;}
    for(auto[i,j]:ops)if(ds[p[i]][p[j]]==1)E|=bit[i][j];
    for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int r=1;r<=3;r++)if(ds[i][j]<=r)M[r][i]|=1<<j;
    int len=0;for(int v:p){ord[len++]=v;used|=1<<v;}
    for(int i=0;i<n;i++)if(!(used>>i&1))ord[len++]=i;
    Table t;
    auto rec=[&](auto&self,int k)->void{
        if(k==n){
            S s;for(int i=0;i<5;i++){int u=p[i],h=0;while(!(occ[h]>>u&1))h++;
                s[i]={h,h==2?0:(M[1][u]&occ[2]?1:2),h==3?0:(M[1][u]&occ[3]?1:M[2][u]&occ[3]?2:3)};
            }put(t,s);return;
        }
        int u=ord[k],b=1<<u;
        for(int c=0;c<4;c++)if(!(M[R[c]][u]&occ[c])){
            occ[c]^=b;self(self,k+1);occ[c]^=b;
        }
    };rec(rec,0);
    auto q=pack(t,E,false);q.id=id;return q;
}
Piece grow(const Piece&g,int op){
    auto[i,j]=ops[op];int E=bit[i][j];for(auto[a,b]:ops)
        if(a!=i&&a!=j&&b!=i&&b!=j&&(g.E&bit[a][b]))E|=bit[a][b];
    Table t;
    for(auto [w,m]:g.rows){
        auto s=unpack(w,m);auto u=s[i],v=s[j];
        if(u.h==3&&v.h==3)continue;
        for(int x=0;x<4;x++)for(int y=0;y<4;y++){
            if(x==y||x==u.h||y==v.h)continue;
            if((x==2&&(u.c<2||v.c<1))||(y==2&&(v.c<2||u.c<1)))continue;
            if((x==3&&(u.d<3||v.d<2))||(y==3&&(v.d<3||u.d<2)))continue;
            auto at=[](int x,int y,D u,D v)->D{
                return {x,min({2,u.c+1,v.c+2,x==2?0:9,y==2?1:9}),
                          min({3,u.d+1,v.d+2,x==3?0:9,y==3?1:9})};
            };
            auto a=s;a[i]=at(x,y,u,v);a[j]=at(y,x,v,u);
            for(int k=0;k<5;k++)if(k!=i&&k!=j)
                if((x==3&&(g.E&bit[k][i]))||(y==3&&(g.E&bit[k][j])))a[k].d=min(a[k].d,2);
            put(t,a);
        }
    }
    auto q=pack(t,E,true);q.id=g.id;q.word=g.word;
    // Operations in this trace are in the canonical geometry of the previous
    // step. Recording the canonicalizing permutation makes it reversible.
    q.word.push_back(120*op+best[E]);return q;
}
vector<int> nod(const Piece&g){
    vector<int> rows;
    for(auto[w,m]:g.rows)for(int ww:{int(w),swapw[w]}){
        auto a=unpack(ww,m);int z=0;
        for(int i=0;i<5;i++){
            auto [h,c,d]=a[i];if(h==3){z=-1;break;}
            z+=P10[i]*((h==2?8:4*h+2*(c==1))+(d==1));
        }if(z>=0)rows.push_back(z);
    }
    sort(rows.begin(),rows.end());rows.erase(unique(rows.begin(),rows.end()),rows.end());return rows;
}
struct Checker{
    int K,last;vector<U>T;vector<int> score;
    Checker(const vector<Piece>&g):K((g.size()+63)/64),last(g.size()%64),T(100000*K),score(100000){
        for(int j=0;j<int(g.size());j++)for(int s:nod(g[j]))T[s*K+j/64]|=U(1)<<(j%64);
        vector<U>V(T.size());
        for(int d:P10){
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
    bool all(const Piece&g){
        auto rows=nod(g);sort(rows.begin(),rows.end(),[&](int a,int b){return score[a]>score[b];});
        for(int k=0;k<120;k++){
            vector<U> miss(K,~U(0));if(last)miss.back()=(U(1)<<last)-1;
            bool pending=true;
            for(int s:rows){
                int z=lo[k][s%1000]+hi[k][s/1000];pending=false;
                for(int j=0;j<K;j++)pending|=bool(miss[j]&=~T[z*K+j]);
                if(!pending)break;
            }
            if(pending){
                int j=0;while(!miss[j])j++;
                cout<<"NO-D FILTER MISS seed "<<g.id<<" trace";for(int w:g.word)cout<<" "<<w;
                cout<<" right one-rung index "<<64*j+__builtin_ctzll(miss[j])<<" matching "<<k<<endl;
                return false;
            }
        }
        return true;
    }
};
deque<Piece> lib;
long long trials=0,checks=0;
bool covered(const Piece&g){
    Table t;for(auto[w,m]:g.rows)t[w].push_back(m);
    for(const auto&h:lib)if(h.nw<=g.nw){
        for(int k:maps[geoId[h.E]][geoId[g.E]]){
            trials++;bool all=true;
            for(auto[w,m]:h.rows){
                int v=pw[k][w];const auto&vec=t[min(v,swapw[v])];int mm=pm[k][m];bool yes=false;
                for(int mask:vec)if((mask&mm)==mm){yes=true;break;}
                if(!yes){all=false;break;}
            }
            if(all)return true;
        }
    }
    return false;
}
int main(){
    init();int n;cin>>n;vector<Piece> initset;
    for(int i=0;i<n;i++){auto s=seed(i);for(int op=0;op<10;op++)initset.push_back(grow(s,op));}
    Checker ck(initset);
    sort(initset.begin(),initset.end(),[](const Piece&a,const Piece&b){
        if(a.nw!=b.nw)return a.nw<b.nw;
        return a.rows.size()<b.rows.size();
    });
    for(auto&g:initset)if(!covered(g)){if(!ck.all(g))return 0;lib.push_back(move(g));}
    cout<<"initial hard representatives "<<lib.size()<<" / 1040"<<endl;
    size_t first=0,last=lib.size();int depth=1;
    while(first<last){
        size_t start=first;long long skipped=0;
        for(;first<last;first++){
            const auto&g=lib[first];
            for(int k=0;k<10;k++){
                auto a=grow(g,k);
                if(covered(a))skipped++;
                else{
                    if(!ck.all(a))return 0;
                    lib.push_back(move(a));
                }
            }
            if(lib.size()>12000||sec()>205){
                cout<<"TRUNCATED processing half-depth "<<depth<<" parents "<<first-start+1<<"/"<<last-start
                    <<" total library "<<lib.size()<<" completed whole-word depth at least "<<depth+1
                    <<" seconds "<<sec()<<endl;return 0;
            }
        }
        cout<<"half-depth "<<depth+1<<" new "<<lib.size()-last<<" dominated "<<skipped
            <<" total "<<lib.size()<<" permutation trials "<<trials<<" seconds "<<sec()<<endl;
        last=lib.size();depth++;
    }
    cout<<"INDUCTIVE LIBRARY: all words of lengths >=2 close with no D on the final one-rung middle cut"<<endl;
}
'''
with tempfile.TemporaryDirectory(prefix="subsumption-") as td:
    path=pathlib.Path(td)
    (path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    subprocess.run([str(path/"s")],input="\n".join(inp),text=True,check=True)
```
