```python
# A set of simultaneous guarantees, rather than one online colouring:
# intersect the attainable (downward-closed) profiles of pieces with the
# same labelled port-adjacency graph. Test induction under all ten rungs.
import pathlib, subprocess, tempfile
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
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using A=array<int,5>;using V=vector<unsigned short>;using T=array<V,1024>;
struct D{int h,c,d;};using S=array<D,5>;
const int R[]={1,1,2,3};
int bit[5][5],mn[1024],CW[120][1024],CM[120][32768];
vector<A> ps;vector<int> best[1024];vector<pair<int,int>> op;
void init(){
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){bit[i][j]=bit[j][i]=1<<op.size();op.emplace_back(i,j);}
    A p={0,1,2,3,4};do{ps.push_back(p);}while(next_permutation(p.begin(),p.end()));
    for(int E=0;E<1024;E++){
        mn[E]=1024;
        for(int k=0;k<120;k++){
            const A&q=ps[k];int e=0;
            for(auto [i,j]:op)if(E&bit[q[i]][q[j]])e|=bit[i][j];
            if(e<mn[E]){best[E].clear();mn[E]=e;}
            if(e==mn[E])best[E].push_back(k);
        }
    }
    for(int k=0;k<120;k++){
        for(int m=0;m<32768;m++)for(int i=0;i<5;i++)CM[k][m]|=((m>>(3*ps[k][i]))&7)<<(3*i);
        for(int w=0;w<1024;w++)for(int i=0;i<5;i++)CW[k][w]|=((w>>(2*ps[k][i]))&3)<<(2*i);
    }
}
void add(V&v,int m){
    for(auto h:v)if((h&m)==m)return;
    v.erase(remove_if(v.begin(),v.end(),[m](int h){return (m&h)==h;}),v.end());v.push_back(m);
}
void put(T&t,const S&s){
    int w=0,m=0;
    for(int i=0;i<5;i++){
        auto [h,c,d]=s[i];
        assert((h==2)==(c==0)&&(h==3)==(d==0));
        w|=h<<(2*i);m|=((c==2)+2*(d>=2)+4*(d==3))<<(3*i);
    }
    add(t[w],m);
}
S unpack(int w,int m){
    S s;
    for(int i=0;i<5;i++,w>>=2,m>>=3){
        int h=w&3;s[i]={h,h==2?0:1+(m&1),h==3?0:1+bool(m&2)+bool(m&4)};
    }
    return s;
}
T reord(const T&a,int k){
    T b;for(int w=0;w<1024;w++)for(int m:a[w])b[CW[k][w]].push_back(CM[k][m]);return b;
}
bool meet(T&a,const T&b){
    bool changed=false;
    for(int w=0;w<1024;w++){
        auto&v=a[w];if(v.empty())continue;
        V out;
        for(int m:v){
            bool covered=false;
            for(int n:b[w])if((m&n)==m){covered=true;break;}
            if(covered)add(out,m);
            else{changed=true;for(int n:b[w])add(out,m&n);}
        }
        v.swap(out);
    }
    return changed;
}
int sizeT(const T&t){int s=0;for(auto&v:t)s+=v.size();return s;}
struct Seed{
    int n,m,E=0; A p;int M[4][16]{},occ[4]{},ord[16],mask=0;T rows;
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
            S s;for(int i=0;i<5;i++){
                int u=p[i],h=0;while(!(occ[h]>>u&1))h++;
                s[i]={h,h==2?0:(M[1][u]&occ[2]?1:2),h==3?0:(M[1][u]&occ[3]?1:M[2][u]&occ[3]?2:3)};
            }
            put(rows,s);return;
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
T advance(const T&t,int E,int i,int j){
    T out;
    for(int w=0;w<1024;w++)for(int m:t[w]){
        S s=unpack(w,m);auto u=s[i],v=s[j];
        if(u.h==3&&v.h==3)continue;
        for(int x=0;x<4;x++)for(int y=0;y<4;y++){
            if(x==y||x==u.h||y==v.h)continue;
            if((x==2&&(u.c<2||v.c<1))||(y==2&&(v.c<2||u.c<1)))continue;
            if((x==3&&(u.d<3||v.d<2))||(y==3&&(v.d<3||u.d<2)))continue;
            S a=s;
            auto at=[](int x,int y,D u,D v)->D{
                return {x,min({2,u.c+1,v.c+2,x==2?0:9,y==2?1:9}),
                          min({3,u.d+1,v.d+2,x==3?0:9,y==3?1:9})};
            };
            a[i]=at(x,y,u,v);a[j]=at(y,x,v,u);
            for(int k=0;k<5;k++)if(k!=i&&k!=j){
                if((x==3&&(E&bit[k][i]))||(y==3&&(E&bit[k][j])))a[k].d=min(a[k].d,2);
            }
            put(out,a);
        }
    }
    return out;
}
map<int,T> lib;
bool impose(int E,const T&t){
    int m=mn[E];bool change=false;
    for(int k:best[E]){
        T b=reord(t,k);auto it=lib.find(m);
        if(it==lib.end()){lib.emplace(m,move(b));change=true;}
        else change|=meet(it->second,b);
    }
    return change;
}
bool fits(const T&a,int E,const T&b,int F){
    vector<S> vs;
    for(int w=0;w<1024;w++)for(int m:b[w])vs.push_back(unpack(w,m));
    for(int w=0;w<1024;w++)for(int m:a[w]){
        auto s=unpack(w,m);
        bool bad=false;for(auto [i,j]:op)if((F&bit[i][j])&&s[i].h==3&&s[j].h==3)bad=true;
        if(bad)continue;
        for(auto&t:vs){
            bool ok=true;
            for(int i=0;i<5&&ok;i++)ok=s[i].h!=t[i].h&&s[i].c+t[i].c>=2&&s[i].d+t[i].d>=3;
            if(ok)for(auto [i,j]:op)if((E&bit[i][j])&&t[i].h==3&&t[j].h==3)ok=false;
            if(ok)return true;
        }
    }
    return false;
}
int reE(int E,int k){
    int e=0;for(auto [i,j]:op)if(E&bit[ps[k][i]][ps[k][j]])e|=bit[i][j];return e;
}
void info(int pass){
    cout<<"pass "<<pass<<" maximal rows by geometry";
    for(auto&[e,t]:lib)cout<<" "<<e<<":"<<sizeT(t);cout<<endl;
}
void closures(const vector<Seed>&g){
    long long good=0,tested=0,templGood=0,templTested=0;
    for(auto&[e,t]:lib){
        for(auto&[f,u]:lib)for(int k=0;k<120;k++){
            templTested++;templGood+=fits(t,e,reord(u,k),reE(f,k));
        }
        for(const auto&u:g)for(int k=0;k<120;k++){
            tested++;good+=fits(t,e,reord(u.rows,k),reE(u.E,k));
        }
    }
    cout<<"mutual template closures "<<templGood<<"/"<<templTested
        <<" template vs seed "<<good<<"/"<<tested<<endl;
}
int main(){
    init();int n;cin>>n;vector<Seed>g(n);
    for(auto&s:g){
        s.read();
        for(auto [i,j]:op)impose(newE(s.E,i,j),advance(s.rows,s.E,i,j));
    }
    info(0);closures(g);
    for(int k=1;;k++){
        auto old=lib;bool changed=false;
        for(auto&[E,t]:old)for(auto [i,j]:op)changed|=impose(newE(E,i,j),advance(t,E,i,j));
        info(k);if(!changed)break;
    }
    closures(g);
}
'''
with tempfile.TemporaryDirectory(prefix="port-meet-") as td:
    path=pathlib.Path(td)
    (path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    subprocess.run([str(path/"s")],input="\n".join(inp),text=True,check=True)
```
