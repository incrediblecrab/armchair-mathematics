```python
# Use the bare caps as subsumption templates too. Reserve one rung on the
# right: unlike bare-versus-bare closure, every bare template can then pass
# the unrestricted closing test. No files from previous runs are needed.
import itertools, pathlib, subprocess, tempfile
import networkx as nx
from pysat.solvers import Minisat22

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
assert len(codes) == len(set(codes)) == 104, len(codes)
gs = [nx.from_graph6_bytes(s.encode()) for s in codes]
for es in ["02 03 04 12 13 16 45 56", "02 03 04 14 15 16 23 56"]:
    h = nx.Graph([tuple(map(int, e)) for e in es.split()])
    assert any(len(g) == 7 and nx.is_isomorphic(g,h) for g in gs)
data = [str(len(gs))]
for g in gs:
    p = sorted(u for u,d in g.degree() if d == 2)
    assert len(p) == 5
    data.append(" ".join(map(str,[len(g),len(g.edges),*p,*(v for e in g.edges for v in e)])))

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using A=array<int,5>;using U=uint64_t;using H=uint16_t;
using Row=pair<H,H>;using Table=array<vector<H>,1024>;
const int R[]={1,1,2,3},P[]={1,10,100,1000,10000};
vector<A> ps;vector<pair<int,int>> ops;
int bit[5][5],opid[5][5],best[1024],mn[1024],sw[1024],kind[1024];
H pw[120][1024],pm[120][32768],pe[120][1024];
int lo[120][1000],hi[120][100];
map<pair<int,int>,vector<int>> maps;
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
void init(){
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
        opid[i][j]=opid[j][i]=ops.size();bit[i][j]=bit[j][i]=1<<ops.size();ops.emplace_back(i,j);
    }
    A p={0,1,2,3,4};do{ps.push_back(p);}while(next_permutation(p.begin(),p.end()));
    fill(mn,mn+1024,1024);map<array<int,4>,int> kinds;
    for(int w=0;w<1024;w++){
        array<int,4> count{};
        for(int i=0;i<5;i++){
            int h=w>>(2*i)&3;sw[w]|=(h<2?h^1:h)<<(2*i);count[h]++;
        }
        if(count[0]>count[1])swap(count[0],count[1]);
        auto it=kinds.emplace(count,int(kinds.size())).first;kind[w]=it->second;
    }
    assert(kinds.size()<=64);
    for(int k=0;k<120;k++){
        auto q=ps[k];
        for(int w=0;w<1024;w++){
            for(int i=0;i<5;i++)pw[k][w]|=((w>>(2*q[i]))&3)<<(2*i);
            int e=0;for(auto [i,j]:ops)if(w&bit[q[i]][q[j]])e|=bit[i][j];
            pe[k][w]=e;if(e<mn[w]){mn[w]=e;best[w]=k;}
        }
        for(int m=0;m<32768;m++)for(int i=0;i<5;i++)pm[k][m]|=((m>>(3*q[i]))&7)<<(3*i);
        for(int s=0;s<1000;s++){int v=s;for(int j=0;j<3;j++,v/=10)lo[k][s]+=(v%10)*P[q[j]];}
        for(int s=0;s<100;s++)hi[k][s]=s%10*P[q[3]]+s/10*P[q[4]];
    }
    for(int a=0;a<1024;a++)if(a==mn[a])for(int b=0;b<1024;b++)if(b==mn[b]){
        auto&v=maps[{a,b}];for(int k=0;k<120;k++)if((pe[k][a]&b)==b)v.push_back(k);
    }
}
struct Port{int h,c,d;};using S=array<Port,5>;
S unpack(int w,int m){
    S s;for(int i=0;i<5;i++,w>>=2,m>>=3){
        int h=w&3;s[i]={h,h==2?0:1+(m&1),h==3?0:1+bool(m&2)+bool(m&4)};
    }return s;
}
void put(Table&t,const S&s){
    int w=0,m=0;for(int i=0;i<5;i++){
        auto [h,c,d]=s[i];
        w|=h<<(2*i);m|=((c==2)+2*(d>=2)+4*(d==3))<<(3*i);
    }
    auto&v=t[min(w,sw[w])];for(int a:v)if((a&m)==m)return;
    v.erase(remove_if(v.begin(),v.end(),[m](int a){return (a&m)==a;}),v.end());v.push_back(m);
}
struct Piece{
    int E,id,nw=0;A orig;string word;vector<Row>rows;array<H,64> hist{};
};
Piece pack(const Table&t,int E,int id,string word,A orig){
    int k=best[E];Piece q;q.E=mn[E];q.id=id;q.word=move(word);
    for(int i=0;i<5;i++)q.orig[i]=orig[ps[k][i]];
    for(int w=0;w<1024;w++)if(!t[w].empty()){
        int h=pw[k][w];h=min(h,sw[h]);q.nw++;q.hist[kind[h]]++;
        for(int m:t[w])q.rows.emplace_back(h,pm[k][m]);
    }
    sort(q.rows.begin(),q.rows.end(),[](Row a,Row b){
        int x=__builtin_popcount(a.second),y=__builtin_popcount(b.second);
        return x==y?a<b:x>y;
    });return q;
}
Piece seed(int id){
    int n,m;cin>>n>>m;A p;for(int&v:p)cin>>v;
    int ds[16][16],M[4][16]{},occ[4]{},ord[16],E=0,used=0;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=i==j?0:99;
    for(int k=0,u,v;k<m;k++){cin>>u>>v;ds[u][v]=ds[v][u]=1;}
    for(auto[i,j]:ops)if(ds[p[i]][p[j]]==1)E|=bit[i][j];
    for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int r=1;r<=3;r++)if(ds[i][j]<=r)M[r][i]|=1<<j;
    int l=0;for(int v:p){ord[l++]=v;used|=1<<v;}for(int i=0;i<n;i++)if(!(used>>i&1))ord[l++]=i;
    Table t;
    auto rec=[&](auto&self,int k)->void{
        if(k==n){
            S s;for(int i=0;i<5;i++){
                int u=p[i],h=0;while(!(occ[h]>>u&1))h++;
                s[i]={h,h==2?0:(M[1][u]&occ[2]?1:2),h==3?0:(M[1][u]&occ[3]?1:M[2][u]&occ[3]?2:3)};
            }put(t,s);return;
        }
        int u=ord[k],b=1<<u;
        for(int c=0;c<4;c++)if(!(M[R[c]][u]&occ[c])){
            occ[c]^=b;self(self,k+1);occ[c]^=b;
        }
    };rec(rec,0);
    return pack(t,E,id,"",ps[0]);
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
            auto at=[](int x,int y,Port u,Port v)->Port{
                return {x,min({2,u.c+1,v.c+2,x==2?0:9,y==2?1:9}),
                          min({3,u.d+1,v.d+2,x==3?0:9,y==3?1:9})};
            };
            auto a=s;a[i]=at(x,y,u,v);a[j]=at(y,x,v,u);
            for(int k=0;k<5;k++)if(k!=i&&k!=j)
                if((x==3&&(g.E&bit[k][i]))||(y==3&&(g.E&bit[k][j])))a[k].d=min(a[k].d,2);
            put(t,a);
        }
    }
    return pack(t,E,g.id,g.word+char('0'+opid[g.orig[i]][g.orig[j]]),g.orig);
}
vector<int> nod(const Piece&g){
    vector<int> rows;
    for(auto[w,m]:g.rows)for(int ww:{int(w),sw[w]}){
        auto a=unpack(ww,m);int z=0;
        for(int i=0;i<5;i++){
            auto [h,c,d]=a[i];if(h==3){z=-1;break;}
            z+=P[i]*((h==2?8:4*h+2*(c==1))+(d==1));
        }if(z>=0)rows.push_back(z);
    }
    sort(rows.begin(),rows.end());rows.erase(unique(rows.begin(),rows.end()),rows.end());return rows;
}
bool unrestricted(const Piece&g,const Piece&h,int k){
    auto q=ps[k];vector<S> right;
    for(auto [w,m]:h.rows)for(int ww:{int(w),sw[w]}){
        S b=unpack(ww,m),t;for(int i=0;i<5;i++)t[i]=b[q[i]];
        bool bad=false;for(auto [i,j]:ops)if((g.E&bit[i][j])&&t[i].h==3&&t[j].h==3)bad=true;
        if(!bad)right.push_back(t);
    }
    for(auto [w,m]:g.rows){
        S a=unpack(w,m);bool bad=false;for(auto[i,j]:ops)
            if((h.E&bit[q[i]][q[j]])&&a[i].h==3&&a[j].h==3)bad=true;
        if(bad)continue;
        for(const auto&t:right){
            bool ok=true;for(int i=0;i<5&&ok;i++)ok=a[i].h!=t[i].h&&a[i].c+t[i].c>=2&&a[i].d+t[i].d>=3;
            if(ok)return true;
        }
    }
    return false;
}
struct Checker{
    const vector<Piece>&right;int K,last;vector<U>T;vector<int>score;long long forced=0,checked=0;
    Checker(const vector<Piece>&g):right(g),K((g.size()+63)/64),last(g.size()%64),T(100000*K),score(100000){
        for(int j=0;j<int(g.size());j++)for(int s:nod(g[j]))T[s*K+j/64]|=U(1)<<(j%64);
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
    bool all(const Piece&g){
        auto rows=nod(g);sort(rows.begin(),rows.end(),[&](int a,int b){return score[a]>score[b];});
        for(int k=0;k<120;k++){
            vector<U> miss(K,~U(0));if(last)miss.back()=(U(1)<<last)-1;
            for(int s:rows){
                int z=lo[k][s%1000]+hi[k][s/1000];bool pending=false;
                for(int j=0;j<K;j++)pending|=bool(miss[j]&=~T[z*K+j]);
                if(!pending)break;
            }
            for(int j=0;j<K;j++)for(U bits=miss[j];bits;bits&=bits-1){
                const auto&h=right[64*j+__builtin_ctzll(bits)];
                if(!unrestricted(g,h,k)){
                    A p;for(int i=0;i<5;i++)p[g.orig[i]]=h.orig[ps[k][i]];
                    cout<<"ZERO "<<g.id<<" "<<(g.word.empty()?"-":g.word)<<" "<<h.id<<" "<<h.word;
                    for(int v:p)cout<<" "<<v;cout<<endl;return false;
                }forced++;
            }
        }
        checked+=120LL*right.size();return true;
    }
};
deque<Piece> lib;
bool covered(const Piece&g){
    Table t;for(auto[w,m]:g.rows)t[w].push_back(m);
    for(const auto&h:lib)if(h.nw<=g.nw){
        bool poss=true;
        for(int k=0;k<64;k++)if(h.hist[k]>g.hist[k]){poss=false;break;}
        if(!poss)continue;
        for(int k:maps.at({h.E,g.E})){
            bool all=true;
            for(auto[w,m]:h.rows){
                int v=pw[k][w];const auto&vec=t[min(v,sw[v])];int mm=pm[k][m];bool yes=false;
                for(int mask:vec)if((mask&mm)==mm){yes=true;break;}
                if(!yes){all=false;break;}
            }
            if(all)return true;
        }
    }
    return false;
}
bool harder(const Piece&a,const Piece&b){
    if(a.nw!=b.nw)return a.nw<b.nw;
    if(a.rows.size()!=b.rows.size())return a.rows.size()<b.rows.size();
    return __builtin_popcount(a.E)>__builtin_popcount(b.E);
}
int main(){
    init();int n;cin>>n;vector<Piece> bare,right;
    for(int i=0;i<n;i++){
        bare.push_back(seed(i));for(int j=0;j<10;j++)right.push_back(grow(bare.back(),j));
    }
    Checker ck(right);sort(bare.begin(),bare.end(),harder);
    for(auto&g:bare)if(!covered(g)){if(!ck.all(g))return 0;lib.push_back(move(g));}
    cout<<"bare templates "<<lib.size()<<"/"<<n<<" forced closing cases "<<ck.forced<<endl;
    size_t first=0,last=lib.size();int depth=0;
    while(first<last){
        long long attempts=0,added=0;
        for(;first<last;first++){
            vector<Piece> children;
            for(int j=0;j<10;j++)children.push_back(grow(lib[first],j));
            sort(children.begin(),children.end(),harder);
            for(auto&g:children){
                attempts++;if(covered(g))continue;
                if(!ck.all(g))return 0;lib.push_back(move(g));added++;
            }
            if(lib.size()>12000||sec()>208){
                cout<<"TRUNCATED completed prefix depth "<<depth<<" whole-word depth "<<depth+1
                    <<" partial next layer transitions "<<attempts<<" novel "<<added
                    <<" library "<<lib.size()<<" explicit closure checks "<<ck.checked<<endl;return 0;
            }
        }
        cout<<"prefix depth "<<depth+1<<" transitions "<<attempts<<" novel "<<added
            <<" total "<<lib.size()<<" explicit closure checks "<<ck.checked<<" requiring D "<<ck.forced
            <<" seconds "<<sec()<<endl;
        last=lib.size();depth++;
    }
    cout<<"FIXED POINT for all nonempty words; templates "<<lib.size()<<endl;
}
'''
ops = list(itertools.combinations(range(5), 2))
def build_half(idx, word):
    g = gs[int(idx)].copy()
    ports = sorted(u for u,d in g.degree() if d == 2)
    for k in ("" if word == "-" else word):
        i,j = ops[int(k)]
        x = len(g); y = x+1
        g.add_edges_from(((ports[i],x),(x,y),(y,ports[j])))
        ports[i],ports[j] = x,y
    return g,ports

def verify(line):
    _,l,w,r,z,*p = line.split()
    a,ap = build_half(l,w); b,bp = build_half(r,z)
    g = nx.disjoint_union(a,b)
    g.add_edges_from((u,len(a)+bp[int(k)]) for u,k in zip(ap,p))
    assert nx.is_connected(g) and all(d == 3 for _,d in g.degree())
    clauses = []
    for u,ds in nx.all_pairs_shortest_path_length(g):
        row = [4*u+c+1 for c in range(4)]
        clauses.append(row)
        clauses.extend([-x,-y] for x,y in itertools.combinations(row,2))
        for v,d in ds.items():
            if v < u:
                clauses.extend([-row[c],-(4*v+c+1)] for c,radius in enumerate((1,1,2,3)) if d<=radius)
    with Minisat22(bootstrap_with=clauses) as sol:
        assert not sol.solve(), "profile zero is a false obstruction"
    assert not nx.is_isomorphic(g,nx.petersen_graph())
    print("INDEPENDENT UNSAT",len(g),"vertices",len(clauses),"clauses",
          "graph6",nx.to_graph6_bytes(g,header=False).decode().strip(),"edges",sorted(g.edges()),flush=True)

with tempfile.TemporaryDirectory(prefix="port-order-") as td:
    path = pathlib.Path(td)
    (path/"t.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17","-march=native",str(path/"t.cpp"),"-o",str(path/"t")],check=True)
    with subprocess.Popen([str(path/"t")],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as proc:
        proc.stdin.write("\n".join(data)+"\n"); proc.stdin.close()
        for line in proc.stdout:
            print(line.rstrip(),flush=True)
            if line.startswith("ZERO "): verify(line)
        assert proc.wait() == 0
```
