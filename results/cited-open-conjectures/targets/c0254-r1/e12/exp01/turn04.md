```python
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations, combinations_with_replacement, product
import subprocess
import time
import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Solver

# Rebuild and consume the census in one run: no files from earlier turns needed.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t; using H=uint64_t; using E=pair<int,int>;
int lo(U a){return __builtin_ctz(a);}
int pc(U a){return __builtin_popcount(a);}
struct G{unsigned char n=0,a[22][3]{};};
vector<E> edges(const G&g){
    vector<E> es;es.reserve(33);
    for(int v=0;v<g.n;v++)for(int w:g.a[v])if(v<w)es.emplace_back(v,w);
    return es;
}
int mult(const G&g,int v,int w){
    auto a=g.a[v];return (a[0]==w)+(a[1]==w)+(a[2]==w);
}
void replace1(G&g,int v,int x,int y){
    for(auto &j:g.a[v])if(j==x){j=y;return;}abort();
}
void row(G&g,int v,int x,int y,int z){g.a[v][0]=x;g.a[v][1]=y;g.a[v][2]=z;}
G dip(G g,E e){
    int p=g.n++,q=g.n++;auto [a,b]=e;
    replace1(g,a,b,p);replace1(g,b,a,q);row(g,p,a,q,q);row(g,q,b,p,p);return g;
}
G tri(G g,int v){
    int p=g.n++,q=g.n++,a=g.a[v][0],b=g.a[v][1],c=g.a[v][2];
    replace1(g,b,v,p);replace1(g,c,v,q);
    row(g,v,a,p,q);row(g,p,b,v,q);row(g,q,c,v,p);return g;
}
G ins(G g,E e,E f){
    int p=g.n++,q=g.n++;auto [a,b]=e;auto [c,d]=f;
    replace1(g,a,b,p);replace1(g,b,a,p);replace1(g,c,d,q);replace1(g,d,c,q);
    row(g,p,a,b,q);row(g,q,c,d,p);return g;
}
H mix(H a){a^=a>>29;a*=0x9e3779b97f4a7c15ULL;return a^(a>>31);}
H signature(const G&g,H*h){
    U r[22],s[22],all=(1u<<g.n)-1;H z[22];
    for(int v=0;v<g.n;v++){r[v]=1u<<v;h[v]=1;}
    for(;;){
        U common=all;
        for(int v=0;v<g.n;v++){
            auto a=g.a[v];s[v]=r[v]|r[a[0]]|r[a[1]]|r[a[2]];
            common&=s[v];h[v]=31*h[v]+pc(s[v]);
        }
        if(common==all)break;
        memcpy(r,s,g.n*sizeof(U));
    }
    for(int t=0;t<4;t++){
        for(int v=0;v<g.n;v++)z[v]=mix(h[v]);
        for(int v=0;v<g.n;v++){auto a=g.a[v];h[v]=3*z[v]+z[a[0]]+z[a[1]]+z[a[2]];}
    }
    H key=0;for(int v=0;v<g.n;v++)key+=mix(h[v]);return key;
}
struct Iso{
    const G&a,&b;U pool[22]{},adj[22]{};int im[22];
    Iso(const G&g,const G&h,const H*x,const H*y):a(g),b(h){
        fill(im,im+a.n,-1);
        for(int v=0;v<a.n;v++){
            for(int w=0;w<b.n;w++)if(x[v]==y[w])pool[v]|=1u<<w;
            for(int w:b.a[v])adj[v]|=1u<<w;
        }
    }
    template<class F>bool go(U left,U free,F&done){
        if(!left)return done(im);
        int v=-1,small=100;U cand=0;
        for(U m=left;m;m&=m-1){
            int i=lo(m);U p=pool[i]&free;
            for(int j:a.a[i])if(im[j]>=0)p&=adj[im[j]];
            int k=pc(p);if(!k)return false;
            if(k<small){small=k;v=i;cand=p;if(k==1)break;}
        }
        for(;cand;cand&=cand-1){
            int w=lo(cand);bool ok=true;
            for(int j:a.a[v])if(im[j]>=0&&mult(a,v,j)!=mult(b,w,im[j]))ok=false;
            if(ok){
                im[v]=w;if(go(left^(1u<<v),free^(1u<<w),done))return true;im[v]=-1;
            }
        }
        return false;
    }
};
struct Census{
    vector<G> gs;unordered_multimap<H,int> table;
    void add(const G&g){
        H h[22],k[22],key=signature(g,h);U all=(1u<<g.n)-1;
        auto [i,end]=table.equal_range(key);
        for(;i!=end;++i){
            auto&o=gs[i->second];signature(o,k);Iso iso(g,o,h,k);
            auto first=[](int*){return true;};
            if(iso.go(all,all,first))return;
        }
        table.emplace(key,gs.size());gs.push_back(g);
    }
};
template<class F>void pairs(const G&g,const vector<E>&es,F cb){
    int idx[22][22],m=es.size(),nt=0;H hit[33]{};
    for(int i=0;i<m;i++){auto [a,b]=es[i];idx[a][b]=idx[b][a]=i;}
    for(auto [a,b]:es)for(int c:g.a[a])if(c>b&&mult(g,b,c)){
        H bit=1ULL<<nt++;
        hit[idx[a][b]]|=bit;hit[idx[a][c]]|=bit;hit[idx[b][c]]|=bit;
    }
    if(nt>4)return;
    for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)if((hit[i]|hit[j])==(1ULL<<nt)-1){
        auto [a,b]=es[i];auto [c,d]=es[j];if(a!=c&&a!=d&&b!=c&&b!=d)cb(i,j);
    }
}
// In a 3-edge-colorable child, take the color class containing its new
// joining edge. Its restriction is a parent matching whose complementary
// cycles become even after the two subdivisions. This condition is also sufficient.
struct Factors{
    const G&g;vector<E> es;int id[22][3]{},ends[33]{},xr[22]{},match[22]{};
    H covered[33]{};bool even=false,collect;
    Factors(const G&x,bool c):g(x),es(edges(g)),collect(c){
        int deg[22]{};
        for(int e=0;e<(int)es.size();e++){
            auto [a,b]=es[e];ends[e]=a^b;id[a][deg[a]++]=e;id[b][deg[b]++]=e;
            xr[a]^=e;xr[b]^=e;
        }
        visit((1u<<g.n)-1);
    }
    void cross(H a,H b){for(;a;a&=a-1)covered[__builtin_ctzll(a)]|=b;}
    bool factor(){
        U left=(1u<<g.n)-1;H cyc[11],odd[2];int nc=0,no=0;
        while(left){
            int s=lo(left),v=s,e=id[v][id[v][0]==match[v]],len=0;H mask=0;
            do{
                left^=1u<<v;mask|=1ULL<<e;++len;
                v^=ends[e];e^=xr[v]^match[v];
            }while(v!=s);
            if(len&1){if(!collect||no==2)return false;odd[no++]=mask;}
            cyc[nc++]=mask;
        }
        if(!no){
            even=true;if(!collect)return true;
            for(int i=0;i<nc;i++)cross(cyc[i],cyc[i]);
        }else{assert(no==2);cross(odd[0],odd[1]);cross(odd[1],odd[0]);}
        return false;
    }
    bool visit(U free){
        if(!free)return factor();
        int v=lo(free);free^=1u<<v;
        for(int e:id[v]){
            int w=v^ends[e];
            if(free&(1u<<w)){match[v]=match[w]=e;if(visit(free^(1u<<w)))return true;}
        }
        return false;
    }
};
struct Arm{
    static constexpr U arm=(1u<<23)-1,port=1u<<22,parent=1u<<23;
    U adj[24]{},near[24]{},force[24][24]{},witness=0;
    int goal;
    void edge(int a,int b){adj[a]|=1u<<b;adj[b]|=1u<<a;}
    void pairrule(int a,int b,int c){
        near[a]|=1u<<b;near[b]|=1u<<a;force[a][b]|=1u<<c;force[b][a]|=1u<<c;
    }
    Arm(const vector<E>&es,int root){
        for(int i=0;i<33;i++){
            auto [a,b]=es[i];if(i==root){edge(a,22);edge(b,22);}else edge(a,b);
        }
        edge(22,23);
        for(int v=0;v<23;v++){
            assert(pc(adj[v])==3);
            for(U q=adj[v];q;q&=q-1)for(U r=q&(q-1);r;r&=r-1){
                int a=lo(q),b=lo(r);pairrule(a,b,v);pairrule(a,v,b);pairrule(b,v,a);
            }
        }
    }
    bool go(U b,U w,U qb,U qw){
        for(;;){
            if((qb&w)||(qw&b)||(qb&qw))return false;
            qb&=~b;qw&=~w;if(!(qb|qw))break;
            bool black=qb!=0;U &q=black?qb:qw,&opp=black?qw:qb,&mine=black?b:w;
            int x=lo(q);q&=q-1;
            for(U p=mine&near[x];p;p&=p-1)opp|=force[x][lo(p)];
            mine|=1u<<x;
        }
        int nb=pc(b&arm),nw=pc(w&arm);
        if(nb>goal||nw>23-goal)return false;
        U rem=arm&~(b|w);if(!rem){witness=b&arm;return true;}
        if(nb==goal)return go(b,w,0,rem);
        if(nw==23-goal)return go(b,w,rem,0);
        int best=-1,v=-1;
        for(U q=rem;q;q&=q-1){
            int x=lo(q),score=pc(near[x]&(b|w))+2*pc(adj[x]&(b|w));
            if(score>best){best=score;v=x;}
        }
        U m=1u<<v;
        if(goal-nb>23-goal-nw)return go(b,w,m,0)||go(b,w,0,m);
        return go(b,w,0,m)||go(b,w,m,0);
    }
    void verify(U mask,int k,bool same){
        assert(pc(mask)==k && bool(mask&port)==same);
        U b=mask|parent;
        for(int v=0;v<23;v++)
            assert(pc(adj[v]&((b&(1u<<v))?b:~b))<=1);
    }
    bool find(int k,bool same){
        goal=k;bool ok=go(0,0,parent|(same?port:0),same?0:port);
        if(ok)verify(witness,k,same);return ok;
    }
};
bool twoCut(const G&g,const vector<E>&es){
    int idx[22][22],p[22],pe[22]{},depth[22]{},q[22]{},tail=1;bool tree[33]{};
    for(int i=0;i<33;i++){auto [a,b]=es[i];idx[a][b]=idx[b][a]=i;}
    fill(p,p+22,-1);p[0]=0;
    for(int i=0;i<tail;i++){int a=q[i];for(int b:g.a[a])if(p[b]<0){
        p[b]=a;depth[b]=depth[a]+1;pe[b]=idx[a][b];tree[pe[b]]=true;q[tail++]=b;
    }}
    assert(tail==22);U col[33]{};int rank=0;
    for(int i=0;i<33;i++)if(!tree[i]){
        U bit=1u<<rank++;col[i]=bit;auto [a,b]=es[i];
        while(a!=b){if(depth[a]<depth[b])swap(a,b);col[pe[a]]|=bit;a=p[a];}
    }
    sort(col,col+33);assert(rank==12&&col[0]!=0);
    return adjacent_find(col,col+33)!=col+33;
}
int main(){
    cout.setf(ios::unitbuf);
    G k4;k4.n=4;for(int i=0;i<4;i++){int j=0;for(int v=0;v<4;v++)if(v!=i)k4.a[i][j++]=v;}
    vector<G> simple{k4},one;long long crosschecks=0;
    for(int n=6;n<=20;n+=2){
        Census ns,nd;
        for(auto&g:simple){
            auto es=edges(g);for(int v=0;v<g.n;v++)ns.add(tri(g,v));
            if(n!=20||!Factors(g,false).even)for(auto e:es)nd.add(dip(g,e));
            if(n<=12){
                Factors f(g,true);
                pairs(g,es,[&](int i,int j){
                    auto x=ins(g,es[i],es[j]);++crosschecks;
                    assert(bool(f.covered[i]&(1ULL<<j))==Factors(x,false).even);ns.add(x);
                });
            }else pairs(g,es,[&](int i,int j){ns.add(ins(g,es[i],es[j]));});
        }
        for(auto&g:one){
            E d{-1,-1};
            for(auto e:edges(g))if(mult(g,e.first,e.second)==2){d=e;break;}
            assert(d.first>=0);
            ns.add(tri(g,d.first));ns.add(tri(g,d.second));
            if(n!=20||!Factors(g,false).even)nd.add(dip(g,d));
        }
        simple=move(ns.gs);one=move(nd.gs);
        cout<<"order "<<n<<" simple "<<simple.size()<<" one-digon"
            <<(n==20?" (noncolorable only) ":" ")<<one.size()<<endl;
    }
    assert(simple.size()==497818);
    Census bad;long long parentBad=0,pairsN=0,pairsBad=0;
    for(auto&g:one){
        for(auto [a,b]:edges(g))if(mult(g,a,b)==2){
            bad.add(tri(g,a));bad.add(tri(g,b));break;
        }
    }
    for(auto&g:simple){
        Factors f(g,true);
        if(!f.even){++parentBad;for(int v=0;v<20;v++)bad.add(tri(g,v));}
        pairs(g,f.es,[&](int i,int j){
            ++pairsN;if(!(f.covered[i]&(1ULL<<j))){++pairsBad;bad.add(ins(g,f.es[i],f.es[j]));}
        });
    }
    assert(parentBad==1388);
    cout<<"small direct factor comparisons "<<crosschecks<<"; order-20 noncolorable simple "
        <<parentBad<<"; eligible pair insertions "<<pairsN<<"; noncolorable insertions "
        <<pairsBad<<"; distinct remaining order-22 kernels "<<bad.gs.size()<<endl;
    long long graphs[2]{},states[2][4]{},raw[2][4]{},reversals=0;
    bool example=false;
    for(auto&g:bad.gs){
        Factors f(g,false);assert(!f.even);auto&es=f.es;assert(es.size()==33);
        int cut=twoCut(g,es);++graphs[cut];
        H h[22];signature(g,h);Iso aut(g,g,h,h);U all=(1u<<22)-1;
        int idx[22][22];H orbit[33]{};
        for(int i=0;i<33;i++){
            auto [a,b]=es[i];assert(a<b&&mult(g,a,b)==1);idx[a][b]=idx[b][a]=i;
        }
        auto record=[&](int*p){
            for(int i=0;i<33;i++){auto [a,b]=es[i];orbit[i]|=1ULL<<idx[p[a]][p[b]];}
            return false;
        };
        aut.go(all,all,record);
        H seen=0;
        for(int i=0;i<33;i++)if(!(seen&(1ULL<<i))){
            assert((orbit[i]&(1ULL<<i))&&!(orbit[i]&seen));seen|=orbit[i];
            Arm a(es,i);bool o=a.find(11,false);U om=a.witness;
            bool s=a.find(11,true);U sm=a.witness;
            if(s){a.verify(Arm::arm^sm,12,false);++reversals;}
            int state=o+2*s;++states[cut][state];raw[cut][state]+=__builtin_popcountll(orbit[i]);
            if(!example&&o&&s){
                cout<<"EXAMPLE edge "<<es[i].first<<" "<<es[i].second<<" black masks "
                    <<om<<" "<<sm<<" kernel";
                for(auto [u,v]:es)cout<<" "<<u<<":"<<v;cout<<endl;example=true;
            }
            if(!state){
                U O=0,S=0;for(int k=0;k<=23;k++){
                    if(a.find(k,false))O|=1u<<k;if(a.find(k,true))S|=1u<<k;
                }
                cout<<"MISS "<<es[i].first<<" "<<es[i].second<<" "<<O<<" "<<S;
                for(auto [u,v]:es)cout<<" "<<u<<":"<<v;cout<<endl;
            }
        }
        assert(seen==(1ULL<<33)-1);
    }
    for(int c=0;c<2;c++){
        cout<<"two-cut="<<c<<" kernels="<<graphs[c]<<" orbit_counts(neither,O,S,both)=";
        for(auto a:states[c])cout<<" "<<a;
        cout<<" all_edge_counts=";long long n=0;for(auto a:raw[c]){cout<<" "<<a;n+=a;}
        assert(n==33*graphs[c]);cout<<endl;
    }
    cout<<"Reversed S witnesses independently checked for O(+1): "<<reversals<<endl;
}
'''
t = time.monotonic()
misses = []
with TemporaryDirectory(prefix="cubic22_") as tmp:
    path = Path(tmp)
    (path/"run.cpp").write_text(src)
    subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", "run.cpp", "-o", "run"],
                   cwd=path, check=True)
    with subprocess.Popen(["./run"], cwd=path, stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            print(line.rstrip(), flush=True)
            if line.startswith("MISS "):
                misses.append(line.split()[1:])
        assert proc.wait() == 0

def cap_L():
    a = nx.complete_bipartite_graph(3, 3)
    a.remove_edge(0, 3)
    a.add_edges_from([(0, 6), (3, 6)])
    return a, 6

def join(arms):
    g = nx.Graph()
    p = sum(len(a) for a, _ in arms)
    g.add_node(p)
    offset = 0
    for a, port in arms:
        g.add_edges_from((offset+u, offset+v) for u, v in a.edges())
        g.add_edge(p, offset+port)
        offset += len(a)
    return g, p

L = cap_L()
R = join([L, L])

def cap_states(ap):
    a, p = ap
    out = set()
    for b in range(1 << len(a)):
        color = lambda v: (b >> v) & 1
        if all(sum(color(u) == color(v) for u in a[v]) + (v == p and color(p)) <= 1
               for v in a):
            out.add((2*b.bit_count()-len(a), color(p)))
    return tuple(sorted(out))

profiles = {cap_states(L): L, cap_states(R): R}
assert set(profiles) == {((-1, 0),), ((-1, 1), (1, 0))}
for x, y, O, S, *ed in misses:
    g = nx.Graph(tuple(map(int, e.split(":"))) for e in ed)
    x, y, O, S = map(int, (x, y, O, S))
    g.remove_edge(x, y)
    g.add_edges_from([(x, 22), (y, 22)])
    states = tuple((2*k-23, s) for k in range(24) for s, m in enumerate((O, S))
                   if (m >> k) & 1)
    profiles.setdefault(states, (g, 22))

tested = survivors = 0
for triple in combinations_with_replacement(profiles, 3):
    tested += 1
    if any(sum(s for d, s in choices) <= 1 and sum(d for d, s in choices) in (-3, -1, 1)
           for choices in product(*triple)):
        continue
    g, hub = join([profiles[p] for p in triple])
    n = len(g)
    assert nx.is_connected(g) and not nx.number_of_selfloops(g)
    assert all(len(g[v]) == 3 for v in g) and 2*g.number_of_edges() == 3*n
    clauses = []
    for v in g:
        for a, b in combinations(g[v], 2):
            c = [a+1, v+1, b+1]
            clauses.extend([c, [-z for z in c]])
    xs = list(range(1, n+1))
    low = CardEnc.atleast(xs, bound=n//2-1, top_id=n)
    high = CardEnc.atmost(xs, bound=n//2+1, top_id=low.nv)
    with Solver(name="g3", bootstrap_with=clauses+low.clauses+high.clauses) as sat:
        assert not sat.solve(), "Hub-state survivor admits a quasi-bisection"
    survivors += 1
    print("INDEPENDENTLY UNSAT", n, "vertices; edges", sorted(tuple(sorted(e)) for e in g.edges()))
print("Double-miss arm orbits:", len(misses), "exact profiles including caps:", len(profiles),
      "triples:", tested, "survivors:", survivors, "seconds:", round(time.monotonic()-t, 2))
```
