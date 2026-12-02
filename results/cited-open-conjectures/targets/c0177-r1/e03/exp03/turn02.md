```python
import collections
import functools
import itertools
import json
import pathlib
import shutil
import subprocess
import tempfile
import time

import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Solver

start = time.monotonic()
work = pathlib.Path(tempfile.mkdtemp(prefix="fullerene-closure-"))
print("work:", work, flush=True)
expected = {40:40, 42:45, 44:89, 46:116, 48:199, 50:271, 52:437}

# Allow hexagon starts as well as pentagon starts. Then close the catalogue
# under every degree-preserving diagonal flip of a dual triangulation.
source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using Tri=array<int,3>;
using Mesh=vector<Tri>;
using U=uint32_t;
using H=uint64_t;
struct Map {
    U nb[30]{};
    int d[30]{},cw[30][30],ccw[30][30],idx[30][30];
    Map(const Mesh& fs){
        for(int i=0;i<(int)fs.size();i++)for(int j=0;j<3;j++){
            int a=fs[i][j],b=fs[i][(j+1)%3],c=fs[i][(j+2)%3];
            ++d[a];nb[a]|=U(1)<<b;cw[a][b]=c;ccw[a][c]=b;idx[a][b]=i;
        }
    }
};
H mix(H a){a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);}
string canon(const Map& m,int n){
    H h[30],z[30];
    for(int i=0;i<n;++i)h[i]=m.d[i];
    for(int it=0;it<3;++it){
        for(int i=0;i<n;++i)z[i]=mix(h[i]);
        for(int i=0;i<n;++i){
            H s=z[i]*37;
            for(U k=m.nb[i];k;k&=k-1)s+=z[__builtin_ctz(k)];
            h[i]=s;
        }
    }
    H lo=*min_element(h,h+n);
    string best;
    for(int r=0;r<n;r++)if(h[r]==lo){
        H vl=~H(0);
        for(U k=m.nb[r];k;k&=k-1)vl=min(vl,h[__builtin_ctz(k)]);
        for(U k=m.nb[r];k;k&=k-1){
            int w=__builtin_ctz(k);
            if(h[w]!=vl)continue;
            for(int sign=0;sign<2;sign++){
                int id[30],q[30],p[30],size=1;
                fill(id,id+n,-1);q[0]=r;id[r]=0;p[r]=w;
                string s;s.reserve(7*n);
                for(int j=0;j<size;j++){
                    int a=q[j],b=p[a];s.push_back(char(m.d[a]));
                    for(int t=0;t<m.d[a];t++){
                        if(id[b]<0){q[size]=b;id[b]=size++;p[b]=a;}
                        s.push_back(char(id[b]));b=sign?m.ccw[a][b]:m.cw[a][b];
                    }
                }
                assert(size==n);
                if(best.empty()||s<best)best=s;
            }
        }
    }
    return best;
}
unordered_set<string> seen;
vector<Mesh> catalog;
vector<int> kind;
void record(const Mesh& fs,int type){
    int n=(int)fs.size()/2+2;
    if(n<22)return;
    Map m(fs);
    if(seen.insert(canon(m,n)).second){catalog.push_back(fs);kind.push_back(type);}
}
U adj[30]{};
int d[30]{};
deque<int> rim{0,1,2};
Mesh fs{{0,1,2}};
void add(int a,int b){adj[a]|=U(1)<<b;adj[b]|=U(1)<<a;d[a]++;d[b]++;}
void del(int a,int b){adj[a]^=U(1)<<b;adj[b]^=U(1)<<a;d[a]--;d[b]--;}
void grow(int n,int p,int h){
    int a=rim.front(),b=rim[1],c=rim.back();
    if(d[a]>=5){
        if(rim.size()==3){
            if(d[b]>=5&&d[c]>=5){fs.push_back({a,c,b});record(fs,0);fs.pop_back();}
        }else if(p+(d[a]==5)<=12&&h+(d[a]==6)<=16&&d[b]<6&&d[c]<6&&!(adj[b]&(U(1)<<c))){
            add(b,c);rim.pop_front();fs.push_back({a,c,b});
            grow(n,p+(d[a]==5),h+(d[a]==6));
            fs.pop_back();rim.push_front(a);del(b,c);
        }
    }
    if(n<28&&d[a]<6&&d[c]<6){
        add(a,n);add(c,n);rim.push_back(n);fs.push_back({a,c,n});
        grow(n+1,p,h);
        fs.pop_back();rim.pop_back();del(c,n);del(a,n);
    }
}
int main(){
    add(0,1);add(1,2);add(2,0);grow(3,0,0);
    for(size_t gi=0;gi<catalog.size();gi++){
        Mesh f=catalog[gi]; Map m(f);
        for(int i=0;i<(int)f.size();i++)for(int t=0;t<3;t++){
            int u=f[i][t],v=f[i][(t+1)%3],a=f[i][(t+2)%3];
            if(u>=v||m.d[u]!=6||m.d[v]!=6||m.d[a]!=5)continue;
            int j=m.idx[v][u],b=m.cw[v][u];
            if(a==b||m.d[b]!=5||(m.nb[a]&(U(1)<<b)))continue;
            Tri old=f[i],other=f[j];f[i]={a,u,b};f[j]={b,v,a};
            record(f,1);f[i]=old;f[j]=other;
        }
    }
    for(size_t i=0;i<catalog.size();i++){
        printf("%d",kind[i]);for(auto t:catalog[i])printf(" %d %d %d",t[0],t[1],t[2]);puts("");
    }
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
exe = str(work/"generate")
subprocess.run([compiler,"-O3","-std=c++17","-x","c++","-","-o",exe],
               input=source,text=True,check=True)
res = subprocess.run([exe],text=True,capture_output=True,check=True,timeout=140)
catalog = []
for row in res.stdout.splitlines():
    it = iter(map(int,row.split()))
    kind = next(it)
    catalog.append((kind,list(zip(it,it,it))))
print("counts (order, spiral, flip-only, census):",
      [(n,*(sum(len(t)==n and typ==k for typ,t in catalog) for k in (0,1)),ct)
       for n,ct in expected.items()],flush=True)

def unpack(t):
    n=len(t)
    dual=nx.Graph()
    g=nx.empty_graph(n)
    around=[[] for _ in range(n//2+2)]
    sides=collections.defaultdict(list)
    for v,tri in enumerate(t):
        assert len(set(tri))==3
        for a in tri:
            around[a].append(v)
        for a,b in itertools.combinations(sorted(tri),2):
            sides[a,b].append(v)
    for (a,b),vv in sides.items():
        assert len(vv)==2
        dual.add_edge(a,b)
        g.add_edge(*vv)
    assert nx.is_connected(g) and all(k==3 for _,k in g.degree())
    assert sorted(map(len,around))==[5]*12+[6]*(len(around)-12)
    return g,dual,around,sides

def rank(t):
    _,dual,around,_=unpack(t)
    pent=[i for i,f in enumerate(around) if len(f)==5]
    dist=[nx.single_source_shortest_path_length(dual,v) for v in pent]
    @functools.lru_cache(None)
    def f(mask):
        if not mask:return 0
        li=mask&-mask
        rest=mask^li
        return min(dist[li.bit_length()-1][pent[j]]+f(rest^(1<<j))
                   for j in range(12) if rest&(1<<j))
    profile=tuple(sorted(map(len,nx.connected_components(dual.subgraph(pent)))))
    return f(4095),profile

def test(t):
    g,dual,around,sides=unpack(t)
    n=len(t)
    C=list(range(1,n+1))
    D=list(range(n+1,2*n+1))
    dist=dict(nx.all_pairs_shortest_path_length(g))
    base=[[-C[v],-D[v]] for v in g]
    for v,w in itertools.combinations(g,2):
        if dist[v][w]<=2:base.append([-C[v],-C[w]])
        if dist[v][w]<=3:base.append([-D[v],-D[w]])
    for face in around:
        if len(face)==5:base.append([x for v in face for x in (C[v],D[v])])
    parity=[]
    boundary=[[] for f in around]
    for x,((a,b),(v,w)) in enumerate(sides.items(),2*n+1):
        boundary[a].append(x)
        boundary[b].append(x)
        parity.append([-x,C[v],D[v],C[w],D[w]])
    for bits in boundary:
        for i in range(1<<len(bits)):
            if (i.bit_count()^len(bits))&1:
                parity.append([-x if i&(1<<j) else x for j,x in enumerate(bits)])
    top=2*n+len(sides)
    def solve(full,lb):
        for k in range(lb,n//4+1):
            bound=CardEnc.atmost(lits=D,bound=k,top_id=top).clauses
            with Solver(name="g4",bootstrap_with=base+(parity if full else [])+bound) as s:
                if not s.solve():continue
                model=set(s.get_model())
            c={v for v in g if C[v] in model}
            d={v for v in g if D[v] in model}
            assert len(d)==k and not c&d
            assert all(dist[v][w]>i for cl,i in [(c,2),(d,3)]
                       for v,w in itertools.combinations(cl,2))
            assert all((c|d).intersection(f) for f in around if len(f)==5)
            retained=nx.empty_graph(len(around))
            for (a,b),vs in sides.items():
                if (c|d).intersection(vs):retained.add_edge(a,b)
            components=sorted(sum(len(around[a])==5 for a in comp)
                              for comp in nx.connected_components(retained))
            rest=g.subgraph(set(g)-c-d)
            assert nx.is_bipartite(rest)==all(x%2==0 for x in components)
            if not full:return k,[sorted(c),sorted(d),components]
            assert all(x%2==0 for x in components)
            low=nx.bipartite.color(rest)
            col="".join("2" if v in c else "3" if v in d else "AB"[low[v]] for v in g)
            assert all(col[v]!=col[w] or dist[v][w]>{"A":1,"B":1,"2":2,"3":3}[col[v]]
                       for v,w in itertools.combinations(g,2))
            return k,col
        return None,None
    hit,hw=solve(False,0)
    full,cw=solve(True,hit or 0)
    return hit,full,hw,cw

ranked=sorted([(rank(t),kind,t) for kind,t in catalog],key=lambda x:-x[0][0])
(work/"catalog.json").write_text(json.dumps(ranked))
rows=[]
hist=collections.Counter()
by_score=collections.Counter()
odd=collections.Counter()
with (work/"results.jsonl").open("w",buffering=1) as out:
    for idx,((score,profile),kind,t) in enumerate(ranked):
        hit,full,hw,cw=test(t)
        row=[idx,len(t),score,profile,kind,hit,full,hw,cw]
        print(json.dumps(row),file=out)
        rows.append(row)
        hist[len(t),hit,full]+=1
        by_score[score,hit,full]+=1
        odd[sum(x%2 for x in profile),hit,full]+=1
        if full is None:
            print("unrestricted UNSAT candidate:",row,"triangles:",t,flush=True)
            print("primal graph6:",nx.to_graph6_bytes(unpack(t)[0],header=False).decode().strip())
            break
print("joint counts (order, hitting min, parity min):",sorted(hist.items()))
print("joint counts (dual pairing, hitting min, parity min):",sorted(by_score.items()))
print("joint counts (#odd pentagon clusters, hitting min, parity min):",sorted(odd.items()))
if rows and all(r[6] is not None for r in rows):
    maxgap=max(r[6]-r[5] for r in rows)
    top=[r for r in rows if r[6]-r[5]==maxgap]
    print("largest gap:",maxgap,"number attaining:",len(top))
    for row in sorted(top,key=lambda r:r[1])[:5]:
        idx=row[0]
        t=ranked[idx][2]
        _,_,around,_=unpack(t)
        print("strongest example:",row,"pentagon indices:",[i for i,f in enumerate(around) if len(f)==5])
        if row[4]!=0:print("flip-only triangles:",t)
print("tested:",len(rows),"census match:",
      collections.Counter(r[1] for r in rows)==expected,"seconds:",round(time.monotonic()-start,1))
```
