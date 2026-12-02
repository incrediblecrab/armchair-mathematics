```python
import collections
import functools
import itertools
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Solver

start = time.monotonic()
expected = {40:40, 42:45, 44:89, 46:116, 48:199, 50:271, 52:437}

# Wind dual vertices with prescribed degrees. Peel saturated boundary
# vertices anywhere on the rim, not just at its oldest end.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <string>
#include <unordered_set>
using namespace std;
using U=uint32_t;
using H=uint64_t;
struct State {
    int n=3,r=3,f=1,p=0;
    int rim[32]{0,1,2},deg[32]{},target[32]{};
    U adj[32]{};
    array<int,3> fs[54]{{0,1,2}};
    void edge(int a,int b){
        assert(!(adj[a]&(U(1)<<b)));
        adj[a]|=U(1)<<b;adj[b]|=U(1)<<a;deg[a]++;deg[b]++;
    }
};
unordered_set<string> seen;
H mix(H a){a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);}
void record(const State& s){
    if(s.n<22)return;
    assert(s.f==2*s.n-4 && s.p==12);
    int cw[32][32],ccw[32][32];
    for(int i=0;i<s.f;i++)for(int j=0;j<3;j++){
        auto t=s.fs[i];int a=t[j],b=t[(j+1)%3],c=t[(j+2)%3];
        cw[a][b]=c;ccw[a][c]=b;
    }
    H h[32],z[32];
    for(int i=0;i<s.n;i++)h[i]=s.deg[i];
    for(int it=0;it<3;it++){
        for(int i=0;i<s.n;i++)z[i]=mix(h[i]);
        for(int i=0;i<s.n;i++){
            H v=37*z[i];
            for(U k=s.adj[i];k;k&=k-1)v+=z[__builtin_ctz(k)];
            h[i]=v;
        }
    }
    H lo=*min_element(h,h+s.n);
    string best;
    for(int root=0;root<s.n;root++)if(h[root]==lo){
        H vl=~H(0);
        for(U k=s.adj[root];k;k&=k-1)vl=min(vl,h[__builtin_ctz(k)]);
        for(U k=s.adj[root];k;k&=k-1){
            int w=__builtin_ctz(k);if(h[w]!=vl)continue;
            for(int sign=0;sign<2;sign++){
                int ids[32],q[32],p[32],num=1;
                fill(ids,ids+s.n,-1);q[0]=root;ids[root]=0;p[root]=w;
                string code;code.reserve(7*s.n);
                for(int j=0;j<num;j++){
                    int a=q[j],b=p[a];code.push_back(char(s.deg[a]));
                    for(int t=0;t<s.deg[a];t++){
                        if(ids[b]<0){q[num]=b;ids[b]=num++;p[b]=a;}
                        code.push_back(char(ids[b]));b=sign?ccw[a][b]:cw[a][b];
                    }
                }
                assert(num==s.n);
                if(best.empty()||code<best)best=code;
            }
        }
    }
    if(seen.insert(best).second){
        for(int i=0;i<s.f;i++)printf("%d %d %d ",s.fs[i][0],s.fs[i][1],s.fs[i][2]);
        puts("");
    }
}
void grow(State s){
    for(;;){
        int j=0;
        while(j<s.r && s.deg[s.rim[j]]<s.target[s.rim[j]])j++;
        if(j==s.r)break;
        int a=s.rim[j],b=s.rim[(j+1)%s.r],c=s.rim[(j+s.r-1)%s.r];
        assert(s.deg[a]==s.target[a]);
        if(s.r==3){
            if(s.deg[b]==s.target[b] && s.deg[c]==s.target[c]){
                s.fs[s.f++]={a,c,b};record(s);
            }
            return;
        }
        if(s.deg[b]>=s.target[b] || s.deg[c]>=s.target[c] || (s.adj[b]&(U(1)<<c)))return;
        s.edge(b,c);s.fs[s.f++]={a,c,b};
        for(int t=j+1;t<s.r;t++)s.rim[t-1]=s.rim[t];
        s.r--;
    }
    if(s.n==28)return;
    int a=s.rim[0],c=s.rim[s.r-1],v=s.n++;
    s.edge(a,v);s.edge(c,v);s.fs[s.f++]={a,c,v};s.rim[s.r++]=v;
    for(int target:{5,6}){
        s.target[v]=target;s.p+=(target==5);
        if(s.p<=12 && s.n-s.p<=16)grow(s);
        s.p-=(target==5);
    }
}
int main(){
    State s;s.edge(0,1);s.edge(1,2);s.edge(2,0);
    for(int a:{5,6})for(int b:{5,6})for(int c:{5,6}){
        s.target[0]=a;s.target[1]=b;s.target[2]=c;s.p=(a==5)+(b==5)+(c==5);grow(s);
    }
}
'''
with tempfile.TemporaryDirectory(prefix="winding-") as tmp:
    exe = str(Path(tmp)/"wind")
    subprocess.run([shutil.which("c++"),"-O3","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    res = subprocess.run([exe],text=True,capture_output=True,check=True,timeout=155)
cat = []
for line in res.stdout.splitlines():
    it = iter(map(int,line.split()))
    cat.append(tuple(zip(it,it,it)))
counts = collections.Counter(map(len,cat))
print("canonical counts:",sorted(counts.items()),"census match:",counts==expected,
      "generation seconds:",round(time.monotonic()-start,1),flush=True)

def unpack(t):
    n=len(t)
    g=nx.empty_graph(n)
    dual=nx.empty_graph(n//2+2)
    around=[[] for _ in dual]
    sides=collections.defaultdict(list)
    for v,tri in enumerate(t):
        assert len(set(tri))==3
        for a in tri:around[a].append(v)
        for a,b in itertools.combinations(sorted(tri),2):sides[a,b].append(v)
    for (a,b),vs in sides.items():
        assert len(vs)==2
        dual.add_edge(a,b)
        g.add_edge(*vs)
    assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
    assert sorted(map(len,around))==[5]*12+[6]*(len(around)-12)
    return g,dual,around,sides

def rank(t):
    g,h,around,sides=unpack(t)
    p=[v for v in h if len(around[v])==5]
    ds=[nx.single_source_shortest_path_length(h,v) for v in p]
    @functools.lru_cache(None)
    def f(mask):
        if not mask:return 0
        li=mask&-mask
        rest=mask^li
        return min(ds[li.bit_length()-1][p[j]]+f(rest^(1<<j))
                   for j in range(12) if rest&(1<<j))
    return f(4095),tuple(sorted(map(len,nx.connected_components(h.subgraph(p)))))

def solve(t):
    n=len(t)
    g,h,around,sides=unpack(t)
    ds=dict(nx.all_pairs_shortest_path_length(g))
    C=list(range(1,n+1))
    D=list(range(n+1,2*n+1))
    base=[[-C[v],-D[v]] for v in g]
    for v,w in itertools.combinations(g,2):
        if ds[v][w]<=2:base.append([-C[v],-C[w]])
        if ds[v][w]<=3:base.append([-D[v],-D[w]])
    for face in around:
        if len(face)==5:base.append([x for v in face for x in (C[v],D[v])])
    parity=[]
    bd=[[] for f in around]
    for z,((a,b),(v,w)) in enumerate(sides.items(),2*n+1):
        bd[a].append(z);bd[b].append(z)
        parity.append([-z,C[v],D[v],C[w],D[w]])
    for bits in bd:
        for i in range(1<<len(bits)):
            if (i.bit_count() ^ len(bits)) & 1:
                parity.append([-x if i&(1<<j) else x for j,x in enumerate(bits)])
    def minimum(full,lb):
        for k in range(lb,n//4+1):
            bound=CardEnc.atmost(lits=D,bound=k,top_id=2*n+len(sides)).clauses
            with Solver(name="g4",bootstrap_with=base+(parity if full else [])+bound) as s:
                if not s.solve():continue
                model=set(s.get_model())
            c={v for v in g if C[v] in model}
            d={v for v in g if D[v] in model}
            assert len(d)==k and not c&d
            assert all(ds[v][w]>i for cl,i in [(c,2),(d,3)]
                       for v,w in itertools.combinations(cl,2))
            assert all((c|d).intersection(f) for f in around if len(f)==5)
            retained=nx.empty_graph(len(around))
            for (a,b),vs in sides.items():
                if (c|d).intersection(vs):retained.add_edge(a,b)
            components=sorted(sum(len(around[a])==5 for a in comp)
                              for comp in nx.connected_components(retained))
            rest=g.subgraph(set(g)-c-d)
            assert all(x%2==0 for x in components)==nx.is_bipartite(rest)
            if not full:return k,(sorted(c),sorted(d),components)
            assert all(sum(x in model for x in bits)%2==len(bits)%2 for bits in bd)
            low=nx.bipartite.color(rest)
            col="".join("2" if v in c else "3" if v in d else "AB"[low[v]] for v in g)
            assert all(col[v]!=col[w] or ds[v][w]>{"A":1,"B":1,"2":2,"3":3}[col[v]]
                       for v,w in itertools.combinations(g,2))
            return k,col
        return None,None
    hit,hw=minimum(False,0)
    full,cw=minimum(True,hit or 0)
    return hit,full,hw,cw

ranked=sorted([(rank(t),t) for t in cat],key=lambda x:-x[0][0])
order=collections.Counter()
score=collections.Counter()
odd=collections.Counter()
profiles=collections.Counter()
target=None
for (s,profile),t in ranked:
    hit,full,hw,cw=solve(t)
    if full is None:
        print("UNRESTRICTED CANDIDATE triangles:",t,flush=True)
        print("primal graph6:",nx.to_graph6_bytes(unpack(t)[0],header=False).decode().strip(),flush=True)
        break
    no=sum(x%2 for x in profile)
    order[len(t),hit,full]+=1
    score[s,hit,full]+=1
    odd[no,hit,full]+=1
    if full>hit:
        profiles[profile,full-hit]+=1
        if no and (target is None or (s,no,-len(t))>target[0]):
            target=((s,no,-len(t)),profile,t,hw,cw)
print("order,hit,parity histogram:",sorted(order.items()))
print("score,hit,parity histogram:",sorted(score.items()))
print("#odd clusters,hit,parity histogram:",sorted(odd.items()))
print("all strict-gap cluster profiles:",sorted(profiles.items()))
if target:
    key,prof,t,hw,cw=target
    g,_,around,_=unpack(t)
    # A short independently repeatable exhaustive check of D=empty:
    # bipartiteness is monotone under enlarging C, so maximal C suffice.
    ds=dict(nx.all_pairs_shortest_path_length(g))
    compat=nx.empty_graph(len(g))
    compat.add_edges_from((v,w) for v,w in itertools.combinations(g,2) if ds[v][w]>2)
    maximal=hitting=passing=0
    for cl in nx.find_cliques(compat):
        maximal+=1
        c=set(cl)
        if all(c.intersection(f) for f in around if len(f)==5):
            hitting+=1
            passing+=nx.is_bipartite(g.subgraph(set(g)-c))
    print("odd-cluster strict-gap example: n,score,profile:",len(t),key[0],prof)
    print("triangles numbered by list index:",t)
    print("primal graph6:",nx.to_graph6_bytes(g,header=False).decode().strip())
    print("hit witness (C,D,component pentagon counts), full colouring:",hw,cw)
    print("independent D=empty audit (maximal C, pentagon-hitting, bipartizing):",
          (maximal,hitting,passing))

# Explicit (5,0) tubes: dual poles 0 and 5*t+1, with t pentagonal rings.
def tube(t):
    def r(j,i):return 1+5*j+(i%5)
    tris=[(0,r(0,i),r(0,i+1)) for i in range(5)]
    for j in range(t-1):
        for i in range(5):
            tris.extend([(r(j,i),r(j,i+1),r(j+1,i)),
                         (r(j,i+1),r(j+1,i),r(j+1,i+1))])
    tris.extend([(5*t+1,r(t-1,i),r(t-1,i+1)) for i in range(5)])
    return tuple(tris)
for length in (4,5):
    t=tube(length)
    g,h,around,sides=unpack(t)
    # If the central pentagon is D-free, an x of C must be on it. Its
    # other radius-two vertices trace a 9-cycle and cannot belong to C.
    caps=[]
    for pole in (0,5*length+1):
        cap=set().union(*(set(around[a]) for a in [pole,*h[pole]]))
        assert len(cap)==15
        caps.append(cap)
        for x in around[pole]:
            shell=set(nx.single_source_shortest_path_length(g,x,cutoff=2))-{x}
            sub=g.subgraph(shell)
            assert shell<=cap and len(shell)==9 and nx.is_connected(sub) and all(d==2 for _,d in sub.degree())
    assert not caps[0]&caps[1]
    print("explicit tube: rings, (score,profile), (hit,parity,hit witness,colouring):",
          length,rank(t),solve(t))
print("total tested from catalogue:",sum(order.values()),"seconds:",round(time.monotonic()-start,1))
```
