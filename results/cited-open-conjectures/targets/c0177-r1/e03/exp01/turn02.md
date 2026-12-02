```python
import os, subprocess, tempfile, time
from collections import Counter, deque
from pathlib import Path
import networkx as nx

# Every diameter-three cubic graph has a BFS tree of depth three. Its root
# has three children, and each other vertex has at most two children.
# Enumerate unordered tree shapes, then every simple cubic completion whose
# added edges do not skip a BFS layer. No external graph catalogue is needed.
src = r'''
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using M=unsigned;
using A=array<M,22>;
using I=array<int,22>;
int n;
M allv;
A adj{},allowed{};
I level{};
long long shapes=0,leaves=0,passed=0,unique_count=0;
M bit(int i){return 1u<<i;}
int ix(M b){return __builtin_ctz(b);}
int pc(M b){return __builtin_popcount(b);}
void edge(int i,int j){adj[i]^=bit(j);adj[j]^=bit(i);}
struct Rep{A adj; I sig;};
map<vector<int>,vector<Rep>> buckets;

bool match(const Rep& r,A& dom,M rest,M freev){
    if(!rest)return true;
    int u=-1,best=100; M cand=0;
    for(M m=rest;m;m&=m-1){
        int i=ix(m); M opts=dom[i]&freev; int k=pc(opts);
        if(!k)return false;
        if(k<best){best=k;u=i;cand=opts;}
    }
    rest^=bit(u);
    M near=adj[u]&rest;
    while(cand){
        M b=cand&-cand; cand^=b;
        M save[3]; int k=0;
        for(M m=near;m;m&=m-1){int i=ix(m);save[k++]=dom[i];dom[i]&=r.adj[ix(b)];}
        if(match(r,dom,rest,freev^b))return true;
        k=0; for(M m=near;m;m&=m-1)dom[ix(m)]=save[k++];
    }
    return false;
}
void complete(){
    ++leaves;
    I local{},sig{};
    for(int u=n-1;u>=0;--u){
        M one=adj[u],two=one|bit(u); int triangles_twice=0;
        for(M m=one;m;m&=m-1){
            M nb=adj[ix(m)];
            two|=nb;triangles_twice+=pc(nb&one);
        }
        M three=two;
        for(M m=two&~(one|bit(u));m;m&=m-1)three|=adj[ix(m)];
        if(three!=allv)return;
        local[u]=4*pc(two)+triangles_twice/2;
    }
    ++passed;
    for(int u=0;u<n;++u){
        int a[3],k=0;
        for(M m=adj[u];m;m&=m-1)a[k++]=local[ix(m)];
        sort(a,a+3);
        sig[u]=((local[u]*50+a[0])*50+a[1])*50+a[2];
    }
    vector<int> key(sig.begin(),sig.begin()+n);
    sort(key.begin(),key.end());
    auto& pool=buckets[key];
    for(const Rep& r:pool){
        A dom{};
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)
            if(sig[i]==r.sig[j])dom[i]|=bit(j);
        if(match(r,dom,allv,allv))return;
    }
    pool.push_back({adj,sig});++unique_count;
    cout<<"G";for(int i=0;i<n;++i)cout<<" "<<adj[i];cout<<"\n";
}
void fill_edges(M freev,M twice){
    if(!freev){complete();return;}
    int u=ix(freev); M b=bit(u);
    freev^=b; bool need2=twice&b; twice&=~b;
    M opts=freev&allowed[u]&~adj[u];
    while(opts){
        M x=opts&-opts;opts^=x;
        int j=ix(x);edge(u,j);
        M f=freev&~(x&~twice), t=twice&~x;
        if(!need2)fill_edges(f,t);
        else for(M m=opts;m;m&=m-1){
            M y=m&-m;int k=ix(y);edge(u,k);
            fill_edges(f&~(y&~t),t&~y);
            edge(u,k);
        }
        edge(u,j);
    }
}
int main(int argc,char**argv){
    n=atoi(argv[1]);allv=bit(n)-1;
    vector<vector<int>> types(1);
    for(int i=0;i<=2;++i){
        types.push_back({i});
        for(int j=i;j<=2;++j)types.push_back({i,j});
    }
    for(int a=0;a<(int)types.size();++a)
    for(int b=a;b<(int)types.size();++b)
    for(int c=b;c<(int)types.size();++c){
        int abc[]={a,b,c},size=4;
        for(int t:abc)for(int k:types[t])size+=1+k;
        if(size!=n)continue;
        ++shapes;adj={};allowed={};level={};
        int next=4;vector<pair<int,int>> grands;
        for(int i=0;i<3;++i){
            edge(0,i+1);level[i+1]=1;
            for(int k:types[abc[i]]){
                edge(i+1,next);level[next]=2;grands.push_back({next++,k});
            }
        }
        for(auto g:grands)for(int j=0;j<g.second;++j){
            edge(g.first,next);level[next++]=3;
        }
        M freev=0,twice=0;
        for(int i=0;i<n;++i){
            int d=pc(adj[i]);if(d<3)freev|=bit(i);if(d==1)twice|=bit(i);
            for(int j=i+1;j<n;++j)if(abs(level[i]-level[j])<=1)allowed[i]|=bit(j);
        }
        fill_edges(freev,twice);
    }
    cout<<"S "<<shapes<<" "<<leaves<<" "<<passed<<" "<<unique_count<<"\n";
}
'''

def odd(G, removed):
    side, parent = {}, {}
    for root in G:
        if root in removed or root in side:
            continue
        q = deque([root])
        side[root], parent[root] = 0, None
        while q:
            u = q.popleft()
            for v in G[u]:
                if v in removed:
                    continue
                if v not in side:
                    side[v], parent[v] = side[u] ^ 1, u
                    q.append(v)
                elif side[v] == side[u]:
                    a, b = [u], [v]
                    while a[-1] != b[-1]:
                        a.append(parent[a[-1]])
                        b.append(parent[b[-1]])
                    z = a + list(reversed(b[:-1]))
                    assert len(z) >= 3 and len(z) % 2 and len(z) == len(set(z))
                    assert all(G.has_edge(z[i-1], x) for i, x in enumerate(z))
                    return z
    return None

def analyze(G):
    n = len(G)
    d = dict(nx.all_pairs_shortest_path_length(G))
    assert all(len(row) == n and max(row.values()) <= 3 for row in d.values())
    F = nx.Graph()
    F.add_nodes_from(G)
    F.add_edges_from((u,v) for u in G for v in G if u < v and d[u][v] > 2)
    optional, repairs, cert, witnesses, m = False, set(), [], [], 0
    for clique in nx.find_cliques(F):
        C = set(clique)
        m += 1
        Z = odd(G, C)
        if Z is None:
            optional = True
            witnesses.append((C, None))
            continue
        fails = {}
        for z in Z:
            Y = odd(G, C | {z})
            if Y is None:
                repairs.add(z)
                witnesses.append((C, z))
            else:
                fails[z] = Y
        cert.append((sorted(C), Z, fails))
    g6 = nx.to_graph6_bytes(G, header=False).decode().strip()
    if not witnesses:
        return None, m, (g6, cert)
    C, z = next(((C,z) for C,z in witnesses if z is None), witnesses[0])
    ab = nx.bipartite.color(G.subgraph(set(G) - C - {z}))
    col = [2 if v in C else 3 if v == z else ab[v] for v in range(n)]
    assert all(col[u] != col[v] or d[u][v] > (1,1,2,3)[col[u]]
               for u in range(n) for v in range(u))
    return ("optional" if optional else len(repairs)), m, (g6, "".join("AB23"[i] for i in col))

pkey, pm, _ = analyze(nx.petersen_graph())
assert pkey is None and pm == 10
with tempfile.TemporaryDirectory() as td:
    f, exe = Path(td)/"tree.cpp", Path(td)/"tree"
    f.write_text(src)
    subprocess.run(["g++", "-O3", "-std=c++17", str(f), "-o", str(exe)], check=True)
    for n in (16,18,20):
        start = time.monotonic()
        hist, examples, mtotal, seen = Counter(), {}, 0, 0
        with subprocess.Popen([str(exe), str(n)], stdout=subprocess.PIPE, text=True) as proc:
            for line in proc.stdout:
                tag, *nums = line.split()
                if tag == "S":
                    shapes, leaves, passed, reps = map(int, nums)
                    assert seen == reps
                    print("n", n, "BFS shapes", shapes, "cubic completions", leaves,
                          "diameter-three completions", passed, "isomorphism classes", reps,
                          "maximal C tested", mtotal, "D histogram", dict(hist),
                          "seconds", round(time.monotonic()-start,1), flush=True)
                    forced = [k for k in hist if isinstance(k,int)]
                    if forced:
                        print("fewest feasible D vertices", min(forced), "example", examples[min(forced)], flush=True)
                    elif seen:
                        print("example", examples["optional"], flush=True)
                    continue
                assert tag == "G"
                masks = list(map(int,nums))
                G = nx.Graph()
                G.add_nodes_from(range(n))
                G.add_edges_from((i,j) for i in range(n) for j in range(i) if masks[i] >> j & 1)
                assert [sum(1 << v for v in G[u]) for u in G] == masks
                assert all(G.degree(v) == 3 for v in G) and nx.diameter(G) == 3
                key, m, obj = analyze(G)
                seen += 1
                mtotal += m
                hist[key] += 1
                examples.setdefault(key,obj)
                if key is None:
                    print("HIT graph6 and complete odd-cycle certificate", obj, flush=True)
            assert proc.wait() == 0
```
