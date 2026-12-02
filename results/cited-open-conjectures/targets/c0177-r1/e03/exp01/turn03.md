```python
import itertools
import subprocess
import tempfile
from collections import Counter, deque
from pathlib import Path
import networkx as nx

# Close the diameter-three cubic search at both ends: include the smaller
# even orders and test the Moore bound 22 directly, without a nonexistence theorem.
source = r'''
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=unsigned;
using V=array<U,22>;
U bit(int i){return 1u<<i;}
int idx(U x){return __builtin_ctz(x);}
int pop(U x){return __builtin_popcount(x);}
int n;
U full;
V adj{}, permitted{};
long long trees, completions, small_diam, classes;
struct Rep{V edges, sig;};
map<vector<U>,vector<Rep>> pools;
void toggle(int u,int v){adj[u]^=bit(v);adj[v]^=bit(u);}

bool iso(const Rep& r,U left,V dom){
    if(!left)return true;
    int u=-1,best=23;
    for(U m=left;m;m&=m-1){
        int i=idx(m),k=pop(dom[i]);
        if(!k)return false;
        if(k<best){best=k;u=i;}
    }
    left^=bit(u);
    for(U m=dom[u];m;m&=m-1){
        int j=idx(m);V next=dom;
        for(U t=left;t;t&=t-1){
            int i=idx(t);
            next[i]&=~bit(j);
            next[i]&=(adj[u]&bit(i))?r.edges[j]:~r.edges[j];
        }
        if(iso(r,left,next))return true;
    }
    return false;
}
void accept(){
    ++completions;
    V local{},sig{};
    for(int u=n-1;u>=0;--u){
        U near=adj[u]|bit(u),two=near;
        int tri=0;
        for(U m=adj[u];m;m&=m-1){
            U nb=adj[idx(m)];two|=nb;tri+=pop(nb&adj[u]);
        }
        U three=two;
        for(U m=two&~near;m;m&=m-1)three|=adj[idx(m)];
        if(three!=full)return;
        local[u]=4*pop(two)+tri/2;
    }
    ++small_diam;
    for(int i=0;i<n;++i){
        array<U,3> s{};int k=0;
        for(U t=adj[i];t;t&=t-1)s[k++]=local[idx(t)];
        sort(s.begin(),s.end());
        sig[i]=((local[i]*64+s[0])*64+s[1])*64+s[2];
    }
    vector<U> key(sig.begin(),sig.begin()+n);
    sort(key.begin(),key.end());
    auto& p=pools[key];
    for(auto& r:p){
        V d{};
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)
            if(sig[i]==r.sig[j])d[i]|=bit(j);
        if(iso(r,full,d))return;
    }
    p.push_back({adj,sig});++classes;
    cout<<"G";for(int u=0;u<n;++u)cout<<" "<<adj[u];cout<<"\n";
}
void fill(U live,U two){
    if(!live){accept();return;}
    int u=idx(live);U b=bit(u);
    live^=b;bool pair_needed=two&b;two&=~b;
    U choices=permitted[u]&live&~adj[u];
    while(choices){
        U x=choices&-choices;choices^=x;
        int v=idx(x);toggle(u,v);
        U l=live&~(x&~two),t=two&~x;
        if(!pair_needed)fill(l,t);
        else for(U m=choices;m;m&=m-1){
            U y=m&-m;int w=idx(y);toggle(u,w);
            fill(l&~(y&~t),t&~y);
            toggle(u,w);
        }
        toggle(u,v);
    }
}
int main(int argc,char**argv){
    n=atoi(argv[1]);full=bit(n)-1;
    vector<vector<int>> branch(1);
    for(int a=0;a<=2;++a){
        branch.push_back({a});
        for(int b=a;b<=2;++b)branch.push_back({a,b});
    }
    int B=branch.size();
    for(int i=0;i<B;++i)for(int j=i;j<B;++j)for(int k=j;k<B;++k){
        array<int,3> types={i,j,k};int count=4;
        for(int t:types)for(int h:branch[t])count+=1+h;
        if(count!=n)continue;
        ++trees;adj={};permitted={};
        array<int,22> depth{};int next=4;
        vector<pair<int,int>> layer2;
        for(int a=0;a<3;++a){
            toggle(0,a+1);depth[a+1]=1;
            for(int h:branch[types[a]]){
                toggle(a+1,next);depth[next]=2;layer2.emplace_back(next++,h);
            }
        }
        for(auto [v,h]:layer2)while(h--){toggle(v,next);depth[next++]=3;}
        U live=0,two=0;
        for(int u=0;u<n;++u){
            int d=pop(adj[u]);if(d<3)live|=bit(u);if(d==1)two|=bit(u);
            for(int v=u+1;v<n;++v)
                if(abs(depth[u]-depth[v])<=1)permitted[u]|=bit(v);
        }
        fill(live,two);
    }
    cout<<"S "<<trees<<" "<<completions<<" "<<small_diam<<" "<<classes<<"\n";
}
'''

def odd(G, deleted):
    side, parent = {}, {}
    for root in G:
        if root in deleted or root in side:
            continue
        side[root], parent[root] = 0, None
        q = deque([root])
        while q:
            u = q.popleft()
            for v in G[u]:
                if v in deleted:
                    continue
                if v not in side:
                    side[v], parent[v] = side[u] ^ 1, u
                    q.append(v)
                elif side[v] == side[u]:
                    a, b = [u], [v]
                    while a[-1] != b[-1]:
                        a.append(parent[a[-1]])
                        b.append(parent[b[-1]])
                    Z = a + b[-2::-1]
                    assert len(Z) >= 3 and len(Z) % 2 and len(set(Z)) == len(Z)
                    assert not deleted.intersection(Z)
                    assert all(G.has_edge(Z[i-1], x) for i,x in enumerate(Z))
                    return Z
    return None

def analyze(G, dist):
    n = len(G)
    V = set(G)
    # Independent of the earlier clique enumerator: generate all subsets up
    # to the disjoint-closed-neighbourhood bound, then test maximality.
    near = {v: {u for u in G if dist[v][u] <= 2} for v in G}
    maximal = []
    for k in range(1, n//4 + 1):
        for c in itertools.combinations(range(n), k):
            if any(v in near[u] for u,v in itertools.combinations(c, 2)):
                continue
            if set.union(*(near[u] for u in c)) == V:
                maximal.append(set(c))
    optional, repairs, first, cert = False, set(), None, []
    for C in maximal:
        Z = odd(G, C)
        if Z is None:
            optional, first = True, (C, None)
            continue
        fails, works = {}, set()
        for z in Z:
            Y = odd(G, C | {z})
            if Y is None:
                works.add(z)
                if first is None:
                    first = (C,z)
            else:
                fails[z] = Y
        repairs.update(works)
        cert.append((sorted(C), Z, fails))
        # Cross-check the cycle restriction against all single deletions.
        assert works == {z for z in V-C if nx.is_bipartite(G.subgraph(V-C-{z}))}
    g6 = nx.to_graph6_bytes(G, header=False).decode().strip()
    if first is None:
        assert len(cert) == len(maximal) and all(set(Z)==set(f) for _,Z,f in cert)
        return 0, len(maximal), (g6, cert)
    C, z = first
    ab = nx.bipartite.color(G.subgraph(V-C-{z}))
    col = [2 if v in C else 3 if v == z else ab[v] for v in range(n)]
    assert all(col[u] != col[v] or dist[u][v] > (1,1,2,3)[col[u]]
               for u,v in itertools.combinations(range(n),2))
    return ("optional" if optional else len(repairs)), len(maximal), (
        g6, "".join("AB23"[i] for i in col), sorted(V-repairs) if not optional else None)

with tempfile.TemporaryDirectory() as td:
    path, exe = Path(td)/"graphs.cpp", Path(td)/"graphs"
    path.write_text(source)
    subprocess.run(["g++","-O3","-std=c++17",str(path),"-o",str(exe)],check=True)
    for n in range(4,23,2):
        lines = subprocess.check_output([str(exe),str(n)],text=True).splitlines()
        tag, shapes, completions, passed, reps = lines.pop().split()
        assert tag == "S" and len(lines) == int(reps)
        hist, lower, examples = Counter(), Counter(), {}
        maxcount = 0
        for line in lines:
            tag, *bits = line.split()
            assert tag == "G"
            adj = list(map(int,bits))
            G = nx.Graph()
            G.add_nodes_from(range(n))
            G.add_edges_from((u,v) for u in G for v in range(u) if (adj[u]>>v)&1)
            assert all(G.degree(u)==3 and adj[u]==sum(1<<v for v in G[u]) for u in G)
            dist = dict(nx.all_pairs_shortest_path_length(G))
            assert all(len(d)==n for d in dist.values())
            diam = max(max(d.values()) for d in dist.values())
            assert diam <= 3
            if diam != 3:
                lower[diam] += 1
                if n == 10:
                    assert nx.is_isomorphic(G, nx.petersen_graph())
                    key, m, _ = analyze(G, dist)
                    assert key == 0 and m == 10
                continue
            key, m, obj = analyze(G, dist)
            hist[key] += 1
            maxcount += m
            examples.setdefault(key,obj)
            if key == 0:
                print("HIT graph6 and complete certificate", obj, flush=True)
        print("n",n,"shapes/completions/passed/classes",(shapes,completions,passed,reps),
              "diam<3",dict(lower),"diam=3",sum(hist.values()),"maximal C",maxcount,
              "D histogram",dict(hist),flush=True)
        forced = [k for k in hist if isinstance(k,int) and k>0]
        if forced:
            print("minimum feasible D vertices", min(forced),
                  "(graph6, colouring, impossible D vertices)",examples[min(forced)],flush=True)
```
