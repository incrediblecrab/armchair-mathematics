```python
import json, subprocess, tempfile, time
from pathlib import Path
from collections import Counter
import networkx as nx

# Self-contained: nothing is imported from an earlier run.
start = time.monotonic()
src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
using namespace std;
using M=uint32_t;
int n,dep[22],ord[22];
M adj[22],ball[22],all;
uint64_t states=0,accepted=0,reps=0;
unordered_set<string> seen;
M bit(int i){return M(1)<<i;}
int idx(M b){return __builtin_ctz(b);}
int pc(M b){return __builtin_popcount(b);}
M take(M &s){M b=s&-s;s-=b;return b;}
M expand(M s){
    M t=s;
    while(s) t|=adj[idx(take(s))];
    return t;
}
string code(const int *p){
    string s(1,char(63+n)); int acc=0,k=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){
        acc=2*acc+!!(adj[p?p[j]:j]&bit(p?p[i]:i));
        if(++k==6){s+=char(63+acc);k=acc=0;}
    }
    if(k) s+=char(63+(acc<<(6-k)));
    return s;
}
// Record precisely the BFS-labelled codes of this isomorphism class.
void mark(int i,int k,M known){
    if(k==n){seen.insert(code(ord));return;}
    assert(i<k);
    M a=adj[ord[i]]&~known;
    int x[3],m=0;
    for(M b=a;b;) x[m++]=idx(take(b));
    do{
        for(int j=0;j<m;j++) ord[k+j]=x[j];
        mark(i+1,k+m,known|a);
    }while(next_permutation(x,x+m));
}
void accept(){
    accepted++;
    string s=code(nullptr);
    if(seen.count(s)) return;
    for(int u=0;u<n;u++) assert(expand(expand(expand(bit(u))))==all);
    reps++;
    cout<<s<<'\n';
    for(int r=0;r<n;r++){
        ord[0]=r;
        mark(0,1,bit(r));
    }
    assert(seen.count(s));
}
void visit(int i,int k,M full,M fixed);
void row(int i,int k,M old,int fresh,M full,M fixed){
    if(k+fresh>n || (fresh && dep[i]>=3)) return;
    M added=old|(bit(k+fresh)-bit(k));
    M newly=bit(i)&~full;
    adj[i]|=added;
    for(M b=added;b;){
        M v=take(b);
        adj[idx(v)]|=bit(i);
        if(pc(adj[idx(v)])==3) newly|=v;
    }
    for(int j=k;j<k+fresh;j++) dep[j]=dep[i]+1;
    full|=newly;
    bool ok=true;
    // A saturated vertex has its final closed 1-ball. It must meet
    // every already-final closed 2-ball, equivalently distance <= 3.
    for(M b=newly;b&&ok;){
        M v=take(b),closed=adj[idx(v)]|v;
        for(M t=fixed;t&&ok;) ok=bool(closed&ball[idx(take(t))]);
    }
    for(M b=expand(newly)&full&~fixed;b&&ok;){
        M v=take(b); int u=idx(v);
        if(adj[u]&~full) continue;
        fixed|=v;
        M B=ball[u]=expand(v|adj[u]), C=expand(B);
        if(full&~C){ok=false;break;}
        // B is final. Each vertex not yet reached in 3 steps needs
        // a distinct new edge from an available degree slot in B.
        int need=pc(all&~C);
        for(M t=B&~full;t && need>0;) need-=3-pc(adj[idx(take(t))]);
        ok=need<=0;
    }
    if(ok) visit(i+1,k+fresh,full,fixed);
    for(M b=added;b;) adj[idx(take(b))]^=bit(i);
    adj[i]^=added;
}
void visit(int i,int k,M full,M fixed){
    states++;
    if(i==n){assert(full==all && fixed==all);accept();return;}
    if(i==k || (dep[i]==3 && k<n)) return;
    if(dep[i]==2 && k<n){
        int need=n-k;
        for(int j=i;j<k && dep[j]==2 && need>0;j++) need-=3-pc(adj[j]);
        if(need>0) return;
    }
    int d=3-pc(adj[i]);
    if(d==0){row(i,k,0,0,full,fixed);return;}
    assert(d<=2);
    M cand=(bit(k)-bit(i+1))&~(adj[i]|full);
    row(i,k,0,d,full,fixed);
    for(M t=cand;t;){
        M v=take(t);
        row(i,k,v,d-1,full,fixed);
        if(d==2) for(M s=t;s;) row(i,k,v|take(s),0,full,fixed);
    }
}
int main(int argc,char**argv){
    n=atoi(argv[1]);assert(n>=4 && n<=22);
    all=bit(n)-1;adj[0]=14;
    for(int i=1;i<=3;i++){dep[i]=1;adj[i]=1;}
    visit(1,4,1,0);
    assert(accepted==seen.size());
    cerr<<"states="<<states<<" BFS_codes="<<accepted<<" iso_classes="<<reps;
}
'''

def examine(G):
    n = len(G)
    assert set(G) == set(range(n)) and all(d == 3 for _, d in G.degree())
    D = dict(nx.all_pairs_shortest_path_length(G))
    assert all(len(row) == n and max(row.values()) <= 3 for row in D.values())
    H = nx.Graph()
    H.add_nodes_from(G)
    H.add_edges_from((u,v) for u in G for v in range(u) if D[u][v] > 2)
    good, bad = {}, {}
    for z in [None, *range(n)]:
        allowed = set(G) - {z}
        rows = []
        for A in nx.find_cliques(H.subgraph(allowed)):
            R = G.subgraph(allowed.difference(A))
            if nx.is_bipartite(R):
                sides = nx.bipartite.color(R)
                C = [[u for u in R if sides[u] == b] for b in (0,1)]
                C += [sorted(A), [] if z is None else [z]]
                assert sorted(sum(C, [])) == list(range(n))
                assert all(D[u][v] > s for B,s in zip(C,(1,1,2,3))
                           for i,u in enumerate(B) for v in B[:i])
                good[z] = C
                break
            rows.append(sorted(A))
        else:
            bad[z] = rows
    if not good:
        cert = []
        for z, rows in bad.items():
            for A in rows:
                R = G.subgraph(set(G) - {z} - set(A))
                cycle = next(c for c in nx.cycle_basis(R) if len(c) % 2)
                assert len(set(cycle)) == len(cycle) >= 3
                assert all(R.has_edge(v,cycle[i-1]) for i,v in enumerate(cycle))
                cert.append([z,A,cycle])
        return good, cert
    return good, []

P = nx.petersen_graph()
for label, G, expected in [("Petersen",P,0), ("prism",nx.circular_ladder_graph(5),10)]:
    good, cert = examine(G)
    assert len(good) == expected
    print("CONTROL", label, "working", len(good), "odd-cycle cases", len(cert),
          "sample partition", next(iter(good.values()),None), flush=True)

with tempfile.TemporaryDirectory(prefix="cubic-d3-") as tmp:
    path = Path(tmp)
    (path/"bfs.cpp").write_text(src)
    exe = str(path/"bfs")
    subprocess.run(["g++","-O3","-std=c++17",str(path/"bfs.cpp"),"-o",exe],check=True)
    for n in range(4,23,2):
        remaining = 280 - (time.monotonic()-start)
        if remaining < 2:
            break
        t = time.monotonic()
        try:
            p = subprocess.run([exe,str(n)], capture_output=True,
                               timeout=min(remaining, 170 if n <= 18 else 80))
        except subprocess.TimeoutExpired:
            print("INCOMPLETE order",n,"timeout",flush=True)
            continue
        if p.returncode:
            raise RuntimeError((n,p.returncode,p.stderr.decode()))
        hist, none_works = Counter(), 0
        for line in p.stdout.splitlines():
            G = nx.from_graph6_bytes(line)
            good, cert = examine(G)
            hist[len(good)] += 1
            none_works += None in good
            if not good:
                control = n == 10 and nx.is_isomorphic(G,P)
                print("ZERO", "Petersen" if control else "NON-PETERSEN",
                      line.decode(), "cases", len(cert), flush=True)
                if not control:
                    print("CERTIFICATE [z,A,odd_cycle]",json.dumps(cert),flush=True)
        print("ORDER",n,p.stderr.decode(),"working-z histogram",dict(sorted(hist.items())),
              "unused-z works",none_works,"seconds",round(time.monotonic()-t,2),flush=True)
```
