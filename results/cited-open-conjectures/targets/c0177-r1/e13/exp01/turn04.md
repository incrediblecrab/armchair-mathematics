```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter, defaultdict, deque
from itertools import combinations
from ctypes import CDLL, c_int, c_char_p, create_string_buffer
import subprocess
import networkx as nx
from pysat.solvers import Glucose4

# Runs do not share files. Generate the census, solve it, enumerate all
# eligible switches, and solve their deduplicated outputs in this run.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstring>
#include <fstream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using P=pair<int,int>;
using E=vector<P>;
struct Canon {
    int n,a[32][3]{},id[32],inv[32];
    unsigned char cur[96]{},best[96];
    Canon(int m,const E& es):n(m) {
        int d[32]{};
        for(auto [u,v]:es){ assert(u!=v&&d[u]<3&&d[v]<3); a[u][d[u]++]=v;a[v][d[v]++]=u; }
        for(int i=0;i<n;++i){ assert(d[i]==3);sort(a[i],a[i]+3);assert(a[i][0]!=a[i][1]&&a[i][1]!=a[i][2]); }
        memset(best,255,sizeof best);fill(id,id+n,-1);
        for(int r=0;r<n;++r){ id[r]=0;inv[0]=r;rec(0,1);id[r]=-1; }
    }
    void rec(int i,int seen){
        if(i==n){memcpy(best,cur,3*n);return;}
        assert(i<seen);
        int f[3],k=0,t=0;
        auto p=cur+3*i;
        for(int v:a[inv[i]]) if(id[v]<0) f[k++]=v;else p[t++]=id[v];
        sort(p,p+t);
        for(int j=0;j<k;++j)p[t+j]=seen+j;
        if(memcmp(cur,best,3*(i+1))>0)return;
        do{
            for(int j=0;j<k;++j){id[f[j]]=seen+j;inv[seen+j]=f[j];}
            rec(i+1,seen+k);
            for(int j=0;j<k;++j)id[f[j]]=-1;
        }while(next_permutation(f,f+k));
    }
    string key(){return string((char*)best,3*n);}
};
E edges(string s){
    E h;for(int u=0;u<(int)s.size()/3;++u)for(int j=0;j<3;++j)if(u<(unsigned char)s[3*u+j])h.emplace_back(u,(unsigned char)s[3*u+j]);
    return h;
}
extern "C" void canon(int n,const unsigned char* uv,unsigned char* out){
    E h;for(int i=0;i<3*n;i+=2)h.emplace_back(uv[i],uv[i+1]);
    Canon c(n,h);memcpy(out,c.best,3*n);
}
extern "C" void generate(int N,const char* dest){
    set<string> c[32];
    auto put=[&](int n,const E& h){c[n].insert(Canon(n,h).key());};
    put(4,{{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}});
    ofstream out(dest,ios::binary);
    for(int n=4;n<=N;n+=2){
        if(n==10||n==16){
            E h;int k=(n+2)/6;
            for(int i=0;i<k;++i){
                int z=5*i;for(auto [a,b]:E{{0,1},{0,2},{1,2},{1,3},{2,3},{0,4},{3,4}})h.emplace_back(z+a,z+b);
            }
            if(k==2)h.emplace_back(4,9);else for(int i=0;i<3;++i)h.emplace_back(5*i+4,15);
            put(n,h);
        }
        for(const auto& s:c[n]){
            out.put(n);out.write(s.data(),s.size());E e=edges(s);
            if(n+2<=N)for(int i=0;i<(int)e.size();++i)for(int j=i+1;j<(int)e.size();++j){
                auto [a,b]=e[i];auto [v,w]=e[j];E h=e;
                h[i]={a,n};h[j]={v,n+1};h.emplace_back(b,n);h.emplace_back(w,n+1);h.emplace_back(n,n+1);put(n+2,h);
            }
            if(n+4<=N)for(int i=0;i<(int)e.size();++i){
                auto [a,b]=e[i]; E h=e; h[i]={a,n};h.emplace_back(b,n+3);
                for(auto [v,w]:E{{0,1},{0,2},{1,2},{1,3},{2,3}})h.emplace_back(n+v,n+w);put(n+4,h);
            }
        }
    }
}
'''

def unpack(k):
    return [tuple(k[i:i+3]) for i in range(0,len(k),3)]

def graph(adj):
    g=nx.Graph()
    g.add_nodes_from(range(len(adj)))
    g.add_edges_from((u,v) for u,ns in enumerate(adj) for v in ns if u<v)
    return g

def proofcheck(F,proof):
    # Reverse unit propagation with a fresh assignment for each addition.
    # Ignoring deletions is sound here: the retained clauses were proved.
    db=[tuple(c) for c in F]
    num=0
    for line in proof:
        if line.startswith("d "): continue
        a=list(map(int,line.split()))
        assert a[-1]==0
        cl=a[:-1]
        yes={-v for v in cl}
        conflict=any(-v in yes for v in yes)
        while not conflict:
            old=len(yes)
            for c in db:
                if any(v in yes for v in c): continue
                rest=[v for v in c if -v not in yes]
                if not rest:
                    conflict=True
                    break
                if len(rest)==1: yes.add(rest[0])
            if len(yes)==old: break
        assert conflict
        num+=1
        if not cl: return num
        db.append(tuple(cl))
    raise AssertionError("no checked empty clause")

def test(adj):
    n=len(adj)
    F=[]
    rad=(1,1,2,3)
    for u in range(n):
        X=[4*u+i+1 for i in range(4)]
        F.append(X)
        F.extend([-x,-y] for x,y in combinations(X,2))
        d={u:0}
        q=deque([u])
        while q:
            v=q.popleft()
            if d[v]==3: continue
            for w in adj[v]:
                if w not in d:
                    d[w]=1+d[v]
                    q.append(w)
        for v in sorted(d):
            if v>u:
                F.extend([-X[i],-(4*v+i+1)] for i in range(4) if d[v]<=rad[i])
    with Glucose4(bootstrap_with=F) as s:
        if s.solve():
            m=set(s.get_model())
            inds=[[i for i in range(4) if 4*u+i+1 in m] for u in range(n)]
            assert all(len(x)==1 for x in inds)
            word="".join("ABCD"[x[0]] for x in inds)
            # Independent walk expansion and a bipartiteness check.
            for u in range(n):
                b={u}
                for _ in range(rad["ABCD".index(word[u])]):
                    b=b|{v for w in b for v in adj[w]}
                assert all(word[v]!=word[u] for v in b-{u})
            g=graph(adj)
            assert nx.is_bipartite(g.subgraph(i for i in range(n) if word[i] in "AB"))
            return word
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        assert not s.solve()
        proof=s.get_proof()
    k=proofcheck(F,proof)
    g=graph(adj)
    print("UNSAT",nx.to_graph6_bytes(g,header=False).strip().decode(),"clauses",len(F),"RUP additions",k)
    if n!=10 or not nx.is_isomorphic(g,nx.petersen_graph()):
        print("NON-PETERSEN REFUTATION",proof,flush=True)
        raise SystemExit
    return None

def matchings(adj):
    def rec(mask,M):
        if not mask:
            yield tuple(M)
            return
        bit=mask&-mask
        u=bit.bit_length()-1
        for v in adj[u]:
            if mask>>v&1:
                M.append((u,v))
                yield from rec(mask^bit^(1<<v),M)
                M.pop()
    yield from rec((1<<len(adj))-1,[])

def cycle_lengths(adj,M):
    mate=dict(M)
    mate.update((v,u) for u,v in M)
    unseen=set(range(len(adj)))
    lens=[]
    while unseen:
        u=next(iter(unseen))
        prev=mate[u]
        k=0
        while u in unseen:
            unseen.remove(u)
            k+=1
            prev,u=u,next(v for v in adj[u] if v!=prev and v!=mate[u])
        lens.append(k)
    return tuple(sorted(lens))

with TemporaryDirectory() as td:
    p=Path(td)
    (p/"gen.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17","-fPIC","-shared",str(p/"gen.cpp"),"-o",str(p/"gen.so")],check=True)
    lib=CDLL(str(p/"gen.so"))
    lib.generate.argtypes=[c_int,c_char_p]
    lib.canon.argtypes=[c_int,c_char_p,c_char_p]
    lib.generate(16,bytes(p/"graphs"))
    data=(p/"graphs").read_bytes()
    base=defaultdict(set)
    pos=0
    while pos<len(data):
        n=data[pos]
        k=data[pos+1:pos+1+3*n]
        base[n].add(k)
        pos+=1+3*n
    assert [len(base[n]) for n in range(4,17,2)]==[1,2,5,19,85,509,4060]
    for n,keys in sorted(base.items()):
        sat=sum(test(unpack(k)) is not None for k in sorted(keys))
        print("CENSUS",n,len(keys),"verified SAT",sat,flush=True)
    for n,keys in sorted(base.items()):
        counts=Counter()
        patterns=Counter()
        targets=set()
        buf=create_string_buffer(3*n)
        for k in sorted(keys):
            adj=unpack(k)
            E=frozenset((u,v) for u in range(n) for v in adj[u] if u<v)
            hit=False
            for M in matchings(adj):
                lens=cycle_lengths(adj,M)
                if sum(x%2 for x in lens)!=4: continue
                hit=True
                counts["factors"]+=1
                patterns[lens]+=1
                for e,f in combinations(M,2):
                    a,b=e
                    c,d=f
                    for vw in [((a,c),(b,d)),((a,d),(b,c))]:
                        counts["attempts"]+=1
                        new=frozenset(tuple(sorted(x)) for x in vw)
                        if new&E: continue
                        es=(E-{e,f})|new
                        g=nx.Graph()
                        g.add_edges_from(es)
                        if not nx.is_connected(g): continue
                        counts["valid"]+=1
                        lib.canon(n,bytes(x for t in es for x in t),buf)
                        target=buf.raw
                        assert target in keys
                        targets.add(target)
            counts["eligible_seeds"]+=hit
        example=None
        for k in sorted(targets):
            adj=unpack(k)
            word=test(adj)
            assert word is not None
            if example is None:
                example=(nx.to_graph6_bytes(graph(adj),header=False).decode().strip(),word)
        print("SWITCH",n,dict(counts),"factor lengths",dict(patterns),
              "distinct switched SAT",len(targets),"example",example,flush=True)
```
