```python
import itertools, shutil, subprocess, tempfile, time
from collections import defaultdict
from pathlib import Path
import networkx as nx

# First admissible case: k=6, s=4, n=14. The strict edge screen is e(B)<L<=10.
# Every repaired edge lies in K_{s+2}, so its endpoints have a common s-clique.
# For x,y in different fringe components this gives |M_x union M_y|<=1,
# where M_x is the set of core vertices missing x. Thus in a disconnected
# fringe all misses are in one component (there are five nonempty core masks),
# each vertex is missed at most once, and L>e(B) forces that component to be
# a tree on exactly L vertices, with all other fringe vertices isolated.
start = time.monotonic()
S = 4
C = S + 1
graphs = []
for t in range(C, 10):
    for g in nx.nonisomorphic_trees(t):
        graphs.append((t, nx.convert_node_labels_to_integers(g)))
trees9 = [g for t, g in graphs if t == 9]
buckets = defaultdict(list)
for tree in trees9:
    for x, y in nx.non_edges(tree):
        g = tree.copy()
        g.add_edge(x, y)
        key = tuple(sorted((g.degree(v), tuple(sorted(g.degree(w) for w in g[v]))) for v in g))
        if not any(nx.is_isomorphic(g, h) for h in buckets[key]):
            buckets[key].append(g)
graphs += [(9, g) for bucket in buckets.values() for g in bucket]
print("fringe isomorphism classes by edge count:",
      sorted((e, sum(g.number_of_edges() == e for _, g in graphs))
             for e in set(g.number_of_edges() for _, g in graphs)), flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned;
int pc(U x){return __builtin_popcount(x);}
int lb(U x){return __builtin_ctz(x);}
const int s=4,c=s+1,n=c+9;
U A[n],B[9],M[9],row[c],full=(1u<<n)-1;
int t,e;
vector<U> masks,cl[512];
vector<array<unsigned short,45>> aut;
long long cnt[5]={};

bool path(U a,U unused,int left){
    if(!left)return true;
    while(a){U b=a&-a;a-=b;
        if(path(A[lb(b)]&unused&~b,unused&~b,left-1))return true;
    }
    return false;
}
bool copyH(U common,U candidates,int need){
    if(pc(common)<6+need || pc(candidates)<need)return false;
    if(!need)return path(common,common,6);
    while(pc(candidates)>=need){
        U b=candidates&-candidates;candidates-=b; U d=A[lb(b)];
        if(copyH(common&d,candidates&d,need-1))return true;
    }
    return false;
}
bool has(){return copyH(full,full,s);}
bool repair(int x,int y){
    A[x]^=1u<<y; A[y]^=1u<<x;
    bool ok=has();
    A[x]^=1u<<y; A[y]^=1u<<x;
    return ok;
}
bool local(U lost,U fringe){
    if(pc(lost)<=1)return true;
    for(U q:cl[fringe]){
        int cap=pc(q)+1;
        if(cap<pc(lost))break;
        U z=lost;
        for(U v=q;v;v&=v-1)z|=M[lb(v)];
        if(pc(z)<=cap)return true;
    }
    return false;
}
bool partial(int j,U changed){
    for(U w=changed;w;w&=w-1){
        int x=lb(w);
        for(int y=0;y<9;y++)if(y!=x && !(B[x]>>y&1))
            if(!local(M[x]|M[y],B[x]&B[y]))return false;
        if(!local(M[x],B[x]&~row[j]))return false;
    }
    return true;
}
bool canonical(int depth,const array<int,c>& ids){
    for(auto &p:aut){
        array<unsigned short,c> a{};
        for(int i=0;i<depth;i++)a[i]=p[ids[i]];
        sort(a.begin(),a.begin()+depth);
        for(int i=0;i<depth;i++){
            if(a[i]<ids[i])return false;
            if(a[i]>ids[i])break;
        }
    }
    return true;
}
void visit(int j,int low,int L,array<int,c>& ids){
    if(L+2*(c-j)<=e)return;
    if(j==c){
        cnt[0]++;
        for(int x=0;x<9;x++){
            for(U w=M[x];w;w&=w-1)
                if(!local(M[x],B[x]&~row[lb(w)]))return;
            for(int y=0;y<x;y++)if(!(B[x]>>y&1))
                if(!local(M[x]|M[y],B[x]&B[y]))return;
        }
        cnt[1]++;
        for(int i=0;i<c;i++) A[i]=(((1u<<c)-1)^(1u<<i))|((511u^row[i])<<c);
        for(int x=0;x<9;x++) A[c+x]=(B[x]<<c)|(((1u<<c)-1)^M[x]);
        if(has())return;
        cnt[2]++;
        for(int x=0;x<9;x++)for(U w=M[x];w;w&=w-1)if(!repair(c+x,lb(w)))return;
        cnt[3]++;
        for(int x=0;x<9;x++)for(int y=0;y<x;y++)
            if(!(B[x]>>y&1) && !repair(c+x,c+y))return;
        cnt[4]++;
        cout<<"WIN B";for(auto b:B)cout<<" "<<b;
        cout<<" rows";for(auto r:row)cout<<" "<<r;cout<<endl;
        return;
    }
    for(int h=low;h<(int)masks.size();h++){
        U z=masks[h]; int L1=L+pc(z);
        if(L1+2*(c-j-1)<=e)continue;
        if(t<9){
            bool used=false;for(U w=z;w;w&=w-1)if(M[lb(w)])used=true;
            if(used)continue;
        }
        row[j]=z;ids[j]=h;
        for(U w=z;w;w&=w-1)M[lb(w)]|=1u<<j;
        if(partial(j,z) && canonical(j+1,ids))visit(j+1,h,L1,ids);
        for(U w=z;w;w&=w-1)M[lb(w)]^=1u<<j;
    }
}
int main(){
    int na;cin>>t>>e>>na;
    for(auto &b:B)cin>>b;
    int index[512]={};
    for(U z=1;z<(1u<<t);z++)if(pc(z)<=2){index[z]=masks.size();masks.push_back(z);}
    for(int i=0;i<na;i++){
        int p[9];for(int j=0;j<t;j++)cin>>p[j];
        array<unsigned short,45> a{};bool nonid=false;
        for(int h=0;h<(int)masks.size();h++){
            U v=0;for(U w=masks[h];w;w&=w-1)v|=1u<<p[lb(w)];
            a[h]=index[v];nonid|=(a[h]!=h);
        }
        if(nonid)aut.push_back(a);
    }
    for(U z=0;z<512;z++){
        for(U q=z;q;q=(q-1)&z){
            bool ok=true;for(U w=q;w;w&=w-1){
                int x=lb(w);if(q&~(B[x]|(1u<<x))){ok=false;break;}
            }
            if(ok)cl[z].push_back(q);
        }
        sort(cl[z].begin(),cl[z].end(),[](U a,U b){return pc(a)>pc(b);});
    }
    // Positive control: K4 joined to the ten-vertex, three-branch depth-two tree.
    for(int i=0;i<n;i++)A[i]=(i<c-1?full:(1u<<s)-1)&~(1u<<i);
    for(int j=0;j<3;j++){
        int v=s+1+3*j;
        for(int u:{s,v+1,v+2}){A[v]|=1u<<u;A[u]|=1u<<v;}
    }
    if(has())abort();
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!(A[i]>>j&1) && !repair(i,j))abort();
    array<int,c> ids{};visit(0,0,0,ids);
    cout<<"counts";for(auto x:cnt)cout<<" "<<x;cout<<endl;
}
'''
totals = defaultdict(lambda: [0]*6)
with tempfile.TemporaryDirectory() as tmp:
    exe = str(Path(tmp) / "fringe")
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if not cc:
        print("No native compiler; fringe enumeration above completed.")
    else:
        subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                       input=src, text=True, check=True)
        for t, g in sorted(graphs, key=lambda a: a[1].number_of_edges()):
            e = g.number_of_edges()
            if time.monotonic()-start > 260:
                print("time cutoff before next graph", flush=True)
                break
            b = [sum(1 << y for y in g[x]) if x < t else 0 for x in range(9)]
            perms = [" ".join(str(p[x]) for x in range(t))
                     for p in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
            data = f"{t} {e} {len(perms)}\n" + " ".join(map(str,b))+"\n"+"\n".join(perms)
            try:
                out = subprocess.run([exe], input=data, text=True, capture_output=True,
                                     timeout=max(2, 275-(time.monotonic()-start)), check=True).stdout
            except subprocess.TimeoutExpired:
                print("cutoff in fringe", b, flush=True)
                break
            lines = out.strip().splitlines()
            for line in lines[:-1]:
                print(line, flush=True)
            a = totals[e]
            a[0] += 1
            for i, v in enumerate(map(int, lines[-1].split()[1:]),1):
                a[i] += v
            if len(lines)>1:
                break
print("e: [completed B, canonical leaves after partial clique pruning, full local pass,"
      " H-free among those, all cross repairs, all repairs]")
for e,a in sorted(totals.items()):
    print(e, a)
```
