```python
import itertools
import os
import shutil
import subprocess
import tempfile
import time
from collections import Counter, defaultdict

import networkx as nx

# Start with the densest six-vertex remainders. Both sides include one
# distinguished empty mask (the anchor in the other anchor's neighbourhood).
src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
int pc(unsigned x){return __builtin_popcount(x);}
int bit(unsigned x){return __builtin_ctz(x);}
int H[6],e,capA[6],a[6],capB[6],av[12],bv[12],freq[64],X[64],nh[64];
int all=4095,lo,hi;
vector<int> I,M;
struct Perm{array<int,6> p;array<int,64> q;};
vector<Perm> perms;
struct Opt{int m,c,k;};
Opt opts[64];
int no,un[65],bound[65][5];
const int P[]={1,1,1,2,1},D[]={0,1,2,1,4};
long long nodes=0,tables=0,admissibleA=0,bLeaves=0,alphaGood=0;
map<pair<int,int>,long long> hist;
set<string> sent;
bool overflowed=false;
Clock::time_point deadline;
void tick(){
    if((++nodes&16383)==0 && Clock::now()>=deadline)throw 1;
}
bool canonical(){
    for(auto &p:perms){
        int i=0;
        while(i<6 && a[i]==a[p.p[i]])++i;
        if(i<6){if(a[i]<a[p.p[i]])return false;continue;}
        for(int m:I)if(freq[m]!=freq[p.q[m]]){
            if(freq[m]<freq[p.q[m]])return false;
            break;
        }
    }
    return true;
}
bool augment(int b,int allowed,int &seen,int *mate){
    int f=allowed&~X[bv[b]]&~seen;
    while(f){
        int j=bit(f);seen|=1<<j;
        if(mate[j]<0 || augment(mate[j],allowed,seen,mate)){
            mate[j]=b;return true;
        }
        f&=~seen;
    }
    return false;
}
bool alphaOK(){
    for(int s:I){
        int allowed=all&~X[s],bs=0;
        for(int j=0;j<12;++j)if(!(s&bv[j]))bs|=1<<j;
        int target=pc(allowed)+pc(bs)+pc(s)-12;
        if(target<=0)continue;
        if(target>min(pc(allowed),pc(bs)))return false;
        int mate[12];fill(mate,mate+12,-1);
        while(bs && target>0){
            int b=bit(bs);bs&=bs-1;
            int seen=0;
            if(augment(b,allowed,seen,mate))--target;
        }
        if(target>0)return false;
    }
    return true;
}
void finishB(int n,int edges){
    ++bLeaves;
    fill(bv+n,bv+12,0);
    unsigned g[30]={};
    auto join=[&](int i,int j){g[i]|=1u<<j;g[j]|=1u<<i;};
    for(int i=0;i<6;++i)for(int j=i+1;j<6;++j)if(H[i]>>j&1)join(i,j);
    for(int i=0;i<12;++i){
        for(int j=0;j<6;++j){
            if(av[i]>>j&1)join(j,6+i);
            if(bv[i]>>j&1)join(j,18+i);
        }
        for(int j=0;j<12;++j)if(!(av[i]&bv[j]))join(6+i,18+j);
    }
    for(int i=0;i<30;++i){
        if(pc(g[i])>12)return;
        for(int j=0;j<i;++j)
            if(!(g[i]>>j&1) && !(g[i]&g[j]))return;
    }
    if(!alphaOK())return;
    ++alphaGood;
    vector<int> r,w;
    for(int i=0;i<30;++i){
        int j=0;
        while(j<(int)r.size() && g[r[j]]!=g[i])++j;
        if(j==(int)r.size()){r.push_back(i);w.push_back(0);}
        ++w[j];
    }
    int t=r.size();
    ++hist[{edges,t}];
    if(edges==171 && t<12)return;
    string s;
    for(int x:w)s+=to_string(x)+",";
    s+=" ";
    for(int i=0;i<t;++i)for(int j=0;j<i;++j)s+=char('0'+((g[r[i]]>>r[j])&1));
    if(sent.count(s))return;
    if(sent.size()>=1000){overflowed=true;return;}
    sent.insert(s);
    cout<<"G "<<edges<<" "<<s<<"\n";
}
void genB(int j,int n,int total,int missing,int budget,int K,int TA){
    tick();
    if(missing&~un[j])return;
    int left=12-n;
    if(total<TA){
        for(int h=0;h<5;++h)
            if(P[h]*(TA-total)>left*bound[j][h]+D[h]*budget)return;
    }
    if(j==no || !left){
        if(!missing && total>=TA)finishB(n,171+budget);
        return;
    }
    auto [m,c,k]=opts[j];
    k=min(k,left);
    if(c)k=min(k,budget/c);
    for(int f=m;f;f&=f-1)k=min(k,capB[bit(f)]);
    genB(j+1,n,total,missing,budget,K,TA);
    for(int z=1;z<=k;++z){
        bv[n+z-1]=m;
        for(int f=m;f;f&=f-1)--capB[bit(f)];
        genB(j+1,n+z,total+z*pc(m),missing&~m,budget-z*c,K,TA);
    }
    for(int f=m;f;f&=f-1)capB[bit(f)]+=k;
}
void solveA(int n,int TA){
    ++tables;
    for(int i=0;i<6;++i)if(!a[i])return;
    freq[0]=12-n;
    if(!canonical())return;
    fill(av+n,av+12,0);
    int single[6]={};
    for(int i=0;i<n;++i)for(int f=av[i];f;f&=f-1)single[bit(f)]|=1<<i;
    for(int m=1;m<64;++m)X[m]=X[m&(m-1)]|single[bit(m)];
    for(int m:I)if(pc(X[m])<pc(m))return;
    ++admissibleA;
    int K=TA+e-27;
    no=0;
    for(int m:M){
        int cost=pc(X[m])-pc(m);
        if(cost>K)continue;
        bool ok=true;
        for(int i=0;i<6;++i)
            if(!((m|nh[m])>>i&1) && !(single[i]&~X[m]))ok=false;
        if(!ok)continue;
        int k=11;
        for(int s:I)if(!(s&m))k=min(k,12-pc(s)-pc(X[m]&~X[s]));
        if(k>0)opts[no++]={m,cost,k};
    }
    un[no]=0;
    fill(bound[no],bound[no]+5,0);
    for(int j=no-1;j>=0;--j){
        un[j]=un[j+1]|opts[j].m;
        for(int h=0;h<5;++h)
            bound[j][h]=max(bound[j+1][h],P[h]*pc(opts[j].m)-D[h]*opts[j].c);
    }
    for(int i=0;i<6;++i)capB[i]=12-pc(H[i])-a[i];
    bv[0]=0;
    genB(0,1,0,63,K,K,TA);
}
void genA(int j,int n,int TA){
    tick();
    if(TA>hi)return;
    if(j==(int)M.size() || n==11){
        if(TA>=lo)solveA(n,TA);
        return;
    }
    int m=M[j],p=pc(m);
    if(TA+(11-n)*p<lo)return;
    int k=min(11-n,(hi-TA)/p);
    for(int f=m;f;f&=f-1)k=min(k,capA[bit(f)]-a[bit(f)]);
    genA(j+1,n,TA);
    for(int z=1;z<=k;++z){
        av[n+z-1]=m;
        freq[m]=z;
        for(int f=m;f;f&=f-1)++a[bit(f)];
        genA(j+1,n+z,TA+z*p);
    }
    freq[m]=0;
    for(int f=m;f;f&=f-1)a[bit(f)]-=k;
}
int main(int argc,char**argv){
    int code=stoi(argv[1]),ix=0,ms=stoi(argv[2]);
    for(int i=0;i<6;++i)for(int j=0;j<i;++j,++ix)if(code>>ix&1){
        H[i]|=1<<j;H[j]|=1<<i;++e;
    }
    for(int i=0;i<6;++i)capA[i]=11-pc(H[i]);
    for(int m=0;m<64;++m){
        for(int f=m;f;f&=f-1)nh[m]|=H[bit(f)];
        if(!(nh[m]&m)){I.push_back(m);if(m)M.push_back(m);}
    }
    sort(M.begin(),M.end(),[](int a,int b){return pc(a)!=pc(b)?pc(a)>pc(b):a<b;});
    array<int,6> p={0,1,2,3,4,5};
    while(next_permutation(p.begin(),p.end())){
        Perm pr;pr.p=p;pr.q[0]=0;
        for(int m=1;m<64;++m)pr.q[m]=pr.q[m&(m-1)]|(1<<p[bit(m)]);
        bool ok=true;
        for(int i=0;i<6;++i)if(pr.q[H[i]]!=H[p[i]])ok=false;
        if(ok)perms.push_back(pr);
    }
    // Orient the sides so TA<=TB. Since TA+TB<=72-2e, TA<=36-e.
    // Red edge count is 144+e+TA minus the sum of the B-mask costs.
    lo=27-e;hi=36-e;
    deadline=Clock::now()+chrono::milliseconds(ms);
    bool done=true;
    try{genA(0,0,0);}catch(int){done=false;}
    cout<<"S "<<(done?"complete":"partial")<<" tables "<<tables
        <<" canonical_Hall_A "<<admissibleA<<" B_leaves "<<bLeaves
        <<" saturated_alpha_OK "<<alphaGood<<" output_cap_hit "<<overflowed<<"\n";
    for(auto [key,v]:hist)cout<<"H "<<key.first<<" "<<key.second<<" "<<v<<"\n";
}
"""

def prefix_test(g):
    # Every maximum blue clique is a union of whole red twin classes.
    n = len(g)
    adj = [sum(1 << j for j in g[i]) for i in range(n)]
    cliques = nx.find_cliques(nx.complement(g))
    qs = [sum(1 << i for i in c) for c in cliques
          if sum(g.nodes[i]["w"] for i in c) == 12]
    full = (1 << n) - 1
    counts = Counter()

    def visit(s, avail, red_union, red_common):
        if s:
            zs = red_union
            for q in qs:
                if not q & s:
                    zs &= q
                    if not q & red_common:
                        zs = 0
                    if not zs:
                        break
            if zs:
                counts[s.bit_count() + 1] += zs.bit_count()
        while avail:
            b = avail & -avail
            avail ^= b
            a = adj[b.bit_length() - 1]
            visit(s | b, avail & ~a, red_union | a, red_common & a)
    visit(0, full, 0, full)
    return len(qs), tuple(sorted(counts.items()))

cases = []
for g in nx.graph_atlas_g():
    if len(g) == 6 and g.number_of_edges() >= 7 and not any(nx.triangles(g).values()):
        code = sum((int(g.has_edge(i, j)) << (i*(i-1)//2+j))
                   for i in range(6) for j in range(i))
        cases.append((-g.number_of_edges(), code))
cases.sort()
print("Dense U cases (edges, lower-triangular bit code):",
      [(-e,c) for e,c in cases], flush=True)

buckets = defaultdict(list)
reps = []
with tempfile.TemporaryDirectory() as td:
    cpp, exe = (os.path.join(td, s) for s in ("anchor.cpp", "anchor"))
    with open(cpp, "w") as f:
        f.write(src)
    cc = shutil.which("g++") or shutil.which("clang++") or "c++"
    subprocess.run([cc, "-O3", "-std=c++17", cpp, "-o", exe], check=True)
    end = time.monotonic() + 245
    for z, (neg_e, code) in enumerate(cases):
        secs = (end - time.monotonic()) / (len(cases) - z)
        if secs <= 0.1:
            print("Not started:", cases[z:], flush=True)
            break
        out = subprocess.check_output([exe, str(code), str(int(1000*secs))], text=True)
        for line in out.splitlines():
            if not line.startswith("G "):
                print(code, line, flush=True)
                continue
            _, E, ww, bits = line.split()
            weights = list(map(int, ww.rstrip(",").split(",")))
            g = nx.Graph()
            g.add_nodes_from((i, {"w": w}) for i,w in enumerate(weights))
            g.add_edges_from((i,j) for i in range(len(g)) for j in range(i)
                             if bits[i*(i-1)//2+j] == "1")
            E = int(E)
            assert sum(weights) == 30
            assert sum(weights[i]*weights[j] for i,j in g.edges) == E
            assert not any(nx.triangles(g).values())
            sig = E, tuple(sorted((weights[i],sum(weights[j] for j in g[i]))
                                  for i in g))
            if any(nx.is_isomorphic(g,h,node_match=lambda a,b:a["w"]==b["w"])
                   for h in buckets[sig]):
                continue
            buckets[sig].append(g)
            nq, branches = prefix_test(g)
            reps.append((E,len(g),nq,branches))
            if len(reps) <= 35:
                print("New quotient", len(reps), "U", code, "e", E, "weights", ww,
                      "lower_triangle", bits, "blue12", nq,
                      "first_red_support_branches_by_size", branches, flush=True)

print("Distinct emitted targets by (e, twin classes, prefix survives):",
      sorted(Counter((e,t,bool(b)) for e,t,_,b in reps).items()))
```
