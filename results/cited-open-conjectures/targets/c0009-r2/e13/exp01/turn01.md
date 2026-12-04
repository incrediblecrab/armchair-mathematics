```python
from itertools import combinations
from collections import Counter
import networkx as nx
import shutil, subprocess, tempfile
from pathlib import Path

G = nx.from_graph6_bytes(b"GhI[aS")
blue = [[G.has_edge(a, b) for b in range(8)] for a in range(8)]
print("quotient blue edges:", sorted(G.edges()), flush=True)
assert all(blue[5][i] == blue[6][i] for i in (0, 1, 2, 3, 5, 6))
assert {(i, j) for i, j in combinations((0, 1, 2, 3, 5), 2) if blue[i][j]} == {
    (0, 1), (1, 2), (2, 3), (3, 5), (0, 5)
}

def ranks(w):
    # Independent endpoint DP: explicitly choose the second vertex.
    n = len(w)
    lo = [[1]*n for _ in w]
    hi = [[1]*n for _ in w]
    for d in range(1, n):
        for i in range(n-d):
            j = i+d
            lo[i][j] = max((1+hi[i+1][h] for h in range(i+1, j+1)
                            if not blue[w[i]][w[h]]), default=1)
            hi[i][j] = max((1+lo[h][j-1] for h in range(i, j)
                            if not blue[w[h]][w[j]]), default=1)
    return max(map(max, lo)), max(map(max, hi))

for k in (3, 4):
    w = tuple(c for c, m in enumerate((5, 5, 5, 5, 2, k, 8-k, 2)) for _ in range(m))
    print("profile", k, "edges", sum(blue[a][b] for a,b in combinations(w,2)),
          "triangles", sum(blue[a][b] and blue[b][c] and blue[c][a]
                           for a,b,c in combinations(w,3)), "of 4960", flush=True)

seeds = []
for inds in combinations(range(13), 5):
    s = ''.join('1' if i in inds else '5' for i in range(13))  # 5 represents X
    if s <= s[::-1]:
        seeds.append(s)
assert len(seeds) == 651

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using W=basic_string<unsigned char>;
using Clock=chrono::steady_clock;
bool B[8][8];
uint64_t nodes=0, tests=0, full=0, lifts=0, masks=0, blocked=0, ticks=0;
int done=0, sid=-1;
vector<W> nogood;
W answer;
Clock::time_point start;
struct Timeout {};
struct Found {};
double elapsed(){return chrono::duration<double>(Clock::now()-start).count();}
inline void guard(){
    if((++ticks & 32767)==0 && elapsed()>235) throw Timeout();
}
bool valid(const W &w){
    guard(); ++tests;
    unsigned char R[33];
    for(int j=0;j<(int)w.size();++j){
        int y=1;
        R[j]=1;
        for(int i=j-1;i>=0;--i) if(!B[w[i]][w[j]]){
            int x=R[i];
            if(x==13 || y==13) return false;
            R[i]=max(x,y+1);
            y=max(y,x+1);
        }
    }
    return true;
}
bool sub(const W &p,const W &w){
    if(p.size()>w.size()) return false;
    size_t i=0;
    for(auto c:w) if(i<p.size() && c==p[i]) ++i;
    return i==p.size();
}
string digits(const W &w){
    string s;
    for(auto c:w)s+=char('0'+c);
    return s;
}
W ins(W w,int g,int c){w.insert(w.begin()+g,(unsigned char)c);return w;}

// Original-core gaps stay unrestricted. If a single insertion in a gap
// fails, deleting the other inserted vertices proves that gap impossible.
bool four(const W &base, int a, const vector<int>& ga, int b, const vector<int>& gb,
          W &result){
    for(size_t u=0;u<ga.size();++u) for(size_t v=u;v<ga.size();++v){
        int g=ga[u],h=ga[v];
        W t=ins(ins(base,g,a),h+1,a);
        if(!valid(t)) continue;
        vector<int> bg;
        for(int k:gb){
            int low=k+(g<k)+(h<k), high=k+(g<=k)+(h<=k);
            for(int p=low;p<=high;++p)
                if(valid(ins(t,p,b))) bg.push_back(p);
        }
        for(size_t q=0;q<bg.size();++q) for(size_t r=q;r<bg.size();++r){
            W z=ins(ins(t,bg[q],b),bg[r]+1,b);
            if(valid(z)){result=z;return true;}
        }
    }
    return false;
}
bool lift(const W &core,W &result){
    ++lifts;
    int pos[8],nx=0;
    for(int i=0;i<(int)core.size();++i) if(core[i]==5) pos[nx++]=i;
    if(nx!=8) abort();
    for(int m=0;m<256;++m){
        int k=__builtin_popcount((unsigned)m);
        if(k!=3 && k!=4) continue;
        ++masks;
        W base=core;
        for(int j=0;j<8;++j) base[pos[j]]=(m>>j&1)?5:6;
        vector<int> g4,g7;
        for(int g=0;g<=(int)base.size();++g) if(valid(ins(base,g,4))) g4.push_back(g);
        if(g4.empty())continue;
        for(int g=0;g<=(int)base.size();++g) if(valid(ins(base,g,7))) g7.push_back(g);
        if(g7.empty())continue;
        if(g4.size()<=g7.size()){
            if(four(base,4,g4,7,g7,result))return true;
        }else if(four(base,7,g7,4,g4,result))return true;
    }
    return false;
}
void learn(W p){
    W z;
    for(int i=0;i<(int)p.size();){
        if(p[i]==5){++i;continue;}
        W q=p;q.erase(i,1);
        if(lift(q,z))++i;else p=q;
    }
    auto add=[](const W &q){
        for(const auto &b:nogood) if(sub(b,q))return;
        nogood.erase(remove_if(nogood.begin(),nogood.end(),
                               [&](const W &b){return sub(q,b);}),nogood.end());
        nogood.push_back(q);
    };
    add(p); W r=p;reverse(r.begin(),r.end());add(r);
    if(full<=3)cout<<"NO_LIFT_SUBSEQUENCE "<<digits(p)<<" seed "<<sid<<endl;
}
const int order_[15]={2,2,2,2,2,3,0,3,0,3,0,3,0,3,0};
void search(const W &w,int d){
    ++nodes; guard();
    for(const auto &b:nogood)if(sub(b,w)){++blocked;return;}
    if(d==15){
        ++full;
        W z;
        if(lift(w,z)){answer=z;throw Found();}
        learn(w);return;
    }
    int c=order_[d],lo=0;
    for(int i=0;i<(int)w.size();++i)if(w[i]==c)lo=i+1;
    // Inserting identical letters left to right gives each word once.
    for(int g=lo;g<=(int)w.size();++g){
        W q=ins(w,g,c);
        if(valid(q))search(q,d+1);
    }
}
int main(){
    for(auto &row:B)for(auto &cell:row){int x;cin>>x;cell=x;}
    vector<string> seeds;string s;while(cin>>s)seeds.push_back(s);
    start=Clock::now();
    try{
        for(sid=0;sid<(int)seeds.size();++sid){
            W w;for(char c:seeds[sid])w.push_back(c-'0');
            search(w,0);++done;
            if(done%25==0)cout<<"COMPLETED "<<done<<" nodes "<<nodes<<" cores "<<full<<endl;
        }
    }catch(const Timeout&){cout<<"CUTOFF seed "<<sid<<" "<<seeds[sid]<<endl;}
     catch(const Found&){cout<<"WITNESS "<<digits(answer)<<endl;}
    cout<<"finished_splits "<<done<<" nodes "<<nodes<<" tested_unblocked_cores "<<full
        <<" lift_calls "<<lifts<<" labelings "<<masks<<" rank_tests "<<tests
        <<" blockers_including_reverses "<<nogood.size()<<" pruned_nodes "<<blocked<<endl;
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc:
    with tempfile.TemporaryDirectory() as td:
        p = Path(td)
        (p/"search.cc").write_text(src)
        subprocess.run([cc, "-O3", "-std=c++17", str(p/"search.cc"), "-o", str(p/"search")],
                       check=True, timeout=30)
        inp = ' '.join(str(int(x)) for row in blue for x in row)+'\n'+'\n'.join(seeds)+'\n'
        out = subprocess.run([str(p/"search")], input=inp, text=True, capture_output=True,
                             check=True, timeout=250).stdout
        print(out, end='')
        for line in out.splitlines():
            if line.startswith("WITNESS "):
                w = tuple(map(int, line.split()[1]))
                k = w.count(5)
                assert k in (3,4) and tuple(w.count(i) for i in range(8)) == (5,5,5,5,2,k,8-k,2)
                rr = ranks(w)
                tri = sum(blue[a][b] and blue[b][c] and blue[c][a] for a,b,c in combinations(w,3))
                print("independent certificate: least-first/greatest-first", rr, "blue triangles", tri, "/ 4960")
                assert max(rr) <= 13 and tri == 0
else:
    # First exact projection filter if this runner has no native compiler.
    def ok(w):
        R = [1]*len(w)
        for j,c in enumerate(w):
            y=1
            for i in range(j-1,-1,-1):
                if not blue[w[i]][c]:
                    x=R[i]
                    if x==13 or y==13: return False
                    R[i],y=max(x,y+1),max(y,x+1)
        return True
    hist=Counter()
    for s in seeds:
        w=tuple(map(int,s))
        hist[tuple(sum(ok(w[:g]+(c,)+w[g:]) for g in range(14)) for c in (0,2,3))]+=1
    print("651 splits: histogram of admissible single-insertion gap counts (0,2,3)", sorted(hist.items()))
```
