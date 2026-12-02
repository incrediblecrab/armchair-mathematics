```python
import itertools
import pathlib
import shutil
import subprocess
import tempfile

work = pathlib.Path(tempfile.mkdtemp(prefix="pentagonal-bipyramid-"))
E = [(i, (i+1) % 5) for i in range(5)] + [(h, i) for h in (5, 6) for i in range(5)]
eid = {frozenset(e): j for j, e in enumerate(E)}
adj = [[] for _ in range(7)]
for j, (u, v) in enumerate(E):
    adj[u].append((v, j))
    adj[v].append((u, j))

cycles = set()
def walk(s, v, seen, mask):
    for u, j in adj[v]:
        if u == s and seen.bit_count() >= 3:
            cycles.add(mask | (1 << j))
        elif u > s and not (seen >> u & 1):
            walk(s, u, seen | (1 << u), mask | (1 << j))
for s in range(7):
    walk(s, s, 1 << s, 0)
cycles = sorted(cycles, key=lambda a: (a.bit_count(), a))

perms = []
for r, d, h in itertools.product(range(5), (1, -1), (0, 1)):
    perm = [(r+d*i) % 5 for i in range(5)] + [5+h, 6-h]
    perms.append([1 << eid[frozenset((perm[u], perm[v]))] for u, v in E])
covered, reps = set(), []
for p in range(1 << 15):
    if p not in covered:
        reps.append(p)
        covered.update(sum(row[j] for j in range(15) if p >> j & 1) for row in perms)
assert len(covered) == 1 << 15
data = work / "instances"
data.write_text(" ".join(map(str, [len(cycles), *cycles, len(reps), *reps])))
print("work", work, "simple cycles", len(cycles), "parity orbits", len(reps),
      "edge order", E, flush=True)

# Exact joint branch-and-bound. At an integer lower corner L, a common
# terminal coloring bounds EVERY normalized separator throughout the box:
# its q color patterns average the scaled path violations to <= L.
# Otherwise branch on an odd-girth inequality, retaining all possible
# increments. No floating-point solver or sampled length vectors.
source = r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using U = uint64_t;
using Clock = chrono::steady_clock;
int k, q, p, L[15], hub[4], nsets;
vector<int> sets, cycles, reps;
struct Cut { int m, need; };
vector<Cut> cuts;
U allowset[9][36];
long long nodes, boxes, emptyboxes, eligibleboxes;
Clock::time_point deadline;
struct Timeout {};
int pc(int m) {return __builtin_popcount((unsigned)m);}
int bit(U a) {return __builtin_ctzll(a);}

void setup(){
    q=2*k+1;
    sets.clear();
    for(int s=0;s<(1<<q);s++) if(pc(s)==k) sets.push_back(s);
    nsets=sets.size();
    for(int a=0;a<nsets;a++) hub[pc(sets[0]&sets[a])]=a;
    for(int l=1;l<=2*k+2;l++) for(int a=0;a<nsets;a++){
        U z=0;
        for(int b=0;b<nsets;b++){
            int t=pc(sets[a]&sets[b]);
            if((l%2 ? 1+2*t : 2*(k-t))<=l) z|=U(1)<<b;
        }
        allowset[l][a]=z;
    }
}

bool coloring(){
    // Fix one hub, then orbit-reduce the second by their intersection.
    for(int j=0;j<=k;j++){
        U dom[5];
        int start=0;
        for(int i=0;i<5;i++){
            dom[i]=allowset[L[5+i]][0] & allowset[L[10+i]][hub[j]];
            if(__builtin_popcountll(dom[i])<__builtin_popcountll(dom[start])) start=i;
        }
        if(!dom[start]) continue;
        for(U choices=dom[start];choices;choices&=choices-1){
            int a=bit(choices);
            U z=U(1)<<a;
            for(int t=0;t<4 && z;t++){
                int i=(start+t)%5;
                U next=0, target=dom[(i+1)%5];
                while(z){
                    next|=allowset[L[i]][bit(z)];
                    if((next&target)==target) break;
                    z&=z-1;
                }
                z=next&target;
            }
            if(z & allowset[L[(start+4)%5]][a]) return true;
        }
    }
    return false;
}

bool search(int one,int two,int three,int freebits){
    if(((++nodes)&65535)==0 && Clock::now()>=deadline) throw Timeout();
    freebits &= ~(k==2 ? two : three);
    int branch=0, best=99;
    bool shortodd=false;
    for(auto c:cuts){
        int need=c.need-pc(c.m&one)-pc(c.m&two)-pc(c.m&three);
        if(need<=0) continue;
        int available=c.m&freebits;
        if(!available){++emptyboxes; return true;}
        if(need>1) shortodd=true;
        int score=2*pc(available)-(need>1);
        if(score<best){best=score;branch=available;}
    }
    if(!shortodd && coloring()){
        ++boxes;
        if(!branch) ++eligibleboxes;
        return true;
    }
    if(!branch) return false; // eligible and needs the full rational LP
    // First increased edge of this violated cycle: disjoint, exhaustive boxes.
    while(branch){
        int b=branch&-branch, e=bit(b);
        L[e]+=2;
        if(!search(one|b, two|(one&b), three|(two&b),freebits)) return false;
        L[e]-=2;
        branch-=b; freebits-=b;
    }
    return true;
}

int main(int argc,char**argv){
    ifstream in(argv[1]);
    int n; in>>n; cycles.resize(n);for(int &c:cycles) in>>c;
    in>>n; reps.resize(n);for(int &r:reps) in>>r;
    k=atoi(argv[2]); int begin=atoi(argv[3]),end=min(n,atoi(argv[4]));
    deadline=Clock::now()+chrono::seconds(atoi(argv[5]));
    setup();
    int finished=begin, unresolved=0;
    for(int id=begin;id<end;id++){
        p=reps[id]; cuts.clear();
        for(int i=0;i<15;i++) L[i]=2-((p>>i)&1);
        for(int c:cycles){
            int len=2*pc(c)-pc(c&p);
            if((len&1) && len<q+2) cuts.push_back({c,(q+2-len)/2});
        }
        try {
            if(!search(0,0,0,(1<<15)-1)){
                unresolved++;
                cout<<"NEEDS_LP k "<<k<<" orbit "<<id<<" parity "<<p<<" lengths";
                for(int l:L) cout<<" "<<l;
                cout<<endl;
                if(unresolved>=6){finished=id+1;break;}
            }
        } catch(Timeout&) {break;}
        finished=id+1;
    }
    cout<<"k "<<k<<" processed ["<<begin<<","<<finished<<") of "<<n
        <<" unresolved_orbits "<<unresolved<<" nodes "<<nodes
        <<" coloring_boxes "<<boxes<<" eligible_lower_corners_colored "<<eligibleboxes
        <<" empty_boxes "<<emptyboxes<<endl;
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
if compiler:
    exe = work / "search"
    subprocess.run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(exe)],
                   input=source, text=True, check=True)
    for k, seconds in [(2, 85), (3, 165)]:
        res = subprocess.run([str(exe), str(data), str(k), "0", str(len(reps)), str(seconds)],
                             text=True, capture_output=True, check=True)
        print(res.stdout, end="", flush=True)
else:
    print("No C++ compiler; use the Python integer/SAT backend next.")
```
