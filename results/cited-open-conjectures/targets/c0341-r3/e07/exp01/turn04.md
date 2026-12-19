```python
from itertools import combinations, product
from collections import Counter
import numpy as np
import shutil, subprocess, tempfile
from pathlib import Path

# The capped prism has three columns A,B,C (each a vertical edge). Complete
# its six terminals to K6 for metric eligibility only. Each cap sees exactly
# two columns. Try a four-terminal coloring that extends to EVERY cap-spoke
# labeling consistent with that column pair's completed metric. Do NOT impose
# the two artificial diagonals on the coloring itself.
tri = lambda a,b,c: 2*max(a,b,c) <= a+b+c <= 9
E = list(combinations(range(4),2))
def eligible(q):
    a,b,c,d,e,f = q
    return tri(a,b,d) and tri(a,c,e) and tri(b,c,f) and tri(d,e,f)
Q = [q for q in product(range(1,5),repeat=6) if eligible(q)]
S = list(product(range(1,5),repeat=4))
T = [x for x in range(128) if x.bit_count()==3]
def key(r):
    return tuple(sorted(sum(((x>>j)&1)<<i for i,x in enumerate(r)) for j in range(7)))
def d(a,b):
    return 3-(a&b).bit_count()

rows = {}
for a1 in [next(t for t in T if d(7,t)==v) for v in range(4)]:
    for b0,b1 in product(T,repeat=2):
        r = (7,a1,b0,b1)
        rows.setdefault(key(r),r)
R = list(rows.values())
D = np.array([[d(r[i],r[j]) for i,j in E] for r in R])
ds = np.array([[[d(x,t) for x in r] for t in T] for r in R],dtype=np.int8)
can = np.array([np.all((ds<=s)&(ds>=np.array(s)-1),axis=2).any(axis=1)
                for s in S])
J = [0,1,4,5]
rels = []
for q in Q:
    spokes = [i for i,s in enumerate(S)
              if all(tri(q[e],s[a],s[b]) for e,(a,b) in enumerate(E))]
    assert spokes
    rim = D[:,J]
    r = np.all((rim<=np.array(q)[J]) & (rim>=np.array(q)[J]-1),axis=1)
    rels.append(r & can[spokes].all(axis=0))
print("ordered completed K4 metrics:",len(Q),"ordered K4 coloring orbits:",len(R),
      "robust rim-orbit count range:",min(x.sum() for x in rels),max(x.sum() for x in rels),
      "distinct robust relations:",len({x.tobytes() for x in rels}),flush=True)

# For each eligible ordered K6 metric with nondecreasing rung labels, check
# existence of compatible robust states on AB, AC and BC by an exact join.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <string>
using namespace std;
using U=uint64_t;
struct Rel {array<int,6> q; vector<char> live; vector<int> reps;};
int key(int a,int b,int c,int d) {
    array<int,7> t{};
    for(int j=0;j<7;j++) t[j]=((a>>j)&1)+2*((b>>j)&1)+4*((c>>j)&1)+8*((d>>j)&1);
    sort(t.begin(),t.end());
    int k=0; for(int x:t) k=(k<<4)|x; return k;
}
bool ok(int a,int b,int c){int s=a+b+c;return 2*max(a,max(b,c))<=s && s<=9;}
int main() {
    int nr,nq;cin>>nr>>nq;
    vector<int>T;for(int a=0;a<128;a++)if(__builtin_popcount((unsigned)a)==3)T.push_back(a);
    vector<array<int,4>> R(nr);map<int,int> id;
    vector<pair<int,int>> pairlist;
    map<pair<int,int>,int> pairid;
    auto reg=[&](int a,int b) {
        auto z=make_pair(a,b);
        if(!pairid.count(z)){int i=pairlist.size();pairlist.push_back(z);pairid[z]=i;}
        return pairid[z];
    };
    vector<int> ia(nr),ib(nr);
    for(int i=0;i<nr;i++) {
        auto &r=R[i]; for(int &x:r) cin>>x;
        id[key(r[0],r[1],r[2],r[3])]=i;
        ia[i]=reg(r[0],r[1]); ib[i]=reg(r[2],r[3]);
    }
    vector<Rel> rel(nq);vector<int> groups[5][5];
    for(int i=0;i<nq;i++){
        auto &r=rel[i];for(int &x:r.q)cin>>x;
        string s;cin>>s;
        for(int j=0;j<nr;j++){r.live.push_back(s[j]=='1');if(r.live[j])r.reps.push_back(j);}
        groups[r.q[0]][r.q[5]].push_back(i);
    }
    constexpr int L=20; using Bits=array<U,L>;
    int np=pairlist.size();
    vector<vector<unsigned short>> orbit(np);
    for(int i=0;i<np;i++)for(int c:T)for(int d:T)
        orbit[i].push_back(id.at(key(pairlist[i].first,pairlist[i].second,c,d)));
    vector<vector<Bits>> masks(nq,vector<Bits>(np));
    for(int q=0;q<nq;q++)for(int i=0;i<np;i++){
        auto &mask=masks[q][i];
        for(int t=0;t<1225;t++) if(rel[q].live[orbit[i][t]]) mask[t/64]|=U(1)<<(t%64);
    }
    long long eligible=0,passed=0; int printed=0;
    const int cross[2][2]={{1,2},{3,4}};
    for(int ra=1;ra<=4;ra++)for(int rb=ra;rb<=4;rb++)for(int rc=rb;rc<=4;rc++){
        long long total=0,bad=0;
        for(int ab:groups[ra][rb])for(int ac:groups[ra][rc])for(int bc:groups[rb][rc]){
            auto &x=rel[ab].q,&y=rel[ac].q,&z=rel[bc].q;
            bool valid=true;
            for(int i=0;i<2&&valid;i++)for(int j=0;j<2&&valid;j++)for(int k=0;k<2;k++)
                if(!ok(x[cross[i][j]],y[cross[i][k]],z[cross[j][k]])){valid=false;break;}
            if(!valid)continue;
            total++;
            bool hit=false;
            for(int r:rel[ab].reps){
                auto &u=masks[ac][ia[r]],&v=masks[bc][ib[r]];
                for(int l=0;l<L;l++)if(u[l]&v[l]){hit=true;break;}
                if(hit)break;
            }
            if(!hit){
                bad++;
                if(printed++<5){
                    cout<<"unresolved AB AC BC: ";
                    for(int e:{ab,ac,bc}){for(int v:rel[e].q)cout<<v;cout<<" ";}
                    cout<<endl;
                }
            }
        }
        cout<<"rungs "<<ra<<rb<<rc<<" eligible "<<total<<" unresolved "<<bad<<endl;
        eligible+=total;passed+=total-bad;
    }
    cout<<"TOTAL eligible / exact robust coloring / unresolved "<<eligible<<" "<<passed<<" "<<eligible-passed<<endl;
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc, "C++ compiler unavailable"
data = [f"{len(R)} {len(Q)}"]
data += [' '.join(map(str,r)) for r in R]
data += [' '.join(map(str,q))+' '+''.join('1' if x else '0' for x in row)
         for q,row in zip(Q,rels)]
with tempfile.TemporaryDirectory() as tmp:
    f=Path(tmp)/"join.cpp"; exe=Path(tmp)/"join"; f.write_text(src)
    subprocess.run([cc,"-std=c++17","-O3",str(f),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input='\n'.join(data),text=True,check=True,timeout=235)
```
