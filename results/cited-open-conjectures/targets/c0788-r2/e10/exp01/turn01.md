```python
import math
import shutil
import subprocess
import tempfile
from pathlib import Path
import numpy as np

# Check the score identity on every possible subset-sum vector, not just on a sample set.
dirs = [(a, 1) for a in range(16)] + [(1, b) for b in range(0, 16, 2)]
for x in range(16):
    for y in range(16):
        hs = [a*x + b*y for a, b in dirs]
        s = sum(192*(h%16 == 0) - 48*(h%8 == 0) - 12*(h%4 == 0)
                - 3*(h%2 == 0) - 1 for h in hs)
        assert s == 3072*(x == y == 0)

def check_chain(A):
    dp = np.zeros((17, 16, 16), dtype=np.int64)
    dp[0, 0, 0] = 1
    for x, y in A:
        dp[1:] += np.roll(dp[:-1], (x, y), axis=(1, 2))
    t = math.comb(len(A), 16)
    X, Y = np.indices((16, 16))
    scores = []
    for a, b in dirs:
        h = a*X + b*Y
        p = [int(dp[16][h % m == 0].sum()) for m in (2, 4, 8, 16)]
        scores.append(192*p[3] - 48*p[2] - 12*p[1] - 3*p[0] - t)
    N = int(dp[16, 0, 0])
    assert sum(scores) == 3072*N
    ids = list(range(24))
    means = []
    for m in (2, 4, 8, 16):
        groups = {}
        for i in ids:
            a, b = dirs[i]
            key = (0, a % m) if i < 16 else (1, b % m)
            groups.setdefault(key, []).append(i)
        assert len({len(v) for v in groups.values()}) == 1
        ids = min(groups.values(), key=lambda v: sum(scores[i] for i in v))
        means.append((sum(scores[i] for i in ids), len(ids)))
    print("control:", len(A), "points; N =", N, "chosen direction =", dirs[ids[0]],
          "M0..M3 as (numerator,denominator) =", means[::-1], flush=True)

core = [(x, y) for y in (0, 1) for x in range(16)]
check_chain(core)
check_chain(core + [(0, 2)])

# First exhaustive tranche: normalized height profiles occupying <=3 classes mod 8.
# Also test whether a cancelling height occupancy forces all horizontal sums,
# regardless of which squarefree horizontal row sets realize that profile.
work = Path(tempfile.mkdtemp(prefix="harborth16-"))
source = work / "sieve.cpp"
source.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using I = int64_t;
using Poly = array<array<I,8>,17>;
using H = array<int,16>;
using B = array<int,8>;
const I T = 1166803110;
I C[34][34], offset;
int rowmin[17][17][4], moduli[] = {2,4,8,16};
int limitSupport;
B base{};
H h{};
vector<int> rs, cs;
vector<vector<int>> us;
vector<vector<array<I,17>>> factors;
vector<Poly> lo, hi;
vector<pair<int,int>> stabilizer;
struct Counts {
    I bases=0, cuts=0, leaves=0, neg=0, eq=0, forced=0, left=0;
    I bymax[17]{};
} countBySupport[9];
ofstream out;

int rot(int v,int d) {return ((v<<d)|(v>>(16-d)))&65535;}

void init() {
    C[0][0]=1;
    for(int n=1;n<=33;n++) for(int k=0;k<=n;k++)
        C[n][k]=(k?C[n-1][k-1]:0)+C[n-1][k];
    assert(C[33][16]==T);
    for(auto &a:rowmin) for(auto &b:a) for(int &v:b) v=17;
    vector<array<uint16_t,17>> sums(65536);
    sums[0][0]=1;
    for(int mask=0;mask<65536;mask++){
        int c=__builtin_popcount((unsigned)mask);
        if(mask){
            int d=__builtin_ctz((unsigned)mask), p=mask&(mask-1);
            for(int k=0;k<=c;k++)
                sums[mask][k]=sums[p][k]|(k?rot(sums[p][k-1],d):0);
        }
        for(int k=0;k<=c;k++){
            unsigned v=sums[mask][k];
            for(int j=3;j>=0;j--){
                int m=moduli[j];
                v=(v|(v>>m))&((1u<<m)-1);
                rowmin[c][k][j]=min(rowmin[c][k][j],__builtin_popcount(v));
            }
        }
    }
}

bool forced(){
    if(*max_element(h.begin(),h.end())<=8) return false; // d=2 bound cannot force
    vector<pair<int,int>> rows;
    for(int y=0;y<16;y++) if(h[y]) rows.emplace_back(h[y],y);
    sort(rows.rbegin(),rows.rend());
    vector<int> tail(rows.size()+1);
    for(int i=(int)rows.size()-1;i>=0;i--) tail[i]=tail[i+1]+rows[i].first;
    auto rec=[&](auto &&self,int i,int k,int s,array<int,4> gains)->bool{
        if(!k){
            if(s&15) return false;
            for(int j=0;j<4;j++) if(gains[j]<moduli[j]-1) return false;
            return true;
        }
        if(i==(int)rows.size() || k>tail[i]) return false;
        auto [c,y]=rows[i];
        for(int a=max(0,k-tail[i+1]);a<=min(k,c);a++){
            auto z=gains;
            for(int j=0;j<4;j++) z[j]+=rowmin[c][a][j]-1;
            if(self(self,i+1,k-a,s+a*y,z)) return true;
        }
        return false;
    };
    return rec(rec,0,16,0,{});
}

void visit(int i,const Poly &p){
    auto &ct=countBySupport[rs.size()];
    I lower=0;
    for(int k=0;k<=16;k++) for(int s=0;s<8;s++){
        I v=s?-p[k][s]:p[k][s];
        lower+=v*(v<0?hi[i]:lo[i])[16-k][(-s)&7];
    }
    if(96*lower+offset>0){ct.cuts++;return;}
    if(i==(int)rs.size()){
        ct.leaves++;
        for(auto [a,b]:stabilizer){
            H q{};
            for(int y=0;y<16;y++) q[(a*y+b)&15]=h[y];
            if(q<h) return;
        }
        I score=96*p[16][0]+offset;
        assert(score<=0);
        if(score<0) ct.neg++; else ct.eq++;
        if(forced()){ct.forced++;return;}
        ct.left++;
        ct.bymax[*max_element(h.begin(),h.end())]++;
        for(int v:h) out<<v<<' ';
        out<<score<<'\n';
        return;
    }
    int r=rs[i], c=cs[i];
    for(int u:us[i]){
        h[r]=u;h[r+8]=c-u;
        const auto &f=factors[i][u];
        Poly q{};
        for(int a=0;a<=min(c,16);a++) if(f[a])
            for(int k=0;k+a<=16;k++) for(int s=0;s<8;s++){
                int t=s+r*a;
                q[k+a][t&7]+=((t&8)?-f[a]:f[a])*p[k][s];
            }
        visit(i+1,q);
    }
    h[r]=h[r+8]=0;
}

void process(){
    stabilizer.clear();
    for(int a=1;a<16;a+=2) for(int b=0;b<16;b++){
        B q{};
        for(int r=0;r<8;r++) q[(a*r+b)&7]=base[r];
        if(q<base) return;
        if(q==base) stabilizer.emplace_back(a,b);
    }
    rs.clear();cs.clear();us.clear();factors.clear();
    for(int r=0;r<8;r++) if(base[r]) rs.push_back(r);
    sort(rs.begin(),rs.end(),[](int a,int b){return base[a]>base[b];});
    int L=rs.size();
    countBySupport[L].bases++;
    Poly dp{};dp[0][0]=1;
    for(int r:rs){
        int c=base[r];
        cs.push_back(c);us.emplace_back();factors.emplace_back(c+1);
        for(int j=0;j<c;j++) for(int k=16;k>0;k--) for(int s=0;s<8;s++)
            dp[k][(s+r)&7]+=dp[k-1][s];
        for(int u=max(0,c-16);u<=min(c,16);u++){
            us.back().push_back(u);
            auto &f=factors.back()[u];
            for(int a=0;a<=min(c,16);a++) for(int b=0;b<=min(c-u,a);b++)
                f[a]+=(b&1?-1:1)*C[c-u][b]*C[u][a-b];
        }
    }
    I p8=dp[16][0],p4=p8+dp[16][4],p2=p4+dp[16][2]+dp[16][6];
    offset=48*p8-12*p4-3*p2-T;
    lo.assign(L+1,{});hi.assign(L+1,{});
    lo[L][0][0]=hi[L][0][0]=1;
    for(int i=L-1;i>=0;i--){
        bool first=true;
        for(int u:us[i]){
            Poly low{},high{};
            for(int a=0;a<=min(cs[i],16);a++){
                I f=factors[i][u][a];
                if(!f) continue;
                for(int k=0;k+a<=16;k++) for(int s=0;s<8;s++){
                    int t=s+rs[i]*a;
                    I v=(t&8)?-f:f;
                    low[k+a][t&7]+=v*(v<0?hi[i+1]:lo[i+1])[k][s];
                    high[k+a][t&7]+=v*(v<0?lo[i+1]:hi[i+1])[k][s];
                }
            }
            for(int k=0;k<=16;k++) for(int s=0;s<8;s++){
                if(first || low[k][s]<lo[i][k][s]) lo[i][k][s]=low[k][s];
                if(first || high[k][s]>hi[i][k][s]) hi[i][k][s]=high[k][s];
            }
            first=false;
        }
    }
    Poly one{};one[0][0]=1;
    visit(0,one);
}
void gen(int i,int rem,int nz){
    if(rem>32*(8-i) || nz>limitSupport || (nz==limitSupport && rem)) return;
    if(i==8){if(!rem) process();return;}
    for(int v=0;v<=min(32,rem);v++){
        base[i]=v;gen(i+1,rem-v,nz+(v!=0));
    }
}
int main(int argc,char **argv){
    limitSupport=atoi(argv[1]);out.open(argv[2]);init();gen(0,33,0);
    for(int i=1;i<=limitSupport;i++){
        auto &c=countBySupport[i];
        cout<<"mod8_support="<<i<<" coarse_orbits="<<c.bases
            <<" positive_interval_cuts="<<c.cuts<<" nonpositive_labeled_splits="<<c.leaves
            <<" negative_orbits="<<c.neg<<" equality_orbits="<<c.eq
            <<" Kneser_forced="<<c.forced<<" remaining="<<c.left<<"\n  by_max_row:";
        for(int m=1;m<=16;m++) if(c.bymax[m]) cout<<" "<<m<<":"<<c.bymax[m];
        cout<<"\n";
    }
}
''')
compiler = shutil.which("g++") or shutil.which("clang++")
assert compiler, "A C++17 compiler is needed for this exhaustive tranche."
exe = work / "sieve"
subprocess.run([compiler, "-O3", "-std=c++17", str(source), "-o", str(exe)], check=True)
survivors = work / "support3.txt"
subprocess.run([str(exe), "3", str(survivors)], check=True, timeout=220)
print("workspace:", work)
with survivors.open() as f:
    print("first remaining profiles (16 counts, then M0):", [s.strip() for _, s in zip(range(4), f)])
```
