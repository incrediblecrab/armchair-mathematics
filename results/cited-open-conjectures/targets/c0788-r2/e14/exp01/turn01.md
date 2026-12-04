```python
from pathlib import Path
import math
import shutil
import subprocess
import tempfile

root = Path(tempfile.gettempdir()) / "harborth18_nine_v1"
root.mkdir(exist_ok=True)
src = root / "score.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using I = int64_t;
using Mask = unsigned;
constexpr Mask ALL = (1u<<18)-1;
constexpr int U[] = {1,5,7,11,13,17};
struct DP { I f[20][18]; };
I choose_[38][38], visited, independent, coupled, leaves, negs, zeros;
int Y[9], c[18], cap, lo, sid;
Mask totals[10][38];
vector<array<int,18>> stab;
vector<pair<I,array<int,18>>> hits;
bool prune = true;
inline Mask rot(Mask m,int b) {
    return ((m<<b)&ALL)|(m>>(18-b));
}
int weight(int s) {
    return 108*(s%18==0)-36*(s%9==0)-24*(s%6==0)
           +8*(s%3==0)-3*(s%2==0)+1;
}
void add(DP &d,int y,int size_after) {
    for(int j=min(19,size_after);j>=1;--j) {
        I *a=d.f[j], *b=d.f[j-1];
        for(int t=0;t<18-y;++t) a[t]+=b[t+y];
        for(int t=18-y;t<18;++t) a[t]+=b[t+y-18];
    }
}
inline I mini(const I *a) {
    return *min_element(a,a+18);
}
inline I pairmin(const I *a,const I *b,int v) {
    I m=INT64_MAX;
    for(int t=0;t<v;++t) m=min(m,a[t]+b[t+18-v]);
    for(int t=v;t<18;++t) m=min(m,a[t]+b[t-v]);
    return m;
}
// v is the total height BEFORE centering. Complementation inside B and
// w(-s)=w(s) turn the proposed pair into F_j(t)+F_{j+1}(t-v).
// The minima for k and q-k agree by complementation.
Mask admissible(const DP &d,int q,Mask possible) {
    int b=37-q;
    const I nil[18]={};
    const I *a[20], *e[20];
    I mult[20], lower=0;
    for(int k=0;k<=q/2;++k) {
        int j=18-k;
        a[k]=(j>=0 && j<=b)?d.f[j]:nil;
        e[k]=(j+1>=0 && j+1<=b)?d.f[j+1]:nil;
        mult[k]=choose_[q][k]*(2*k==q?1:2);
        lower+=mult[k]*(mini(a[k])+mini(e[k]));
    }
    if(lower>0) { ++independent; return 0; }
    // With many possible totals, defer pruning instead of paying for all
    // shifts. This only retains extra branches, never discards a candidate.
    if(__builtin_popcount(possible)>6) return possible;
    Mask keep=0;
    for(Mask z=possible;z;z&=z-1) {
        int v=__builtin_ctz(z);
        I L=0;
        for(int k=0;k<=q/2;++k) L+=mult[k]*pairmin(a[k],e[k],v);
        if(L<=0) keep|=1u<<v;
    }
    coupled+=__builtin_popcount(possible^keep);
    return keep;
}
void record(I score) {
    if(score>0 || *max_element(c,c+18)<lo) return;
    for(const auto &p:stab) {
        for(int i=0;i<18;++i) {
            if(c[p[i]]<c[i]) return;
            if(c[p[i]]>c[i]) break;
        }
    }
    array<int,18> a; copy(c,c+18,a.begin());
    hits.emplace_back(score,a);
    if(score<0) ++negs; else ++zeros;
}
void search(const DP &d,int i,int q,int sum,Mask possible) {
    possible &= rot(totals[i][q],sum);
    if(!possible) return;
    ++visited;
    if(i==7) {
        int y=Y[7],z=Y[8];
        for(int a=max(0,q-cap+1);a<=min(cap-1,q);++a) {
            int b=q-a, v=(sum+a*y+b*z)%18;
            if(!(possible>>v&1u)) continue;
            I s=0;
            for(int j=0;j<=a;++j) for(int k=0;k<=b;++k)
                s+=choose_[a][j]*choose_[b][k]*d.f[18-j-k][(j*y+k*z)%18];
            ++leaves; c[y]=1+a; c[z]=1+b; record(s);
        }
        c[y]=c[z]=1;
        return;
    }
    if(prune && i>=2 && q<=21)
        if(!(possible=admissible(d,q,possible))) return;
    int y=Y[i], top=min(cap-1,q), base=max(0,q-(8-i)*(cap-1));
    DP work=d;
    for(int a=0;a<=top;++a) {
        if(a>=base) {
            c[y]=1+a;
            search(work,i+1,q-a,(sum+a*y)%18,possible);
        }
        if(a!=top) add(work,y,38-q+a);
    }
    c[y]=1;
}
void run_support(int mask) {
    stab.clear(); hits.clear(); fill(c,c+18,0);
    for(int u:U) for(int t=0;t<18;++t) {
        int s=0; array<int,18> p;
        for(int y=0;y<18;++y) {
            p[y]=(u*y+t)%18;
            if(mask>>y&1) s|=1<<p[y];
        }
        if(s==mask) stab.push_back(p);
    }
    // Interleave support heights, to avoid concentrating early prefixes.
    int n=0,sum=0;
    DP d={};
    for(int t=0;t<18;++t) d.f[0][t]=weight(t);
    for(int i=0;i<18;++i) {
        int y=i*7%18;
        if(mask>>y&1) {Y[n++]=y; c[y]=1; add(d,y,n); sum+=y;}
    }
    for(auto &row:totals) fill(row,row+38,0u);
    totals[9][0]=1;
    for(int i=8;i>=0;--i) for(int q=0;q<=28;++q)
        for(int a=0;a<cap && a<=q;++a)
            totals[i][q]|=rot(totals[i+1][q-a],(a*Y[i])%18);
    search(d,0,28,sum%18,ALL);
    sort(hits.begin(),hits.end());
}
int main(int argc,char **argv) {
    cap=atoi(argv[1]); lo=atoi(argv[2]); int secs=atoi(argv[3]);
    string dir=argv[4];
    choose_[0][0]=1;
    for(int n=1;n<=37;++n) {choose_[n][0]=1;
        for(int k=1;k<=n;++k) choose_[n][k]=choose_[n-1][k-1]+choose_[n-1][k];}
    set<int> seen; vector<int> reps;
    for(int m=0;m<1<<18;++m) if(__builtin_popcount((unsigned)m)==9 && !seen.count(m)) {
        reps.push_back(m);
        for(int u:U) {
            Mask s=0;
            for(int y=0;y<18;++y) if(m>>y&1) s|=1u<<(u*y%18);
            for(int t=0;t<18;++t) seen.insert(rot(s,t));
        }
    }
    if(seen.size()!=48620) return 2;
    auto start=chrono::steady_clock::now();
    int done=0,fresh=0;
    for(sid=0;sid<(int)reps.size();++sid) {
        string fn=dir+"/p"+to_string(lo)+"_"+to_string(cap)+"_"+to_string(sid);
        if(ifstream(fn).good()) {++done;continue;}
        run_support(reps[sid]);
        if(sid==0 && cap==5) {
            auto check=hits; prune=false; run_support(reps[sid]); prune=true;
            if(hits!=check) {cerr<<"pruning cross-check failed\n";return 3;}
        }
        ofstream out(fn+".tmp");
        for(const auto &h:hits) {
            out<<h.first;
            for(int x:h.second) out<<' '<<x;
            out<<'\n';
        }
        out.close();
        if(!out || rename((fn+".tmp").c_str(),fn.c_str())) return 4;
        ++done; ++fresh;
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>=secs) break;
    }
    cout<<"support_orbits="<<reps.size()<<" complete="<<done<<" new="<<fresh
        <<" nodes="<<visited<<" independent_positive_nodes="<<independent
        <<" additional_positive_total_shifts="<<coupled<<" full_score_evaluations="<<leaves
        <<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<'\n';
}
''')
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "A C++ compiler is needed for this enumerator"
exe = root / "score"
subprocess.run([cc, "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True)
subprocess.run([str(exe), "5", "5", "215", str(root)], check=True)
files = list(root.glob("p5_5_*"))
scores = [int(line.split()[0]) for p in files for line in p.read_text().splitlines()]
print("checkpoint", root, "max=5 completed supports", len(files),
      "negative", sum(s < 0 for s in scores), "zero", scores.count(0),
      "minimum retained score", min(scores, default=None), flush=True)
if len(files) and len(files) < 510:
    print("first retained profiles [score,c_0,...,c_17]:",
          [l for p in sorted(files) if p.stat().st_size
           for l in p.read_text().splitlines()[:1]][:3])
```
