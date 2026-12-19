```python
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if cc is None:
    # Exact first slice without a compiler: all widths one, all contents and gaps.
    from collections import defaultdict, Counter
    from itertools import combinations
    from sympy import Matrix

    fibers = defaultdict(list)

    def visit(word, content, required):
        if len(word) == 9:
            fibers[tuple(content)].append((word, required))
            return
        for j in range(min(9, len(word) + 1)):
            if j and content[j] >= content[j - 1]:
                continue
            bit = (1 << (len(word) - 1)) if word and word[-1] >= j else 0
            content[j] += 1
            visit(word + (j,), content, required | bit)
            content[j] -= 1

    visit((), [0] * 9, 0)
    stats = Counter()
    for mu, entries in fibers.items():
        for g in range(256):
            ts = [t for t, r in entries if not r & ~g]
            if len(ts) != 4:
                continue
            stats["four"] += 1
            dist = lambda a, b: 2 * sum(x != y for x, y in zip(a, b))
            gram2 = Matrix(3, 3, lambda i, j: dist(ts[0], ts[i+1])
                           + dist(ts[0], ts[j+1]) - dist(ts[i+1], ts[j+1]))
            if not gram2.det():
                continue
            stats["independent_four"] += 1
            for i in range(8):
                if not g >> i & 1:
                    continue
                keep = [t for t in ts if t[i] < t[i+1]]
                if len(keep) != 3:
                    continue
                stats["cuts"] += 1
                d, = set(ts) - set(keep)
                for x in keep:
                    stats["pair_tests"] += 1
                    if all(a < b for a, b in zip(sorted((d[i], x[i])),
                                                  sorted((d[i+1], x[i+1])))):
                        stats["passes"] += 1
                        print("WITNESS unit widths; gap mask, cut index, mu, keep, D, X:",
                              g, i, mu, keep, d, x)
    print("NO_COMPILER; exhaustive unit-width slice:", dict(stats))
else:
    work = Path(tempfile.mkdtemp(prefix="lr9_gapcut_"))
    src, exe = work / "scan.cpp", work / "scan"
    src.write_text(r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using P = array<int,9>;
using U = uint64_t;
struct Edge { int to, row; };
struct Cell { U t[4]{}; int n=0; };
int w[9], lo[8], rad[8], stride_[8], volume, need[256][256];
int delta_[256][256][10];
vector<vector<Edge>> next_[9];
vector<P> part[10];
vector<Cell> grid;
array<long long,9> stats{};
long long types[3][3][3]{};
bool shown[3][3][3]{};

int upper(int r,int j) { return ((r>>4)>0 && (r>>4)<j) + ((r&15)<j); }
int lower(int r,int j) { return ((r>>4)>0 && (r>>4)<=j) + ((r&15)<=j); }
void prepare(int mask) {
    for(int i=0;i<9;i++) w[i]=1+((mask>>i)&1);
    volume=1;
    for(int i=0;i<8;i++) {
        lo[i]=max(0,w[i+1]-w[i]); rad[i]=w[i+1]-lo[i]+1;
        stride_[i]=volume; volume*=rad[i];
    }
    for(auto &p:part) p.clear();
    part[0].push_back(P{});
    for(int i=0;i<9;i++) {
        next_[i].assign(part[i].size(),{});
        map<P,int> ids;
        for(int p=0;p<(int)part[i].size();p++) {
            P old=part[i][p];
            // Right-to-left ballot reading: new copies of j cannot exceed
            // old_count(j-1)-old_count(j), independently for each j>1.
            auto cap=[&](int j){return j==1 ? 2 : old[j-2]-old[j-1];};
            for(int b=1;b<=i+1;b++)
                for(int a=(w[i]==1?0:1);a<=(w[i]==1?0:b);a++) {
                    if(cap(b)<1+(a==b) || (a && a!=b && cap(a)<1)) continue;
                    P q=old; ++q[b-1]; if(a) ++q[a-1];
                    auto it=ids.emplace(q,(int)part[i+1].size());
                    if(it.second) part[i+1].push_back(q);
                    next_[i][p].push_back({it.first->second,16*a+b});
                }
        }
    }
    grid.assign(size_t(volume)*part[9].size(),Cell{});
}
void enumerate_(int i,int p,int last,int s,U word) {
    if(i==9) {
        Cell &c=grid[size_t(p)*volume+s];
        if(c.n<4) c.t[c.n]=word;
        if(c.n<5) ++c.n;
        return;
    }
    for(Edge e:next_[i][p]) {
        int add=i ? (need[last][e.row]-lo[i-1])*stride_[i-1] : 0;
        enumerate_(i+1,e.to,e.row,s+add,(word<<8)|U(e.row));
    }
}
void merge_(Cell &a,const Cell &b) {
    if(a.n==5 || !b.n) return;
    if(a.n+b.n>4) {a.n=5; return;}
    for(int j=0;j<b.n;j++) a.t[a.n++]=b.t[j];
}
// The first row is fixed; the other eight bytes fit in uint64_t.
int row(U t,int i) {return i ? int((t>>(8*(8-i)))&255) : (w[0]==1?1:17);}
int mult(int r,int j) {return ((r>>4)==j)+((r&15)==j);}
bool independent(const Cell &c) {
    array<int,3> v{},normal{}; int rank=0;
    for(int i=1;i<9;i++) {
        int r[4]; for(int k=0;k<4;k++) r[k]=row(c.t[k],i);
        if(r[0]==r[1] && r[0]==r[2] && r[0]==r[3]) continue;
        for(int j=1;j<=i+1;j++) {
            array<int,3> z;
            for(int k=0;k<3;k++) z[k]=mult(r[k+1],j)-mult(r[0],j);
            if(z==array<int,3>{}) continue;
            if(!rank) {v=z;rank=1;}
            else if(rank==1) {
                normal={v[1]*z[2]-v[2]*z[1],v[2]*z[0]-v[0]*z[2],v[0]*z[1]-v[1]*z[0]};
                if(normal!=array<int,3>{}) rank=2;
            } else if(normal[0]*z[0]+normal[1]*z[1]+normal[2]*z[2]) return true;
        }
    }
    return false;
}
void tableau(U t) {
    for(int i=0;i<9;i++) {
        int r=row(t,i); if(i) cout<<'/';
        if(r>>4) cout<<(r>>4);
        cout<<(r&15);
    }
}
void example(int p,int s,int cut,const Cell &keep,U d,int pass) {
    cout<<(pass<0?"EXAMPLE":"WITNESS")<<" widths=";
    for(int x:w) cout<<x;
    cout<<" old_gaps=";
    for(int h=0;h<8;h++) cout<<lo[h]+(s/stride_[h])%rad[h];
    cout<<" cut_1based="<<cut+1<<" mu=";
    for(int x:part[9][p]) cout<<x<<',';
    cout<<" keep=";
    for(int k=0;k<3;k++) {tableau(keep.t[k]);cout<<' ';}
    cout<<" D=";tableau(d);
    if(pass>=0) {cout<<" passing_X=";tableau(keep.t[pass]);}
    cout<<endl;
}
bool scan(int mask) {
    prepare(mask);
    enumerate_(0,0,0,0,0);
    stats[0]++; stats[1]+=volume; stats[2]+=grid.size();
    for(int p=0;p<(int)part[9].size();p++) {
        Cell *a=grid.data()+size_t(p)*volume;
        // A tableau belongs exactly to the upper orthant of its minimum gaps.
        // Disjoint prefix sums, capped at five, retain every word in small fibers.
        for(int h=0;h<8;h++) {
            int st=stride_[h], n=rad[h];
            for(int b=0;b<volume;b+=st*n)
                for(int j=st;j<st*n;j++) merge_(a[b+j],a[b+j-st]);
        }
        for(int s=0;s<volume;s++) {
            Cell &c=a[s]; if(c.n) ++stats[3];
            if(c.n!=4) continue;
            ++stats[4];
            if(!independent(c)) continue;
            ++stats[5];
            for(int h=0;h<8;h++) {
                int digit=(s/stride_[h])%rad[h];
                if(!digit) continue;
                Cell &keep=a[s-stride_[h]];
                if(keep.n!=3) continue;
                ++stats[6];
                int g=lo[h]+digit;
                ++types[w[h]][w[h+1]][g];
                U d=0; int deleted=0;
                for(U t:c.t)
                    if(find(keep.t,keep.t+3,t)==keep.t+3) {d=t;++deleted;}
                if(deleted!=1) abort();
                for(int k=0;k<3;k++) {
                    ++stats[7];
                    U x=keep.t[k]; bool ok=true;
                    for(int j=1;j<=9;j++)
                        if(delta_[row(d,h)][row(d,h+1)][j]+delta_[row(x,h)][row(x,h+1)][j]>2*(g-1)) {
                            ok=false;break;
                        }
                    if(ok) {++stats[8];example(p,s,h,keep,d,k);return true;}
                }
                if(!shown[w[h]][w[h+1]][g]) {
                    shown[w[h]][w[h+1]][g]=true;
                    example(p,s,h,keep,d,-1);
                }
            }
        }
    }
    return false;
}
int main(int argc,char **argv) {
    int start=argc>1?atoi(argv[1]):0, end=argc>2?atoi(argv[2]):512;
    for(int u=0;u<256;u++) for(int l=0;l<256;l++)
        for(int j=1;j<=9;j++) {
            int v=lower(l,j)-upper(u,j);
            delta_[u][l][j]=v;need[u][l]=max(need[u][l],v);
        }
    auto t0=chrono::steady_clock::now();
    int pos=start;
    for(;pos<end;pos++) {
        if(scan(pos)) return 0;
        if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>220) {++pos;break;}
    }
    cout<<"MASK_INTERVAL ["<<start<<','<<pos<<")\n";
    cout<<"widths shapes reachable_content_x_shapes nonempty four independent_four cuts pair_tests passes\n";
    for(auto x:stats) cout<<x<<' ';
    cout<<"\ncut_histogram (upper_width,lower_width,old_gap,count):\n";
    for(int u=1;u<=2;u++) for(int l=1;l<=2;l++) for(int g=1;g<=2;g++)
        if(types[u][l][g]) cout<<u<<' '<<l<<' '<<g<<' '<<types[u][l][g]<<'\n';
    cout<<"NEXT "<<pos<<endl;
    return pos==end ? 0 : 3;
}
''')
    subprocess.run([cc, "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True)
    run = subprocess.run([str(exe)], text=True, stdout=subprocess.PIPE)
    print(run.stdout, end="")
    if run.returncode == 3:
        print("RESUME_EXECUTABLE", exe)
    else:
        run.check_returncode()
        exe.unlink()
        src.unlink()
        os.rmdir(work)
```
