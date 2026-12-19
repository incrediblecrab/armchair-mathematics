```python
import base64
import collections
import pathlib
import struct
import subprocess
import tempfile
import zlib
from math import comb
import numpy as np

# Regenerate in this run; print the surviving matrices so no later run needs these files.
src = r"""
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <random>
#include <vector>
using namespace std;
constexpr int N=2187;
static uint16_t plus3[N][N];
static int pw[8],neg3[N],wt[N],tag[N],dig[N][7];
static uint64_t salt[256];
struct Rep {vector<int> rows,supp; vector<unsigned char> mult;};

Rep rep(vector<int> rows) {
    int d=rows.size();
    Rep r; r.rows=rows; r.mult.resize(pw[d]);
    for(int i=0;i<d;++i) ++r.mult[pw[i]];
    for(int j=0;j<7;++j) {
        int c=0;
        for(int i=0;i<d;++i) c+=dig[rows[i]][j]*pw[i];
        ++r.mult[c];
    }
    for(int x=1;x<pw[d];++x) if(r.mult[x]) r.supp.push_back(x);
    return r;
}
bool iso(int i,const Rep& a,const Rep& b,int* im) {
    if(i==(int)a.rows.size()) return true;
    int n=pw[i];
    for(int w:b.supp) {
        if(b.mult[w]!=a.mult[n]||b.mult[neg3[w]]!=a.mult[2*n]) continue;
        bool ok=true;
        for(int x=0;x<n && ok;++x) {
            if(im[x]==w) {ok=false;break;}
            int y=im[n+x]=plus3[im[x]][w],z=im[2*n+x]=plus3[im[x]][neg3[w]];
            ok=b.mult[y]==a.mult[n+x] && b.mult[z]==a.mult[2*n+x];
        }
        if(ok && iso(i+1,a,b,im)) return true;
    }
    return false;
}
int main() {
    pw[0]=1;for(int i=1;i<=7;++i) pw[i]=3*pw[i-1];
    for(int i=0;i<N;++i) {
        for(int j=0;j<N;++j) plus3[i][j]=3*plus3[i/3][j/3]+(i%3+j%3)%3;
        neg3[i]=plus3[i][i];
        for(int j=0;j<7;++j) {
            int a=dig[i][j]=i/pw[j]%3;
            wt[i]+=a; tag[i]+=(a==1?16:(a==2));
        }
    }
    mt19937_64 rng(458871); for(auto& x:salt) x=rng();
    vector<Rep> reps={rep({})};
    for(int d=0;d<7;++d) {
        vector<Rep> next; map<uint64_t,vector<int>> buckets;
        for(auto& par:reps) {
            int tail[N]={},sig[7]={},last[7];
            for(int i=0;i<d;++i) {
                for(int x=0;x<pw[i];++x) {
                    tail[x+pw[i]]=plus3[tail[x]][par.rows[i]];
                    tail[x+2*pw[i]]=plus3[tail[x]][neg3[par.rows[i]]];
                }
                for(int j=0;j<7;++j) sig[j]+=pw[i]*dig[par.rows[i]][j];
            }
            for(int j=0;j<7;++j) {
                last[j]=-1;for(int k=0;k<j;++k) if(sig[j]==sig[k]) last[j]=k;
            }
            uint64_t h0=0;
            for(int x=0;x<pw[d];++x) h0+=salt[tag[x]+tag[tail[x]]];
            for(int v=0;v<N;++v) {
                bool ok=true;
                for(int j=0;j<7;++j) if(last[j]>=0 && dig[v][last[j]]>dig[v][j]) ok=false;
                if(!ok) continue;
                uint64_t h=h0;
                for(int x=0;x<pw[d];++x) {
                    int y=plus3[tail[x]][v],p=wt[x]+1+wt[y],m=wt[neg3[x]]+2+wt[neg3[y]];
                    if(p==14||p==15||m==14||m==15) {ok=false;break;}
                    h+=salt[tag[x]+16+tag[y]]+salt[tag[neg3[x]]+1+tag[neg3[y]]];
                }
                if(!ok) continue;
                auto rows=par.rows; rows.push_back(v);
                Rep r=rep(rows);
                auto& b=buckets[h];
                for(int j:b) {
                    if(r.mult[0]!=next[j].mult[0]||r.supp.size()!=next[j].supp.size()) continue;
                    int im[N]; im[0]=0;
                    if(iso(0,r,next[j],im)) {ok=false;break;}
                }
                if(ok) {b.push_back(next.size());next.push_back(std::move(r));}
            }
        }
        reps.swap(next);
        cout<<d+1<<":"<<reps.size()<<" ";
        if(d==4||d==5) {
            ofstream f("d"+to_string(d+1));
            for(auto& r:reps) {for(int v:r.rows) f<<v<<" ";f<<"\n";}
        }
    }
    cout<<endl;
}
"""
with tempfile.TemporaryDirectory(prefix="egz12_") as tmp:
    path = pathlib.Path(tmp)
    (path / "gen.cpp").write_text(src)
    subprocess.run(["c++", "-std=c++17", "-O3", "gen.cpp", "-o", "gen"], cwd=tmp, check=True)
    subprocess.run(["./gen"], cwd=tmp, check=True)
    levels = {d: np.loadtxt(path / f"d{d}", dtype=int, ndmin=2) for d in (5, 6)}

pw = [3**j for j in range(7)]
add = np.zeros((1, 1), dtype=np.int16)
for p in pw:
    add = np.block([[add + p*((a+b) % 3) for b in range(3)] for a in range(3)])
neg = add.diagonal().copy()

def core_size(sums, edges, degree):
    np.fill_diagonal(edges, False)
    while len(edges):
        keep = edges.sum(axis=1) >= degree
        if keep.all():
            break
        edges = edges[keep][:, keep]
    return len(edges)

cases = collections.Counter()
profiles = collections.defaultdict(collections.Counter)
residual = bytearray()
for d, rows_list in levels.items():
    for idx, rows in enumerate(rows_list):
        extra = list(map(int, neg[rows]))
        r = 7 if d == 5 else 6
        if r == 6:
            zeros = [p for p in pw if np.all(rows // p % 3 == 0)]
            if not zeros:
                continue
            p = zeros[0]
            extra = [x % p + p*(x // (3*p)) for x in extra]
        H = pw[:r] + extra
        n = 3**r
        F = np.zeros((16, n), dtype=np.int32)
        F[0, 0] = 1
        for v in H:
            perm = add[neg[v], :n]
            for _ in range(2):
                F[1:] += F[:-1, perm]
        assert list(F.sum(axis=1)) == [comb(24, j) for j in range(16)]
        assert F[14, 0] == F[15, 0] == 0
        P = np.ones((5, 2187), dtype=bool)
        for j in range(5):
            P[j, :n] = (F[14-j, neg[:n]] == 0) & (F[15-j, neg[:n]] == 0)
        A = np.flatnonzero(P[1, :n])
        A = A[A != 0]
        profiles[r, "inside singles"][len(A)] += 1
        sums = add[A[:, None], A]
        inside = core_size(sums, P[2, sums], 3)
        profiles[r, "inside 3-core"][inside] += 1
        outside = 0
        if r == 6:
            a = 729
            B = np.flatnonzero(P[1] & P[2, add[a]])
            B = B[(B != 0) & (B != a)]
            sums = add[B[:, None], B]
            outside = core_size(sums, P[2, sums] & P[3, add[a, sums]], 2)
            profiles[r, "outside anchored 2-core"][outside] += 1
        cases[r] += 1
        if inside or outside:
            # <B7H: rank, parent index, 12-r extra columns, padding to six extras.
            residual.extend(struct.pack("<B7H", r, idx, *(extra + [0]*(6-len(extra)))))
assert cases == {7: 637, 6: 21}
for key, hist in sorted(profiles.items()):
    print(key, sorted(hist.items()))
print("Residual matrices:", len(residual)//15)
print("DATA", base64.b85encode(zlib.compress(residual, 9)).decode())
```
