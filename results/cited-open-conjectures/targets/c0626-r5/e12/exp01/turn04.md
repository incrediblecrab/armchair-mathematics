```python
import base64
import pathlib
import struct
import subprocess
import tempfile
import zlib
from math import comb
import numpy as np

data = "c-mt(V7kflnIRAi85r0jz+4Cfa--nfn@m7%8ITKu3=C|-3^1J_6>K65pOGK{lLZ@W"
cases = {}
for r, parent, *extra in struct.iter_unpack("<B7H", zlib.decompress(base64.b85decode(data))):
    cases[r, parent] = [3**i for i in range(r)] + extra[:12-r]
assert len(cases) == 6 and all(len(H) == 12 for H in cases.values())

src = r"""
#include <algorithm>
#include <cstdint>
#include <iostream>
using namespace std;
constexpr int N=2187, W=(N+63)/64;
using U=uint64_t;
static uint16_t A[N][N], negv[N];
static int F[16][N];
static bool P[5][N];
static U shiftP[5][N][W];

U after(int i) {return (i%64==63) ? 0 : (~U(0) << (1+i%64));}

bool search(int rank,int parent,int lim,int anchor) {
    const int nw=(lim+63)/64;
    const U last=lim%64 ? ((U(1)<<(lim%64))-1) : ~U(0);
    long long edges=0, two_more=0, nonemptyQ=0;
    for(int a=(anchor<0 ? 1 : anchor); a<(anchor<0 ? lim : anchor+1); ++a) {
        if(!P[1][a]) continue;
        for(int b=(anchor<0 ? a+1 : 1); b<lim; ++b) {
            int t=A[a][b];
            if(b==a || !P[1][b] || !P[2][t]) continue;
            ++edges;
            // In an unanchored solution a<b<c<d. With a fixed, order only b<c<d.
            U C[W]={};
            int nc=0;
            for(int w=b/64;w<nw;++w) {
                U z=shiftP[1][0][w] & shiftP[2][a][w] & shiftP[2][b][w] & shiftP[3][t][w];
                if(w==b/64) z &= after(b);
                if(w==a/64) z &= ~(U(1)<<(a%64));
                if(w==nw-1) z &= last;
                C[w]=z;
                nc+=__builtin_popcountll(z);
            }
            if(nc<2) continue;
            ++two_more;
            bool hasQ=false;
            for(int w=0;w<nw && !hasQ;++w) {
                U z=shiftP[2][0][w] & shiftP[3][a][w] & shiftP[3][b][w] & shiftP[4][t][w];
                hasQ=(z & (w==nw-1 ? last : ~U(0)))!=0;
            }
            if(!hasQ) continue;
            ++nonemptyQ;
            // Search d in C intersect (Q-c). Requiring d>c removes the diagonal exactly.
            for(int i=b/64;i<nw;++i) for(U bits=C[i];bits;bits&=bits-1) {
                int c=64*i+__builtin_ctzll(bits);
                int ac=A[a][c], bc=A[b][c], tc=A[t][c];
                for(int w=i;w<nw;++w) {
                    U z=C[w] & shiftP[2][c][w] & shiftP[3][ac][w]
                             & shiftP[3][bc][w] & shiftP[4][tc][w];
                    if(w==i) z &= after(c);
                    if(z) {
                        cout<<"HIT "<<rank<<" "<<parent<<" "<<a<<" "<<b<<" "<<c<<" "
                            <<64*w+__builtin_ctzll(z)<<endl;
                        return true;
                    }
                }
            }
        }
    }
    cout<<"CLOSED rank="<<rank<<" parent="<<parent
        <<" mode="<<(anchor<0 ? "inside" : "outside-anchored")
        <<" compatible_ab="<<edges<<" with_two_ordered_extensions="<<two_more
        <<" also_nonempty_Q="<<nonemptyQ<<" completions=0"<<endl;
    return false;
}

int main() {
    for(int i=0;i<N;++i) {
        for(int j=0;j<N;++j) A[i][j]=3*A[i/3][j/3]+(i%3+j%3)%3;
        negv[i]=A[i][i];
    }
    int r,parent,H[12];
    while(cin>>r>>parent) {
        for(int &h:H) cin>>h;
        for(auto& row:F) fill(row,row+N,0);
        F[0][0]=1;
        for(int h:H) for(int copy=0;copy<2;++copy)
            for(int j=15;j>0;--j) for(int s=0;s<N;++s)
                F[j][s]+=F[j-1][A[s][negv[h]]];
        if(F[14][0] || F[15][0]) return 2;
        long long bin=1;
        for(int j=0;j<=15;++j) {
            long long mass=0; for(int x:F[j]) mass+=x;
            if(mass!=bin) return 3;
            bin=bin*(24-j)/(j+1);
        }
        for(int j=1;j<=4;++j) {
            for(int x=0;x<N;++x) P[j][x]=!F[14-j][negv[x]] && !F[15-j][negv[x]];
            for(int s=0;s<N;++s) {
                fill(shiftP[j][s],shiftP[j][s]+W,0);
                for(int x=0;x<N;++x) if(P[j][A[s][x]]) shiftP[j][s][x/64]|=U(1)<<(x%64);
            }
        }
        if(search(r,parent,r==7?N:729,-1)) return 0;
        if(r==6 && search(r,parent,N,729)) return 0;
    }
    cout<<"ALL_RESIDUALS_CLOSED"<<endl;
}
"""
with tempfile.TemporaryDirectory() as td:
    path = pathlib.Path(td)
    (path / "scan.cpp").write_text(src)
    subprocess.run(["c++", "-O3", "-std=c++17", "scan.cpp", "-o", "scan"], cwd=td, check=True)
    records = "".join(" ".join(map(str, (r, parent, *H)))+"\n" for (r, parent), H in cases.items())
    run = subprocess.run(["./scan"], cwd=td, input=records, capture_output=True, text=True,
                         check=True, timeout=245)
print(run.stdout, end="")
for line in run.stdout.splitlines():
    if not line.startswith("HIT "):
        continue
    r, parent, *singles = map(int, line.split()[1:])
    terms = [v for h in cases[r, parent] for v in (h, h)] + [0, *singles]
    assert len(terms) == 29 and len(set([0, *singles])) == 5
    # Independent indexed recurrence, with a separate trit implementation and fresh table.
    powers = 3**np.arange(7)
    digits = np.arange(2187)[:, None] // powers % 3
    F = np.zeros((16, 2187), dtype=np.int64)
    F[0, 0] = 1
    for h in terms:
        perm = ((digits - digits[h]) % 3) @ powers
        old = F.copy()
        F[1:] = old[1:] + old[:-1, perm]
    assert F[15].sum() == comb(29, 15)
    print("29 terms, least-significant trit first:", terms)
    print("Indexed F(15,0):", int(F[15, 0]))
    assert F[15, 0] == 0
```
