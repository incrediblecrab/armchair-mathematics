```python
# Four Z/6 layers: unrestricted masks on a matching (01 and 23),
# parity-coset unions on the other four pairs, unrestricted internals.
import itertools
import pathlib
import shutil
import subprocess
import tempfile

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;

using Pair = array<int,2>;
int pc[64], plusm[64][64], diagv[64][9], best[64];
int better[64][9], lessEffect[64][64][9];
signed char offval[64][64][64];
vector<int> ds;
int A[4][4], T[4][4], opts[4], ord[4], chosen[4];
const signed char *off[4][4];
long long roots, live, tests[5], passes[5];

int rot(int a,int k){return ((a<<k)|(a>>(6-k)))&63;}
int negmask(int a){
    int r=0;
    for(int k=0;k<6;k++) if(a>>k&1) r|=1<<((6-k)%6);
    return r;
}

// Normalize x3=1. Eliminate x0 and x1 by pairing every strict lower
// bound with every strict upper bound, including the lower bound zero.
bool strict4(const int q[4][4]){
    bool ones=true;
    for(int i=0;i<4;i++){
        if(max({q[i][0],q[i][1],q[i][2],q[i][3]})<=0) return false;
        if(q[i][0]+q[i][1]+q[i][2]+q[i][3]<=0) ones=false;
    }
    if(ones) return true;
    bool killed=true;
    for(int j=0;j<4;j++)
        if(q[0][j]+q[1][j]+q[2][j]+q[3][j]>0) killed=false;
    if(killed) return false;
    int z[10][3], n=0;
    for(int i=0;i<4;i++) if(q[i][0]<=0){
        for(int k=0;k<3;k++) z[n][k]=q[i][k+1];
        n++;
        if(q[i][0]<0) for(int j=0;j<4;j++) if(q[j][0]>0){
            for(int k=0;k<3;k++) z[n][k]=q[j][0]*q[i][k+1]-q[i][0]*q[j][k+1];
            n++;
        }
    }
    long long ln=0,ld=1,un=0,ud=0; // strict bounds on x2
    auto impose=[&](int b,int c){
        if(!b) return c>0;
        if(b>0){
            if((-c)*ld>ln*b){ln=-c;ld=b;}
        }else if(!ud || c*ud<un*(-b)){un=c;ud=-b;}
        return !ud || ln*ud<un*ld;
    };
    for(int i=0;i<n;i++) if(z[i][0]<=0){
        if(!impose(z[i][1],z[i][2])) return false;
        if(z[i][0]<0) for(int j=0;j<n;j++) if(z[j][0]>0){
            if(!impose(z[j][0]*z[i][1]-z[i][0]*z[j][1],
                       z[j][0]*z[i][2]-z[i][0]*z[j][2])) return false;
        }
    }
    return true;
}

bool visit(int dep){
    int q[4][4],d[4];
    for(int i=0;i<4;i++) d[i]=chosen[i]<0 ? 0 : ds[chosen[i]];
    for(int i=0;i<4;i++) for(int j=0;j<4;j++){
        if(i!=j) q[i][j]=off[i][j][d[i]|d[j]];
        else q[i][i]=chosen[i]<0 ? best[T[i][i]] : diagv[T[i][i]][chosen[i]];
    }
    tests[dep]++;
    if(!strict4(q)) return false;
    passes[dep]++;
    if(dep==4){
        printf("HIT");
        for(int i=0;i<4;i++) for(int j=0;j<4;j++) printf(" %d",i==j?d[i]:A[i][j]);
        puts("");
        return true;
    }
    int i=ord[dep];
    for(int bits=opts[i]; bits; bits&=bits-1){
        chosen[i]=__builtin_ctz((unsigned)bits);
        if(visit(dep+1)) return true;
    }
    chosen[i]=-1;
    return false;
}

bool root(){
    int q[4][4];
    for(int i=0;i<4;i++) for(int j=0;j<4;j++){
        int t=A[i][j];
        for(int k=0;k<4;k++) t|=plusm[A[i][k]][A[k][j]];
        T[i][j]=t;
        q[i][j]=i==j ? best[t] : 2*pc[A[i][j]]-pc[t];
    }
    roots++;
    if(!strict4(q)) return false;
    live++;

    // f dominates e at i if replacing e by f never enlarges ANY
    // incident off-diagonal reached set, and gives at least as large
    // a diagonal gap. This comparison works for every other internal
    // choice because its contribution is unioned into the reached set.
    for(int i=0;i<4;i++){
        int dom[9];
        for(int e=0;e<9;e++){
            int b=better[T[i][i]][e];
            for(int j=0;j<4;j++) if(i!=j){
                b &= lessEffect[A[i][j]][T[i][j]][e];
                b &= lessEffect[A[j][i]][T[j][i]][e];
            }
            dom[e]=b;
        }
        int keep=0;
        for(int e=0;e<9;e++){
            bool ok=true;
            for(int bits=dom[e] & ~(1<<e);bits;bits&=bits-1){
                int f=__builtin_ctz((unsigned)bits);
                if(!(dom[f]>>e&1) || f<e){ok=false;break;}
            }
            if(ok) keep|=1<<e;
        }
        assert(keep);
        opts[i]=keep; ord[i]=i; chosen[i]=-1;
    }
    sort(ord,ord+4,[](int a,int b){
        return __builtin_popcount((unsigned)opts[a])<__builtin_popcount((unsigned)opts[b]);
    });
    for(int i=0;i<4;i++) for(int j=0;j<4;j++) if(i!=j){
        int a=A[i][j], forced=T[i][j];
        for(int u:{i,j}){
            int common=63;
            for(int bits=opts[u];bits;bits&=bits-1)
                common&=plusm[a][ds[__builtin_ctz((unsigned)bits)]];
            forced|=common;
        }
        off[i][j]=offval[a][forced];
    }
    return visit(0);
}

int main(){
    vector<Pair> freep, stable;
    for(int a=0;a<64;a++){
        pc[a]=__builtin_popcount((unsigned)a);
        if(!(a&negmask(a))) ds.push_back(a);
        for(int b=0;b<64;b++){
            for(int k=0;k<6;k++) if(b>>k&1) plusm[a][b]|=rot(a,k);
            if(a&negmask(b)) continue;
            if(rot(a,2)==a && rot(b,2)==b) stable.push_back({a,b});
            Pair low={a,b};
            for(int k=0;k<6;k++){
                int c=rot(a,k),d=rot(b,(6-k)%6);
                low=min({low,Pair{c,d},Pair{d,c}});
            }
            if(low==Pair{a,b}) freep.push_back(low);
        }
    }
    assert(ds.size()==9 && stable.size()==9);
    for(int t=0;t<64;t++){
        best[t]=-7;
        for(int e=0;e<9;e++){
            int d=ds[e];
            diagv[t][e]=2*pc[d]-pc[t|d|plusm[d][d]];
            best[t]=max(best[t],diagv[t][e]);
        }
        for(int e=0;e<9;e++) for(int f=0;f<9;f++)
            if(diagv[t][f]>=diagv[t][e]) better[t][e]|=1<<f;
        for(int a=0;a<64;a++){
            for(int d=0;d<64;d++) offval[a][t][d]=2*pc[a]-pc[t|plusm[a][d]];
            for(int e=0;e<9;e++) for(int f=0;f<9;f++)
                if(!(plusm[a][ds[f]] & ~(t|plusm[a][ds[e]])))
                    lessEffect[a][t][e]|=1<<f;
        }
    }
    vector<array<Pair,4>> bridges;
    for(Pair a:stable) for(Pair b:stable) for(Pair c:stable) for(Pair d:stable){
        array<Pair,4> v={a,b,c,d},w=v;
        // Common shift of layers 2,3 toggles all bridge parities.
        for(auto &p:w) for(auto &e:p) e=rot(e,1);
        if(v<=w) bridges.push_back(v);
    }
    // The matching pairs may be swapped; within each, independently
    // exchange endpoints and normalize by translating one endpoint.
    for(Pair p:freep) for(Pair q:freep) if(p<=q){
        A[0][1]=p[0];A[1][0]=p[1];A[2][3]=q[0];A[3][2]=q[1];
        for(auto &v:bridges){
            for(int i=0;i<2;i++) for(int j=2;j<4;j++){
                Pair b=v[2*i+j-2];A[i][j]=b[0];A[j][i]=b[1];
            }
            if(root()) return 0;
        }
    }
    puts("MISS");
    printf("free pair types %zu, bridge tuples %zu, roots %lld, upper feasible %lld\n",
           freep.size(),bridges.size(),roots,live);
    for(int i=0;i<=4;i++) printf("fixed %d: tested %lld passed %lld\n",i,tests[i],passes[i]);
}
"""
with tempfile.TemporaryDirectory() as td:
    exe = str(pathlib.Path(td)/"four")
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],
                   text=True,input=src,check=True)
    out = subprocess.check_output([exe],text=True)
print(out,end="")
if out.startswith("MISS"):
    print("Named assignments represented (fixed matching):",729**2 * 9**8)
else:
    import sympy as sp
    A = sp.Matrix(4,4,list(map(int,out.split()[1:])))
    F = [{6*j+h for j,h in itertools.product(range(4),range(6))
          if int(A[i,j]) >> ((h-g)%6) & 1}
         for i,g in itertools.product(range(4),range(6))]
    assert all(v not in fv and all(v not in F[u] for u in fv)
               for v,fv in enumerate(F))
    S = [set().union(*(F[u] for u in fv)) - fv - {v} for v,fv in enumerate(F)]
    Q = sp.Matrix(4,4,lambda i,j: sum((u in F[6*i])-(u in S[6*i])
                                     for u in range(6*j,6*j+6)))
    C = sp.eye(4).col_join(Q)
    x = sp.zeros(4,1)
    for inds in itertools.combinations(range(8),3):
        m = C[list(inds),:]
        v = sp.Matrix([(-1)**k*m[:,[j for j in range(4) if j!=k]].det()
                       for k in range(4)])
        for w in (v,-v):
            if min(C*w)>=0:
                x += w
    x = x.applyfunc(lambda t:t/sp.gcd_list(list(x)))
    gaps = [sum(x[u//6] for u in fv)-sum(x[u//6] for u in sv)
            for fv,sv in zip(F,S)]
    assert min(x)>0 and min(gaps)>0
    print("Explicit Q, integer weights, all 24 gaps:",Q.tolist(),list(x),gaps)
```
