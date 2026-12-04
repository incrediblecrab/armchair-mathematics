```python
# Exhaust all three Z/6 layers, now with no coset restrictions.
import itertools
import pathlib
import shutil
import subprocess
import tempfile
import numpy as np

source = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;

int pc[64], ss[64][64], diagv[64][64], best[64];
signed char offval[64][64][64];
vector<int> choices[64], ds;
int A[3][3], retmask[3], d[3];
const signed char *off[3][3];
long long tested[4], passed[4];

int rot(int a,int k){return ((a<<k)|(a>>(6-k)))&63;}
int negmask(int a){
    int b=0;
    for(int k=0;k<6;k++) if((a>>k)&1) b|=1<<((6-k)%6);
    return b;
}
int canon(int a,int b){
    int m=4096;
    for(int k=0;k<6;k++) m=min(m,64*rot(a,k)+rot(b,(6-k)%6));
    return m;
}

// Exact strict Fourier-Motzkin elimination. Normalize x_2=1 and write
// each inequality as a*x_0+b*x_1+c>0. Eliminate x_0 first.
bool strict3(const int q[3][3]){
    bool ones=true;
    for(int i=0;i<3;i++){
        if(max({q[i][0],q[i][1],q[i][2]})<=0) return false;
        if(q[i][0]+q[i][1]+q[i][2]<=0) ones=false;
    }
    if(ones) return true;
    if(q[0][0]+q[1][0]+q[2][0]<=0 &&
       q[0][1]+q[1][1]+q[2][1]<=0 &&
       q[0][2]+q[1][2]+q[2][2]<=0) return false;

    int ln=0, ld=1, un=0, ud=0; // initially x_1>0, no upper bound
    auto impose=[&](int b,int c){
        if(b==0) return c>0;
        if(b>0){
            if((-c)*ld>ln*b){ln=-c; ld=b;}
        }else{
            if(!ud || c*ud<un*(-b)){un=c; ud=-b;}
        }
        return !ud || ln*ud<un*ld;
    };
    for(int i=0;i<3;i++){
        int a=q[i][0], b=q[i][1], c=q[i][2];
        if(a>0) continue;
        // For a=0 retain its inequality. For a<0 combine with x_0>0.
        if(!impose(b,c)) return false;
        if(a<0) for(int j=0;j<3;j++) if(q[j][0]>0){
            if(!impose(q[j][0]*b-a*q[j][1],q[j][0]*c-a*q[j][2])) return false;
        }
    }
    return true;
}

bool visit(int dep){
    int q[3][3];
    for(int i=0;i<3;i++) for(int j=0;j<3;j++){
        if(i==j) q[i][i]=(i<dep ? diagv[retmask[i]][d[i]] : best[retmask[i]]);
        else q[i][j]=off[i][j][d[i]|d[j]];
    }
    tested[dep]++;
    if(!strict3(q)) return false;
    passed[dep]++;
    if(dep==3){
        printf("HIT");
        for(int i=0;i<3;i++) for(int j=0;j<3;j++)
            printf(" %d",i==j ? d[i] : A[i][j]);
        puts("");
        return true;
    }
    for(int e:choices[retmask[dep]]){
        d[dep]=e;
        if(visit(dep+1)) return true;
    }
    d[dep]=0;
    return false;
}

int main(){
    struct Pair{ int a,b,key; };
    vector<Pair> edges,reps;
    for(int a=0;a<64;a++){
        pc[a]=__builtin_popcount((unsigned)a);
        if(!(a&negmask(a))) ds.push_back(a);
        for(int b=0;b<64;b++){
            for(int k=0;k<6;k++) if((b>>k)&1) ss[a][b]|=rot(a,k);
            if(a&negmask(b)) continue;
            int id=canon(a,b);
            Pair p={a,b,min(id,canon(b,a))};
            edges.push_back(p);
            if(id==64*a+b) reps.push_back(p);
        }
    }
    assert(ds.size()==9 && edges.size()==729 && reps.size()==130);
    for(int t=0;t<64;t++){
        best[t]=-7;
        for(int e:ds){
            diagv[t][e]=2*pc[e]-pc[t|e|ss[e][e]];
            best[t]=max(best[t],diagv[t][e]);
        }
        for(int e:ds){
            // Replacing e by a subset f cannot worsen any off-diagonal
            // gap. If the diagonal does not worsen either, omit e.
            bool dominated=false;
            for(int f:ds) if(f!=e && (f&e)==f && diagv[t][f]>=diagv[t][e])
                dominated=true;
            if(!dominated) choices[t].push_back(e);
        }
        for(int a=0;a<64;a++) for(int e=0;e<64;e++)
            offval[a][t][e]=2*pc[a]-pc[t|ss[a][e]];
    }
    // Every permutation of the three unordered pairs is induced by a
    // layer permutation. Sort by a key invariant under endpoint swaps
    // and translations, then normalize 01 and 02 by independent shifts.
    for(Pair p:reps) for(Pair q:reps) if(p.key<=q.key)
    for(Pair r:edges) if(q.key<=r.key){
        A[0][1]=p.a; A[1][0]=p.b;
        A[0][2]=q.a; A[2][0]=q.b;
        A[1][2]=r.a; A[2][1]=r.b;
        for(int i=0;i<3;i++){
            int t=0;
            for(int j=0;j<3;j++) if(i!=j){
                t|=ss[A[i][j]][A[j][i]];
                int k=3-i-j, a=A[i][j];
                off[i][j]=offval[a][a|ss[A[i][k]][A[k][j]]];
            }
            retmask[i]=t;
        }
        if(visit(0)) return 0;
    }
    puts("MISS");
    for(int i=0;i<=3;i++)
        printf("internals fixed %d: tested %lld, upper feasible %lld\n",i,tested[i],passed[i]);
}
"""
with tempfile.TemporaryDirectory() as td:
    exe = str(pathlib.Path(td) / "three_layers")
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc, "No local C++ compiler"
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=source, text=True, check=True)
    result = subprocess.check_output([exe], text=True)
print(result, end="")

if result.startswith("MISS"):
    print("Unrestricted named assignments represented:", 729**3 * 9**3)
else:
    A = np.array(list(map(int, result.split()[1:]))).reshape(3,3)
    F = [{6*j+h for j,h in itertools.product(range(3),range(6))
          if int(A[i,j]) >> ((h-g)%6) & 1}
         for i,g in itertools.product(range(3),range(6))]
    assert all(v not in fv and all(v not in F[u] for u in fv)
               for v,fv in enumerate(F))
    S = [set().union(*(F[u] for u in fv)) - fv - {v} for v,fv in enumerate(F)]
    Q = np.array([[sum((u in F[6*i])-(u in S[6*i]) for u in range(6*j,6*j+6))
                   for j in range(3)] for i in range(3)], dtype=np.int64)
    C = np.vstack((np.eye(3,dtype=np.int64),Q))
    x = np.zeros(3,dtype=np.int64)
    for a,b in itertools.combinations(C,2):
        v = np.cross(a,b)
        for w in (v,-v):
            if np.all(C@w>=0):
                x += w
    gaps = [sum(x[u//6] for u in fv)-sum(x[u//6] for u in sv)
            for fv,sv in zip(F,S)]
    assert min(x)>0 and min(gaps)>0
    print("Explicit Q, integer weights, all 18 gaps:",Q.tolist(),x.tolist(),gaps)
```
