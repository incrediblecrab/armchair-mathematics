```python
# Four Z/6 layers: unrestricted spokes 01,02,03 and parity-coset
# unions on 12,13,23. Search first the cases with a stable spoke:
# together with the previous matching search these cover every placement
# of up to two exceptional pairs. Report only completed spoke families.
import itertools
import pathlib
import shutil
import subprocess
import tempfile

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <tuple>
#include <vector>
using namespace std;
using P=array<int,2>;
using Trip=array<int,3>;
using Clock=chrono::steady_clock;

int pc[64], sums[64][64], diagv[64][9], best[64];
int better[64][9], effect[64][64][9];
signed char offval[64][64][64];
vector<int> ds;
int A[4][4], t[4][4], opts[4], ord[4], sel[4], nvar;
const signed char *off[4][4];
long long roots, live, tests, leaves;

int rot(int a,int k){return ((a<<k)|(a>>(6-k)))&63;}
int negm(int a){
    int b=0;
    for(int k=0;k<6;k++) if(a>>k&1) b|=1<<((6-k)%6);
    return b;
}
P canon(P p){
    P lo=p;
    for(int k=1;k<6;k++) lo=min(lo,P{rot(p[0],k),rot(p[1],6-k)});
    return lo;
}
// Min number of ternary offset orientations changed to make the pair
// constant on each parity class. Invariant under translations/reflection.
int defect(P p){
    int b=negm(p[1]), ans=0;
    for(int m:{21,42}){
        int a0=pc[p[0]&m], b0=pc[b&m];
        ans+=3-max({a0,b0,3-a0-b0});
    }
    return ans;
}

bool strict4(const int q[4][4]){
    bool ones=true;
    for(int i=0;i<4;i++){
        if(max({q[i][0],q[i][1],q[i][2],q[i][3]})<=0) return false;
        if(q[i][0]+q[i][1]+q[i][2]+q[i][3]<=0) ones=false;
    }
    if(ones) return true;
    bool killed=true;
    for(int j=0;j<4;j++) if(q[0][j]+q[1][j]+q[2][j]+q[3][j]>0) killed=false;
    if(killed) return false;
    // Exact strict Fourier-Motzkin elimination with x3=1.
    int z[10][3], n=0;
    for(int i=0;i<4;i++) if(q[i][0]<=0){
        for(int k=0;k<3;k++) z[n][k]=q[i][k+1];
        n++;
        if(q[i][0]<0) for(int j=0;j<4;j++) if(q[j][0]>0){
            for(int k=0;k<3;k++) z[n][k]=q[j][0]*q[i][k+1]-q[i][0]*q[j][k+1];
            n++;
        }
    }
    long long ln=0,ld=1,un=0,ud=0;
    auto impose=[&](int b,int c){
        if(!b) return c>0;
        if(b>0){
            if((-c)*ld>ln*b){ln=-c; ld=b;}
        }else if(!ud || c*ud<un*(-b)){un=c;ud=-b;}
        return !ud || ln*ud<un*ld;
    };
    for(int i=0;i<n;i++) if(z[i][0]<=0){
        if(!impose(z[i][1],z[i][2])) return false;
        if(z[i][0]<0) for(int j=0;j<n;j++) if(z[j][0]>0)
            if(!impose(z[j][0]*z[i][1]-z[i][0]*z[j][1],
                       z[j][0]*z[i][2]-z[i][0]*z[j][2])) return false;
    }
    return true;
}

bool visit(int dep){
    int q[4][4], d[4];
    for(int i=0;i<4;i++) d[i]=sel[i]<0 ? 0 : ds[sel[i]];
    for(int i=0;i<4;i++) for(int j=0;j<4;j++){
        if(i==j) q[i][j]=sel[i]<0 ? best[t[i][i]] : diagv[t[i][i]][sel[i]];
        else q[i][j]=off[i][j][d[i]|d[j]];
    }
    tests++;
    if(dep==nvar) leaves++;
    if(!strict4(q)) return false;
    if(dep==nvar){
        printf("HIT");
        for(int i=0;i<4;i++) for(int j=0;j<4;j++) printf(" %d",i==j?d[i]:A[i][j]);
        puts("");
        return true;
    }
    int i=ord[dep];
    for(int b=opts[i];b;b&=b-1){
        sel[i]=__builtin_ctz((unsigned)b);
        if(visit(dep+1)) return true;
    }
    sel[i]=-1;
    return false;
}

bool root(){
    int q[4][4];
    for(int i=0;i<4;i++) for(int j=0;j<4;j++){
        int r=A[i][j];
        for(int k=0;k<4;k++) if(k!=i && k!=j) r|=sums[A[i][k]][A[k][j]];
        t[i][j]=r;
        q[i][j]=i==j ? best[r] : 2*pc[A[i][j]]-pc[r];
    }
    roots++;
    if(!strict4(q)) return false;
    live++;
    nvar=0;
    for(int i=0;i<4;i++){
        // d_f dominates d_e iff its diagonal is no worse, and every
        // new endpoint it contributes in an incident cross cell was
        // already forced or was contributed by d_e. This is transitive
        // and remains true for every choice at the other three layers.
        int dom[9], keep=0;
        for(int e=0;e<9;e++){
            int b=better[t[i][i]][e];
            for(int j=0;j<4;j++) if(i!=j){
                b &= effect[A[i][j]][t[i][j]][e];
                b &= effect[A[j][i]][t[j][i]][e];
            }
            dom[e]=b;
        }
        for(int e=0;e<9;e++){
            bool ok=true;
            for(int b=dom[e]&~(1<<e);b;b&=b-1){
                int f=__builtin_ctz((unsigned)b);
                if(f<e || !(dom[f]>>e&1)){ok=false;break;}
            }
            if(ok) keep|=1<<e;
        }
        assert(keep);
        opts[i]=keep;
        if(keep&(keep-1)){sel[i]=-1;ord[nvar++]=i;}
        else sel[i]=__builtin_ctz((unsigned)keep);
    }
    sort(ord,ord+nvar,[](int a,int b){
        return __builtin_popcount((unsigned)opts[a])<__builtin_popcount((unsigned)opts[b]);
    });
    for(int i=0;i<4;i++) for(int j=0;j<4;j++) if(i!=j){
        int a=A[i][j], forced=t[i][j];
        for(int u:{i,j}){
            int common=63;
            for(int b=opts[u];b;b&=b-1) common&=sums[a][ds[__builtin_ctz((unsigned)b)]];
            forced|=common;
        }
        off[i][j]=offval[a][forced];
    }
    return visit(0);
}

int main(){
    vector<P> freep,st;
    int orbit[4096]={},idx[4096]={};
    for(int a=0;a<64;a++){
        pc[a]=__builtin_popcount((unsigned)a);
        if(!(a&negm(a))) ds.push_back(a);
        for(int b=0;b<64;b++){
            for(int k=0;k<6;k++) if(b>>k&1) sums[a][b]|=rot(a,k);
            if(a&negm(b)) continue;
            P p={a,b}, c=canon(p);
            orbit[64*c[0]+c[1]]++;
            if(p==c) freep.push_back(p);
            if(rot(a,2)==a && rot(b,2)==b) st.push_back(p);
        }
    }
    assert(ds.size()==9 && freep.size()==130 && st.size()==9);
    sort(freep.begin(),freep.end(),[](P a,P b){
        return make_tuple(defect(a),a)<make_tuple(defect(b),b);
    });
    int N=freep.size(), mirror[130],flex[130];
    for(int i=0;i<N;i++) idx[64*freep[i][0]+freep[i][1]]=i;
    for(int i=0;i<N;i++){
        P p=freep[i],q=canon({negm(p[0]),negm(p[1])});
        mirror[i]=idx[64*q[0]+q[1]];
        // An odd stabilizing translation at a leaf toggles both
        // incident bridge parities, leaving its spoke unchanged.
        flex[i]=0;
        for(int k:{1,3,5})
            if(rot(p[0],k)==p[0] && rot(p[1],6-k)==p[1]) flex[i]=1;
    }
    for(int t=0;t<64;t++){
        best[t]=-7;
        for(int e=0;e<9;e++){
            int d=ds[e];
            diagv[t][e]=2*pc[d]-pc[t|d|sums[d][d]];
            best[t]=max(best[t],diagv[t][e]);
        }
        for(int e=0;e<9;e++) for(int f=0;f<9;f++)
            if(diagv[t][f]>=diagv[t][e]) better[t][e]|=1<<f;
        for(int a=0;a<64;a++){
            for(int d=0;d<64;d++) offval[a][t][d]=2*pc[a]-pc[t|sums[a][d]];
            for(int e=0;e<9;e++) for(int f=0;f<9;f++)
                if(!(sums[a][ds[f]]&~(t|sums[a][ds[e]]))) effect[a][t][e]|=1<<f;
        }
    }
    int ends[3][2]={{0,1},{0,2},{1,2}};
    vector<array<P,3>> bridges[8];
    for(int m=0;m<8;m++) for(P a:st) for(P b:st) for(P c:st){
        array<P,3> v={a,b,c};
        bool ok=true;
        for(int s=m;s && ok;s=(s-1)&m){
            auto w=v;
            for(int e=0;e<3;e++) if(((s>>ends[e][0])^(s>>ends[e][1]))&1)
                for(int &h:w[e]) h=rot(h,1);
            if(w<v) ok=false;
        }
        if(ok) bridges[m].push_back(v);
    }

    auto start=Clock::now();
    int completed=0;
    long long remain=729,savedRoots=0,savedLive=0,savedLeaves=0;
    for(int i=0;i<N;i++){
        for(int j=i;j<N;j++) for(int k=j;k<N;k++){
            if(Clock::now()-start>chrono::seconds(247)) goto done;
            Trip v={i,j,k},w={mirror[i],mirror[j],mirror[k]};
            sort(w.begin(),w.end());
            if(w<v) continue; // global g -> -g, renormalize, permute leaves
            int m=0;
            for(int e=0;e<3;e++){
                P p=freep[v[e]];
                A[0][1+e]=p[0];A[1+e][0]=p[1];
                m|=flex[v[e]]<<e;
            }
            for(const auto &br:bridges[m]){
                for(int e=0;e<3;e++){
                    int u=1+ends[e][0],z=1+ends[e][1];
                    A[u][z]=br[e][0];A[z][u]=br[e][1];
                }
                if(root()) return 0;
            }
        }
        completed=i+1;
        remain-=orbit[64*freep[i][0]+freep[i][1]];
        savedRoots=roots;savedLive=live;savedLeaves=leaves;
    }
    done:
    printf("MISS for completed least-spoke types: %d / %d\n",completed,N);
    printf("Completed canonical roots %lld; feasible root upper matrices %lld; exact leaves %lld\n",
           savedRoots,savedLive,savedLeaves);
    printf("Excluded named assignments: %lld (fixed hub)\n",
           (729LL*729*729-remain*remain*remain)*4782969LL); // 9^7
    if(completed<N)
        printf("First not fully searched: defect %d, canonical pair (%d,%d)\n",
               defect(freep[completed]),freep[completed][0],freep[completed][1]);
    if(completed==N || defect(freep[completed])>0)
        puts("In particular all cases with at least one coset-stable spoke were exhausted.");
}
"""
with tempfile.TemporaryDirectory() as td:
    exe = str(pathlib.Path(td)/"star")
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],
                   text=True,input=src,check=True)
    out = subprocess.check_output([exe],text=True)
print(out,end="")
if out.startswith("HIT"):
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
        v = sp.Matrix([(-1)**h*m[:,[j for j in range(4) if j!=h]].det()
                       for h in range(4)])
        for w in (v,-v):
            if min(C*w)>=0:
                x += w
    assert min(x)>0
    x = x.applyfunc(lambda t:t/sp.gcd_list(list(x)))
    gaps = [sum(x[u//6] for u in fv)-sum(x[u//6] for u in sv)
            for fv,sv in zip(F,S)]
    assert min(gaps)>0
    print("Explicit Q, integer weights, all 24 gaps:",Q.tolist(),list(x),gaps)
```
