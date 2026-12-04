```python
# Complete the three-exceptional-pair case: the exceptions form a triangle,
# and the fourth layer has three parity-coset-stable bridges to the triangle.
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
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using P=array<int,2>;
using C=array<unsigned char,16>;
using U=uint64_t;
using Clock=chrono::steady_clock;
constexpr int W=6; // (9^3 + 3^3)/2 = 378 bridge tuples
int pc[64],sm[64][64],shifted[4096][6],canon[4096],keyv[4096],tr[4096][4];
int dv[64][9],best[64],domdiag[64][9],effect[64][64][9];
signed char gap[64][64][64];
vector<int> ds,all,reps,stab;
vector<C> bridges;
unsigned char extm[16][16][384];
U outpos[16][16][W],inpos[16][64][7][W];
C tri{},base{},arc{},reach{};
int prof[16],opt[4],sel[4],ord[4],nv;
const signed char *off[16];
long long triangles,cutpass,live,leaves;

int rot(int a,int k){return ((a<<k)|(a>>(6-k)))&63;}
int negm(int a){
    int b=0;
    for(int k=0;k<6;k++) if(a>>k&1) b|=1<<((6-k)%6);
    return b;
}
int par(int a){return (a&21 ? 1:0)+(a&42 ? 2:0);}
int expand(int p){return (p&1 ? 21:0)|(p&2 ? 42:0);}
int id(int a,int b){return 64*a+b;}

// All inequalities strict; eliminate two variables with x3=1, then
// intersect the remaining open rational bounds on x2 with x2>0.
bool strict4(const int q[4][4]){
    bool ones=true,dead=true;
    for(int i=0;i<4;i++){
        if(max({q[i][0],q[i][1],q[i][2],q[i][3]})<=0) return false;
        if(q[i][0]+q[i][1]+q[i][2]+q[i][3]<=0) ones=false;
        if(q[0][i]+q[1][i]+q[2][i]+q[3][i]>0) dead=false;
    }
    if(ones || dead) return ones;
    int z[10][3],n=0;
    for(int i=0;i<4;i++) if(q[i][0]<=0){
        for(int k=0;k<3;k++) z[n][k]=q[i][k+1];
        n++;
        if(q[i][0]<0) for(int j=0;j<4;j++) if(q[j][0]>0){
            for(int k=0;k<3;k++) z[n][k]=q[j][0]*q[i][k+1]-q[i][0]*q[j][k+1];
            n++;
        }
    }
    long long ln=0,ld=1,un=0,ud=0;
    auto bound=[&](int b,int c){
        if(!b) return c>0;
        if(b>0){
            if((-c)*ld>ln*b){ln=-c;ld=b;}
        }else if(!ud || c*ud<un*(-b)){un=c;ud=-b;}
        return !ud || ln*ud<un*ld;
    };
    for(int i=0;i<n;i++) if(z[i][0]<=0){
        if(!bound(z[i][1],z[i][2])) return false;
        if(z[i][0]<0) for(int j=0;j<n;j++) if(z[j][0]>0)
            if(!bound(z[j][0]*z[i][1]-z[i][0]*z[j][1],
                      z[j][0]*z[i][2]-z[i][0]*z[j][2])) return false;
    }
    return true;
}

bool visit(int dep){
    int q[4][4],d[4];
    for(int i=0;i<4;i++) d[i]=sel[i]<0 ? 0:ds[sel[i]];
    for(int i=0;i<4;i++) for(int j=0;j<4;j++){
        int c=4*i+j;
        q[i][j]=i==j ? (sel[i]<0 ? best[reach[c]]:dv[reach[c]][sel[i]])
                      : off[c][d[i]|d[j]];
    }
    if(dep==nv) leaves++;
    if(!strict4(q)) return false;
    if(dep==nv){
        printf("HIT");
        for(int i=0;i<4;i++) for(int j=0;j<4;j++)
            printf(" %d",i==j ? d[i]:arc[4*i+j]);
        puts("");
        return true;
    }
    int i=ord[dep];
    for(int b=opt[i];b;b&=b-1){
        sel[i]=__builtin_ctz((unsigned)b);
        if(visit(dep+1)) return true;
    }
    sel[i]=-1;
    return false;
}

bool root(int h){
    int q[4][4];
    for(int c=0;c<16;c++){
        arc[c]=tri[c]|bridges[h][c];
        reach[c]=base[c]|extm[c][prof[c]][h];
        q[c/4][c%4]=c%5 ? 2*pc[arc[c]]-pc[reach[c]] : best[reach[c]];
    }
    if((cutpass+live)%32749==0){
        for(int i=0;i<4;i++) for(int j=0;j<4;j++){
            int t=arc[4*i+j];
            for(int k=0;k<4;k++) t|=sm[arc[4*i+k]][arc[4*k+j]];
            assert(t==reach[4*i+j]);
        }
    }
    if(!strict4(q)) return false;
    live++;nv=0;
    for(int i=0;i<4;i++){
        int dom[9],keep=0;
        for(int e=0;e<9;e++){
            int b=domdiag[reach[5*i]][e];
            for(int j=0;j<4;j++) if(j!=i){
                int c=4*i+j,g=4*j+i;
                b &= effect[arc[c]][reach[c]][e] & effect[arc[g]][reach[g]][e];
            }
            dom[e]=b;
        }
        for(int e=0;e<9;e++){
            bool keepit=true;
            for(int b=dom[e]&~(1<<e);b;b&=b-1){
                int f=__builtin_ctz((unsigned)b);
                if(f<e || !(dom[f]>>e&1)){keepit=false;break;}
            }
            if(keepit) keep|=1<<e;
        }
        assert(keep);
        opt[i]=keep;
        if(keep&(keep-1)){sel[i]=-1;ord[nv++]=i;}
        else sel[i]=__builtin_ctz((unsigned)keep);
    }
    sort(ord,ord+nv,[](int a,int b){
        return __builtin_popcount((unsigned)opt[a])<__builtin_popcount((unsigned)opt[b]);
    });
    for(int i=0;i<4;i++) for(int j=0;j<4;j++) if(i!=j){
        int c=4*i+j,a=arc[c],t=reach[c];
        for(int v:{i,j}){
            int common=63;
            for(int b=opt[v];b;b&=b-1) common&=sm[a][ds[__builtin_ctz((unsigned)b)]];
            t|=common;
        }
        off[c]=gap[a][t];
    }
    return visit(0);
}

bool triangle(int p,int q,int r){
    triangles++;
    tri[1]=p/64;tri[4]=p%64;
    tri[2]=q/64;tri[8]=q%64;
    tri[6]=r/64;tri[9]=r%64;
    const U *b[16]={};
    for(int i=0;i<3;i++){
        int s=(i+1)%3,t=(i+2)%3;
        prof[4*i+3]=par(tri[4*i+s])+4*par(tri[4*i+t]);
        prof[12+i]=par(tri[4*s+i])+4*par(tri[4*t+i]);
        b[4*i+3]=outpos[4*i+3][prof[4*i+3]];
        b[12+i]=outpos[12+i][prof[12+i]];
        for(int j=0;j<3;j++){
            int c=4*i+j,a=tri[c];
            for(int k=0;k<3;k++) a|=sm[tri[4*i+k]][tri[4*k+j]];
            base[c]=a;
            if(i!=j) b[c]=inpos[c][a][pc[tri[c]]];
        }
    }
    for(int w=0;w<W;w++){
        U a=b[1][w],c=b[2][w],d=b[3][w],e=b[4][w],f=b[6][w],g=b[7][w],
          h=b[8][w],j=b[9][w],k=b[11][w],l=b[12][w],m=b[13][w],n=b[14][w];
        // Strong connectivity of positive upper entries: a sink cut in
        // a strict matrix yields a strict restriction on <=3 layers.
        U yes=(a|c|d)&(e|f|g)&(h|j|k)&(l|m|n)
             &(e|h|l)&(a|j|m)&(c|f|n)&(d|g|k)
             &(c|d|f|g)&(a|d|j|k)&(a|c|m|n)
             &(e|g|h|k)&(e|f|l|n)&(h|j|l|m);
        cutpass+=__builtin_popcountll(yes);
        for(;yes;yes&=yes-1) if(root(64*w+__builtin_ctzll(yes))) return true;
    }
    return false;
}

// Global negation is an isomorphism. Global arc reversal also preserves
// the existence of a strict graph in this four-layer search: if Qw>0,
// w>0, the three-layer exclusion forbids Qz>0 for a nonnegative z on
// the boundary. If Qv>=0 and v has a negative coordinate, take
// z=v+t*w with t=max_i(-v_i/w_i)>0. Contradiction. Thus Q is invertible
// with nonnegative inverse, and (Q^T)^(-1)1>0 is strict for the reversed
// graph. Negation composed with arc reversal just swaps all mask pairs.
bool normalized(int p,int q,int r){
    for(int g=0;g<4;g++){
        int x=tr[p][g],y=tr[q][g],z=tr[r][g];
        if(canon[x]!=p){if(canon[x]<p) return false;continue;}
        if(canon[y]!=q){if(canon[y]<q) return false;continue;}
        for(int i=0;i<6;i++) if(shifted[x][i]==p)
        for(int j=0;j<6;j++) if(shifted[y][j]==q)
            if(shifted[z][(6+j-i)%6]<r) return false;
    }
    return true;
}

int main(){
    vector<int> keys;
    for(int a=0;a<64;a++){
        pc[a]=__builtin_popcount((unsigned)a);
        if(!(a&negm(a))) ds.push_back(a);
        for(int b=0;b<64;b++){
            for(int k=0;k<6;k++) if(b>>k&1) sm[a][b]|=rot(a,k);
            int i=id(a,b);
            for(int k=0;k<6;k++) shifted[i][k]=id(rot(a,k),rot(b,(6-k)%6));
            canon[i]=*min_element(shifted[i],shifted[i]+6);
            tr[i][0]=i;tr[i][1]=id(b,a);
            tr[i][2]=id(negm(a),negm(b));tr[i][3]=id(negm(b),negm(a));
            if(a&negm(b)) continue;
            if(rot(a,2)==a && rot(b,2)==b){stab.push_back(i);continue;}
            all.push_back(i);
            if(i==canon[i]) reps.push_back(i);
        }
    }
    assert(ds.size()==9 && stab.size()==9 && all.size()==720);
    for(int i:all){
        keyv[i]=canon[i];
        for(int j:tr[i]) keyv[i]=min(keyv[i],canon[j]);
        if(i==keyv[i]) keys.push_back(i);
    }
    for(int t=0;t<64;t++){
        best[t]=-7;
        for(int e=0;e<9;e++){
            int d=ds[e];dv[t][e]=2*pc[d]-pc[t|d|sm[d][d]];
            best[t]=max(best[t],dv[t][e]);
        }
        for(int e=0;e<9;e++) for(int f=0;f<9;f++)
            if(dv[t][f]>=dv[t][e]) domdiag[t][e]|=1<<f;
        for(int a=0;a<64;a++){
            for(int d=0;d<64;d++) gap[a][t][d]=2*pc[a]-pc[t|sm[a][d]];
            for(int e=0;e<9;e++) for(int f=0;f<9;f++)
                if(!(sm[a][ds[f]]&~(t|sm[a][ds[e]]))) effect[a][t][e]|=1<<f;
        }
    }
    for(int a:stab) for(int b:stab) for(int c:stab){
        array<int,3> v={a,b,c},u={shifted[a][1],shifted[b][1],shifted[c][1]};
        if(u<v) continue; // shift the hub only
        C h{};
        for(int i=0;i<3;i++){h[4*i+3]=v[i]/64;h[12+i]=v[i]%64;}
        bridges.push_back(h);
    }
    assert(bridges.size()==378);
    for(int h=0;h<(int)bridges.size();h++){
        const C &v=bridges[h];
        for(int i=0;i<3;i++){
            int s=(i+1)%3,t=(i+2)%3;
            for(int j=0;j<3;j++){
                int c=4*i+j,z=sm[v[4*i+3]][v[12+j]];
                extm[c][0][h]=z;
                if(i==j) continue;
                for(int m=0;m<64;m++) for(int n=0;n<=6;n++)
                    if(2*n>pc[m|z]) inpos[c][m][n][h/64]|=U(1)<<(h%64);
            }
            extm[15][0][h]|=sm[v[12+i]][v[4*i+3]];
            for(int f=0;f<16;f++){
                int a=expand(f%4),b=expand(f/4);
                int o=4*i+3,n=12+i;
                extm[o][f][h]=v[o]|sm[a][v[4*s+3]]|sm[b][v[4*t+3]];
                extm[n][f][h]=v[n]|sm[v[12+s]][a]|sm[v[12+t]][b];
                for(int c:{o,n}) if(2*pc[v[c]]>pc[extm[c][f][h]])
                    outpos[c][f][h/64]|=U(1)<<(h%64);
            }
        }
    }
    auto start=Clock::now();
    int finished=0,remain=720;
    long long sav[4]={};
    // Permuting three triangle vertices realizes all permutations of its
    // unordered edges. Compare only invariant keys to order those edges.
    for(int key:keys){
        for(int p:reps) if(keyv[p]==key)
        for(int q:reps) if(keyv[q]>=key){
            if(Clock::now()-start>chrono::seconds(250)) goto done;
            for(int r:all) if(keyv[r]>=keyv[q] && normalized(p,q,r))
                if(triangle(p,q,r)) return 0;
        }
        finished++;
        for(int p:all) remain-=keyv[p]==key;
        sav[0]=triangles;sav[1]=cutpass;sav[2]=live;sav[3]=leaves;
    }
    done:
    printf("MISS for completed least keys %d/%zu; remaining named pair types %d\n",
           finished,keys.size(),remain);
    printf("Normalized triangles %lld, bridge tuples %lld, strong upper %lld, "
           "feasible strong upper %lld, exact leaves %lld\n",
           sav[0],378*sav[0],sav[1],sav[2],sav[3]);
    printf("New named assignments, fixed exceptional triangle: %lld\n",
           (720LL*720*720-1LL*remain*remain*remain)*4782969LL);
    if(finished==(int)keys.size()) puts("All three-nonstable-edge triangles exhausted.");
    else printf("First unfinished least key: %d\n",keys[finished]);
}
"""
with tempfile.TemporaryDirectory() as td:
    exe = str(pathlib.Path(td)/"triangle")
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
    S = [set().union(*(F[u] for u in fv))-fv-{v} for v,fv in enumerate(F)]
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
    assert min(x)>0
    x = x.applyfunc(lambda t:t/sp.gcd_list(list(x)))
    gaps = [sum(x[u//6] for u in fv)-sum(x[u//6] for u in sv)
            for fv,sv in zip(F,S)]
    assert min(gaps)>0
    print("Explicit Q, integer weights, all 24 gaps:",Q.tolist(),list(x),gaps)
```
