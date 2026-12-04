```python
# Use the other subgroup of Z/6: project to Z/3 with fibers of size two.
# Full fibers may always project to arcs. Singleton fibers may also
# project from a chosen set of source layers to its complement: no
# two successive quotient arcs can then both come from singleton fibers.
import itertools as it
import math
import pathlib
import shutil
import subprocess
import tempfile

import numpy as np

# First check every four-layer Z/3 quotient, INCLUDING internal arcs.
# This enumeration does not assume the previous three-layer exclusion.
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using P=array<int,2>;
int pc[8],ng[8],rt[8][3],sm[8][8],cid[64],A[4][4],T[4][4];
int D[3]={0,2,4},opts[4],orderV[4],sel[4],nv;
vector<P> pairs,reps;
long long roots,passes,leaves;

// Normalize x3=1. Eliminate x0, including the strict lower bound 0;
// then eliminate x1 in the same way and compare open bounds on x2.
bool strict(const int q[4][4]){
    bool ones=true,dead=true;
    for(int i=0;i<4;i++){
        int r=0,c=0;bool pos=false;
        for(int j=0;j<4;j++){r+=q[i][j];c+=q[j][i];pos|=q[i][j]>0;}
        if(!pos)return false;
        if(r<=0)ones=false;if(c>0)dead=false;
    }
    if(ones||dead)return ones;
    int z[10][3],n=0;
    for(int i=0;i<4;i++)if(q[i][0]<=0){
        for(int k=0;k<3;k++)z[n][k]=q[i][k+1];
        n++;
        if(q[i][0]<0)for(int j=0;j<4;j++)if(q[j][0]>0){
            for(int k=0;k<3;k++)
                z[n][k]=q[j][0]*q[i][k+1]-q[i][0]*q[j][k+1];
            n++;
        }
    }
    int ln=0,ld=1,un=0,ud=0;
    auto bound=[&](int b,int c){
        if(!b)return c>0;
        if(b>0){
            if((-c)*ld>ln*b){ln=-c;ld=b;}
        }else if(!ud || c*ud<un*(-b)){un=c;ud=-b;}
        return !ud || ln*ud<un*ld;
    };
    for(int i=0;i<n;i++)if(z[i][0]<=0){
        if(!bound(z[i][1],z[i][2]))return false;
        if(z[i][0]<0)for(int j=0;j<n;j++)if(z[j][0]>0)
            if(!bound(z[j][0]*z[i][1]-z[i][0]*z[j][1],
                      z[j][0]*z[i][2]-z[i][0]*z[j][2]))return false;
    }
    return true;
}

bool visit(int dep){
    int q[4][4];
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        if(i==j){
            // A nonempty internal mask is {1} or {2}; with its
            // self-sum it reaches both nonzero offsets. Thus Qii=0.
            q[i][i]=sel[i]==0 ? -pc[T[i][i]]:0;
        }else{
            int a=A[i][j],d=max(0,sel[i])|max(0,sel[j]);
            q[i][j]=2*pc[a]-pc[T[i][j]|sm[a][d]];
        }
    }
    if(dep==nv)leaves++;
    if(!strict(q))return false;
    if(dep==0)passes++;
    if(dep==nv){
        printf("HIT");
        for(int i=0;i<4;i++)for(int j=0;j<4;j++)printf(" %d",i==j?sel[i]:A[i][j]);
        puts("");return true;
    }
    int i=orderV[dep];
    for(int b=opts[i];b;b&=b-1){
        sel[i]=D[__builtin_ctz((unsigned)b)];
        if(visit(dep+1))return true;
    }
    sel[i]=-1;return false;
}

bool root(){
    // Any layer can be the central one. Choose a layer whose sorted
    // triple of directed incident pair orbits is lexicographically least.
    array<int,3> hub={cid[8*A[0][1]+A[1][0]],cid[8*A[0][2]+A[2][0]],
                      cid[8*A[0][3]+A[3][0]]};
    for(int i=1;i<4;i++){
        array<int,3> v;int n=0;
        for(int j=0;j<4;j++)if(i!=j)v[n++]=cid[8*A[i][j]+A[j][i]];
        sort(v.begin(),v.end());if(v<hub)return false;
    }
    roots++;nv=0;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        int t=A[i][j];
        for(int k=0;k<4;k++)t|=sm[A[i][k]][A[k][j]];
        T[i][j]=t;
    }
    for(int i=0;i<4;i++){
        assert(!(T[i][i]&1));
        if(!T[i][i]){sel[i]=0;continue;} // empty dominates both nonempty internals
        int dom[3]={};
        for(int e=0;e<3;e++)for(int f=0;f<3;f++){
            if(!f && e)continue;
            bool ok=true;
            for(int j=0;j<4;j++)if(j!=i){
                int a=A[i][j],b=A[j][i];
                if(sm[a][D[f]]&~(T[i][j]|sm[a][D[e]]))ok=false;
                if(sm[b][D[f]]&~(T[j][i]|sm[b][D[e]]))ok=false;
            }
            if(ok)dom[e]|=1<<f;
        }
        int keep=0;
        for(int e=0;e<3;e++){
            bool ok=true;
            for(int f=0;f<3;f++)if(e!=f && (dom[e]>>f&1))
                if(f<e || !(dom[f]>>e&1))ok=false;
            if(ok)keep|=1<<e;
        }
        assert(keep);
        opts[i]=keep;
        if(keep&(keep-1)){sel[i]=-1;orderV[nv++]=i;}
        else sel[i]=D[__builtin_ctz((unsigned)keep)];
    }
    return visit(0);
}
void setpair(int i,int j,P p){A[i][j]=p[0];A[j][i]=p[1];}
int main(){
    for(int a=0;a<8;a++){
        pc[a]=__builtin_popcount((unsigned)a);
        for(int k=0;k<3;k++){
            rt[a][k]=((a<<k)|(a>>(3-k)))&7;
            if(a>>k&1)ng[a]|=1<<((3-k)%3);
        }
        for(int b=0;b<8;b++)for(int k=0;k<3;k++)if(b>>k&1)sm[a][b]|=rt[a][k];
    }
    for(int a=0;a<8;a++)for(int b=0;b<8;b++)if(!(a&ng[b])){
        int c=8*a+b;
        for(int k=1;k<3;k++)c=min(c,8*rt[a][k]+rt[b][3-k]);
        cid[8*a+b]=c;
        pairs.push_back({a,b});if(c==8*a+b)reps.push_back({a,b});
    }
    assert(pairs.size()==27 && reps.size()==11);
    for(P p:reps)for(P q:reps)if(p<=q)for(P r:reps)if(q<=r){
        setpair(0,1,p);setpair(0,2,q);setpair(0,3,r);
        for(P x:pairs)for(P y:pairs)for(P z:pairs){
            setpair(1,2,x);setpair(1,3,y);setpair(2,3,z);
            if(root())return 0;
        }
    }
    printf("MISS Z/3; canonical cross roots %lld; feasible root uppers %lld; tested leaves %lld\n",
           roots,passes,leaves);
}
"""
with tempfile.TemporaryDirectory() as td:
    exe = str(pathlib.Path(td)/"mod3")
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],
                   text=True,input=src,check=True)
    out = subprocess.check_output([exe],text=True)
print(out,end="")
if out.startswith("HIT"):
    import sympy as sp
    A = sp.Matrix(4,4,list(map(int,out.split()[1:])))
    F = [{3*j+h for j,h in it.product(range(4),range(3))
          if int(A[i,j])>>((h-g)%3)&1} for i,g in it.product(range(4),range(3))]
    assert all(v not in fv and all(v not in F[u] for u in fv) for v,fv in enumerate(F))
    S = [set().union(*(F[u] for u in fv))-fv-{v} for v,fv in enumerate(F)]
    Q = sp.Matrix(4,4,lambda i,j:sum((u in F[3*i])-(u in S[3*i])
                                     for u in range(3*j,3*j+3)))
    C=sp.eye(4).col_join(Q);x=sp.zeros(4,1)
    for inds in it.combinations(range(8),3):
        m=C[list(inds),:]
        v=sp.Matrix([(-1)**k*m[:,[j for j in range(4) if j!=k]].det() for k in range(4)])
        for w in (v,-v):
            if min(C*w)>=0:x+=w
    assert min(x)>0
    x=x.applyfunc(lambda t:t/sp.gcd_list(list(x)))
    gaps=[sum(x[u//3] for u in fv)-sum(x[u//3] for u in sv) for fv,sv in zip(F,S)]
    assert min(gaps)>0
    print("Z/3 masks, weights, explicit gaps:",A.tolist(),list(x),gaps)
    raise SystemExit
print("Z/3 named assignments represented:",27**6*3**4)

pc=int.bit_count
def neg(a):
    return sum(1<<(-g%6) for g in range(6) if a>>g&1)
def add(a,b):
    r=0
    for g in range(6):
        if b>>g&1:r|=((a<<g)|(a>>(6-g)))&63
    return r
ds=[d for d in range(64) if not d&neg(d)]
ori=np.array([[int(not(a&neg(b))) for b in range(64)] for a in range(64)],dtype=np.int64)
sm=[[add(a,b) for b in range(64)] for a in range(64)]
f3=[9,18,36]
f2=[21,42]

def check(a,r,fib,threshold,scale,diag):
    # L denotes the quotient two-step parities/residues, NOT including
    # direct arcs unless independently reached. Every fiber in L is
    # completely reached in the original. No diagonal L may contain 0.
    J=sum(1<<k for k,m in enumerate(fib) if pc(a&m)>=threshold)
    for L in range(1<<len(fib)):
        if diag and L&1:continue
        lift=sum(m for k,m in enumerate(fib) if L>>k&1)
        if 2*pc(a)-pc(r|lift)>scale*(2*pc(J)-pc(J|L)):
            return False
    return True

ep=list(it.combinations(range(4),2))
def coverage(scale,also_parity):
    selfok=[check(d,d|sm[d][d],f3,2,scale,True) and
            (not also_parity or check(d,d|sm[d][d],f2,2,1,True)) for d in ds]
    opts=list(it.product([i for i in range(9) if selfok[i]],repeat=4))
    # mode 0 = full fibers only. mode 1 = all nonempty fibers,
    # used only on arcs from chosen source layers to their complement.
    flags=np.zeros((9,9,2,64),dtype=np.int64)
    for i,d in enumerate(ds):
        for j,e in enumerate(ds):
            for a in range(64):
                r=a|sm[a][d|e]
                if also_parity and not check(a,r,f2,2,1,False):continue
                for active in range(2):
                    flags[i,j,active,a]=check(a,r,f3,2-active,scale,False)
    assert np.all(flags[:,:,0,:]<=flags[:,:,1,:])
    N=np.zeros((2,2,9,9),dtype=np.int64)
    for i,j in it.product(range(9),repeat=2):
        N[:,:,i,j]=flags[i,j]@ori@flags[j,i].T
    # Classify by S = precisely the layers with an outgoing cell failing
    # the passive test. These layers must be sources. If ANY source set
    # works, S works: moving an unforced source outside only adds options
    # to the forced sources, and the moved source passes passively.
    dist=[]
    for k in range(5):
        tot=0
        for t in range(k+1):
            # Inclusion-exclusion: force t of the k named sources to pass
            # passively on all outgoing cells, without treating them as targets.
            mat=[N[int(t<=i<k<=j),int(t<=j<k<=i)].tolist() for i,j in ep]
            subtotal=sum(math.prod(m[d[i]][d[j]] for m,(i,j) in zip(mat,ep)) for d in opts)
            tot+=(-1)**t*math.comb(k,t)*subtotal
        dist.append(math.comb(4,k)*tot)
    assert min(dist)>=0
    return dist

for scale in (1,2):
    dist=coverage(scale,False)
    both=coverage(scale,True)
    assert all(a>=b for a,b in zip(dist,both))
    print("Z/3 cut projection, scale",scale,"excluded by #forced sources:",dist)
    print("Total",sum(dist),"; also passing parity common-scale-1 test",sum(both),
          "; outside that previous unit-scale test",sum(dist)-sum(both))
```
