```python
import os
import shutil
import subprocess
import tempfile

# Exhaust all multiplicity patterns, not just three-weight families. Carry the
# height vector and its parity mask down the partition tree so each added
# nonunit weight costs one vector subtraction and two XORs.
source = r"""
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
using namespace std;

constexpr int M = 100;
int N, q[M], F[M][M], h[M][M];
uint64_t mask0[M], mask1[M];
long long nodes=0, tested=0, poly=0, shape=0, local=0, effectiveShape=0;
int bestAbs=1000000, bestDef=1000000;
auto beginTime=chrono::steady_clock::now();

void status(const char *label) {
    printf("%s N=%d tested=%lld polynomial=%lld polynomial_with_shape=%lld "
           "shape_and_globally_effective=%lld locally_effective_zeros=%lld\n",
           label,N,tested,poly,shape,effectiveShape,local);
    fflush(stdout);
}
void arr(const char *label,const int *a,int len) {
    printf(" %s=[",label);
    for(int i=0;i<len;i++) printf("%s%d",i?",":"",a[i]);
    printf("]");
}
void check(int n,int s) {
    int D=n+s-1;
    int A[M+6]={}, B[M+6]={}, T[M+6]={}, U[M+6]={};
    for(int k=0;k<N;k++) ++A[h[n][k]];
    bool possible=false;
    for(int x=1;x+2<=D;x++){
        int d=A[x-1], b=A[x], c=A[x+1], e=A[x+2];
        if(2*d-e>=3*b+2*c && 2*e-d>=2*b+3*c) {possible=true; break;}
    }
    if(!possible) return;
    ++shape;
    for(int i=0;i<=D;i++) B[i]=A[i]-(i?B[i-1]:0);
    if(B[D]!=0) abort();
    for(int i=0;i<D;i++){
        int z=B[i];
        T[i]+=z; T[i+1]+=3*z; T[i+2]+=8*z; T[i+3]+=3*z; T[i+4]+=z;
        U[i+1]+=3*z; U[i+2]+=2*z; U[i+3]+=3*z;
    }
    int len=D+4, defect=0;
    for(int i=0;i<len;i++) defect=max({defect,-T[i],-U[i]});
    effectiveShape+=defect==0;
    bool localObject=false;
    for(int x=1;x+2<=D;x++){
        int d=A[x-1], b=A[x], c=A[x+1], e=A[x+2], m=x+2;
        if(2*d-e<3*b+2*c || 2*e-d<2*b+3*c || U[m]<=0) continue;
        int distance=abs(T[m]);
        if(distance==0 && U[m-1]>=0 && U[m+1]>=0) localObject=true;
        if(distance<bestAbs || (distance==bestAbs && defect<bestDef)) {
            bestAbs=distance; bestDef=defect;
            printf("RECORD N=%d ones=%d m=%d T_m=%d U_m=%d U_neighbors=(%d,%d) "
                   "global_defect=%d B_x=%d shape=(%d,%d,%d,%d)",
                   N,s,m,T[m],U[m],U[m-1],U[m+1],defect,B[x],d,b,c,e);
            arr("nonunits",q,n); printf("\n"); fflush(stdout);
        }
        if(!distance && !defect){
            // Recompute the certificate independently via the residue sum,
            // then use the two character numerators rather than the T,U kernels.
            int A2[M+6]={}, id[M+6]={}, sig[M+6]={};
            for(int k=0;k<N;k++){
                int z=s*k;
                for(int j=0;j<n;j++) z+=k*q[j]%N;
                if(z%N) abort();
                ++A2[z/N];
            }
            for(int i=0;i<=D;i++){
                if(A[i]!=A2[i]) abort();
                id[i]+=A2[i]; id[i+1]+=5*A2[i]; id[i+2]+=5*A2[i]; id[i+3]+=A2[i];
                sig[i]+=B[i]; sig[i+2]+=6*B[i]; sig[i+4]+=B[i];
            }
            for(int i=0;i<len;i++)
                if(id[i]!=T[i]+U[i] || sig[i]!=T[i]-U[i]) abort();
            printf("HIT N=%d ones=%d dimension=%d m=%d id_m=%d sigma_m=%d",
                   N,s,D+3,m,id[m],sig[m]);
            arr("nonunits",q,n); arr("A",A,D+1); arr("T",T,len); arr("U",U,len);
            printf("\n"); fflush(stdout); exit(0);
        }
    }
    local+=localObject;
}
void visit(int n,int rem,int upper,int distinct,int g,uint64_t p0,uint64_t p1){
    if((++nodes&262143)==0 &&
       chrono::duration<double>(chrono::steady_clock::now()-beginTime).count()>240) {
        status("PARTIAL"); exit(0);
    }
    if(distinct>=3 && (rem || g==1)){
        ++tested;
        if(2*(__builtin_popcountll(p0)+__builtin_popcountll(p1))==N){
            ++poly; check(n,rem);
        }
    }
    for(int w=min(rem,upper);w>=2;--w){
        if(distinct+(n==0 || q[n-1]!=w)+(w-2)<3) break;
        q[n]=w;
        for(int k=0;k<N;k++) h[n+1][k]=h[n][k]-F[w][k];
        visit(n+1,rem-w,w,distinct+(n==0 || q[n-1]!=w),gcd(g,w),
              p0^mask0[w],p1^mask1[w]);
    }
}
int main(){
    for(N=56;N<=98;N+=2){
        memset(mask0,0,sizeof(mask0)); memset(mask1,0,sizeof(mask1));
        uint64_t p0=0,p1=0;
        for(int k=0;k<N;k++){
            h[0][k]=k;
            if(k&1) (k<64?p0:p1)|=uint64_t(1)<<(k%64);
            for(int w=2;w<=N;w++){
                F[w][k]=k*w/N;
                if(F[w][k]&1) (k<64?mask0[w]:mask1[w])|=uint64_t(1)<<(k%64);
            }
        }
        visit(0,N,N,0,0,p0,p1);
        status("COMPLETE");
    }
}
"""
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler:
    with tempfile.TemporaryDirectory() as d:
        exe = os.path.join(d, "enumerate")
        subprocess.run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                       input=source, text=True, check=True)
        subprocess.run([exe], check=True, timeout=260)
else:
    # Still examine the exact dip and alternating sum in the two polynomial
    # shape records, and exhaust every one-coordinate perturbation at fixed N.
    from collections import Counter
    from math import gcd
    stats = Counter()
    best = None
    for N, base in [(50, [2,4,4,5,7,13]), (256, [10,10,10,13,18,29,52,57])]:
        seen = set()
        for i in range(len(base)+1):
            rest = base[:i]+base[i+1:]
            for w in range(1,N-sum(rest)+1):
                q = tuple(sorted(rest+([w] if w>1 else [])+[1]*(N-sum(rest)-(w if w>1 else 0))))
                if q in seen or gcd(*q)!=1:
                    continue
                seen.add(q)
                A = [0]*len(q)
                mult = Counter(q)
                for k in range(N):
                    A[k-sum(r*(k*a//N) for a,r in mult.items())]+=1
                stats["tested"]+=1
                B = []
                for a in A:
                    B.append(a-(B[-1] if B else 0))
                if B.pop():
                    continue
                stats["polynomial"]+=1
                def conv(kernel):
                    v = [0]*(len(B)+len(kernel)-1)
                    for j,z in enumerate(B):
                        for l,c in enumerate(kernel):
                            v[j+l]+=c*z
                    return v
                T,U=conv([1,3,8,3,1]),conv([0,3,2,3,0])
                for x in range(1,len(A)-2):
                    d,b,c,e=A[x-1:x+3]
                    if min(2*d-e-3*b-2*c,2*e-d-2*b-3*c)<0:
                        continue
                    stats["shape_degrees"]+=1
                    m=x+2
                    if U[m]>0:
                        score=(abs(T[m]),-min(0,*T,*U))
                        if best is None or score<best[0]:
                            best=(score,N,dict(mult),m,T[m],U[m],U[m-1],U[m+1])
                        if score==(0,0):
                            print("HIT",N,dict(mult),m,A,T,U)
    print("Perturbation counts and closest:",stats,best)
```
