```python
import math
import pathlib
import shutil
import subprocess
import tempfile

# Extend the SAME conic sieve sparsely above the completed rectangular V.
# Write d=gcd(i,j), I=i/d, J=j/d, E=Ju-Iv, F=Iv^2-Ju^2,
# C=IJ(J-I). For coprime u,v, gcd(E,F) divides C:
# F+uE=Iv(v-u), and the gcds of E with I,v,v-u divide I,J,J-I.
# Put G=gcd(2E,F). The smallest integral seed roots have first root F/G
# and increment multiplier 2E/G. Their common difference on the
# reduced indices 0,I,J is B=4Euv(v-u)/G^2, an integer since gcd(I,J)=1.
# At indices 0,i,j all possible integer differences are B*t^2/d with
# t integral and d | B*t^2. In particular q >= B/d.
#
# Since I/J < u/v < sqrt(I/J), uv(v-u) > C*v^3/(2*J^3).
# Also G <= 2*gcd(E,C), giving
#   q > C*v^3*E / (2*d*J^3*gcd(E,C)^2).
# The two finite loop bounds below follow, first using gcd(E,C)<=C.
src = r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using L=int64_t;
using Z=__int128_t;
using M=__uint128_t;
constexpr int ps[]={23,29,31,37,17,19,41,43,47,53,7,11,13,59,61,67,71,73,79,83,89,97,5,3};
constexpr int P=sizeof(ps)/sizeof(*ps);
int pop(M m){return __builtin_popcountll((uint64_t)m)+__builtin_popcountll((uint64_t)(m>>64));}
L icbrt(Z n){
    L r=(L)cbrtl((long double)n);
    while((Z)(r+1)*(r+1)*(r+1)<=n)++r;
    while((Z)r*r*r>n)--r;
    return r;
}
L isqrt(Z n){
    L r=(L)sqrtl((long double)n);
    while((Z)(r+1)*(r+1)<=n)++r;
    while((Z)r*r>n)--r;
    return r;
}
int main(int argc,char**argv){
    L V=atoll(argv[1]), T=atoll(argv[2]);
    L pairs=0,seeds=0,survivors=0,winners=0,maxv=0;
    int target=atoi(argv[3]);
    const M window=((M)1<<57)-1;
    array<array<int,100>,P> inv{};
    for(int z=0;z<P;z++)for(int k=1;k<ps[z];k++){
        int b=1;while(b*k%ps[z]!=1)++b; inv[z][k]=b;
    }
    for(int j=2;j<=9;j++)for(int i=1;i<j;i++){
        int d=gcd(i,j), I=i/d,J=j/d,C=I*J*(J-I);
        array<array<M,100>,P> masks{};
        for(int z=0;z<P;z++){
            int p=ps[z];bool sq[100]={};
            for(int k=0;k<p;k++)sq[k*k%p]=true;
            for(int r=0;r<=p;r++){
                L u=r==p?1:r,v=r==p?0:1;
                L X=i*v*v-j*u*u,D=j*u-i*v;
                L A=(X%p)*(X%p),q=4*D*u*v*(v-u)%p;
                for(int k=j-56;k<=56;k++)
                    if(sq[((A+k*q)%p+p)%p])masks[z][r]|=(M)1<<(56+k);
            }
        }
        Z K=(Z)2*d*J*J*J*T;
        L emax=(K*C-1)/((Z)(V+1)*(V+1)*(V+1));
        for(L E=1;E<=emax;E++){
            L h=gcd(E,(L)C);
            Z num=K*h*h-1;
            if(num<(Z)(V+1)*(V+1)*(V+1)*C*E)continue;
            L vmax=icbrt(num/(C*E)),v0=V+1;
            while((I*v0+E)%J)++v0;
            for(L v=v0;v<=vmax;v+=J){
                L u=(I*v+E)/J,F=I*v*v-J*u*u;
                if(F<=0||gcd(u,v)!=1)continue;
                ++pairs;
                L G=gcd(2*E,F);
                Z numB=(Z)4*E*u*v*(v-u);
                if(numB>(Z)d*T*G*G)continue;
                if(numB%((Z)G*G))return 2;
                L B=numB/((Z)G*G),t=1;
                while((B%d)*t*t%d)++t;
                Z diff=(Z)B*t*t/d;
                if(diff>T)continue;
                ++seeds;maxv=max(maxv,v);
                M mask=~(M)0;
                for(int z=0;z<P;z++){
                    int p=ps[z],r=v%p?(u%p)*inv[z][v%p]%p:p;
                    mask&=masks[z][r];
                    if(z>=3&&pop(mask)<target)break;
                }
                if(pop(mask)<target)continue;
                bool possible=false;
                for(int s=j-56;s<=0&&!possible;s++)
                    possible=pop((mask>>(56+s))&window)>=target;
                if(!possible)continue;
                ++survivors;
                L x=(F/G)*t,q=(L)diff;
                M exact=0;
                for(int k=j-56;k<=56;k++){
                    Z y=(Z)x*x+(Z)q*k;
                    if(y<0)continue;
                    L r=isqrt(y);if((Z)r*r==y)exact|=(M)1<<(k+56);
                }
                if(exact&~mask)return 3;
                for(int s=j-56;s<=0;s++){
                    M hits=(exact>>(56+s))&window;
                    if(pop(hits)<target)continue;
                    ++winners;
                    if(target>=13){
                        cout<<"CANDIDATE i j u v s first_seed_root q: "
                            <<i<<" "<<j<<" "<<u<<" "<<v<<" "<<s<<" "<<x<<" "<<q;
                        for(int k=0;k<57;k++)if((hits>>k)&1)
                            cout<<" "<<k<<":"<<isqrt((Z)x*x+(Z)(k+s)*q);
                        cout<<endl;
                    }
                    break;
                }
            }
        }
    }
    cout<<"V T target pairs seeds survivors winners max_sparse_v: "
        <<V<<" "<<T<<" "<<target<<" "<<pairs<<" "<<seeds<<" "<<survivors
        <<" "<<winners<<" "<<maxv<<endl;
}
'''
with tempfile.TemporaryDirectory() as tmp:
    path = pathlib.Path(tmp)
    (path/"s.cpp").write_text(src)
    exe = str(path/"s")
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-march=native",
                    "-std=c++17", str(path/"s.cpp"), "-o", exe], check=True)

    # Independent rectangular audit of the sparse generator, including a
    # positive-control target. Here v^3 < 2*d*J^3*T <= 2*9^3*T.
    V, T, target = 32, 10000, 5
    seeds = winners = maxv = 0
    for v in range(V+1, 246):
        for u in range(1, v):
            if math.gcd(u,v) != 1:
                continue
            for j in range(2, 10):
                for i in range(1, j):
                    D, X = j*u-i*v, i*v*v-j*u*u
                    if min(D,X) <= 0:
                        continue
                    G = math.gcd(2*D,X)
                    x, g = X//G, 2*D//G
                    diff = (x+g*u)**2-x*x
                    t = 1
                    while diff*t*t % i:
                        t += 1
                    q = diff*t*t//i
                    if q > T:
                        continue
                    A = (x*t)**2
                    assert A+i*q == ((x+g*u)*t)**2 and A+j*q == ((x+g*v)*t)**2
                    seeds += 1
                    maxv = max(maxv,v)
                    hits = [k for k in range(j-56,57)
                            if (n:=A+k*q)>=0 and math.isqrt(n)**2==n]
                    winners += any(max(j,b)-min(0,a)<=56
                                   for a,b in zip(hits,hits[target-1:]))
    assert 246**3 > 2*9**3*T
    audit = subprocess.check_output([exe,str(V),str(T),str(target)],text=True)
    stats = list(map(int,audit.split(": ")[1].split()))
    assert (stats[4],stats[6],stats[7]) == (seeds,winners,maxv)
    print("independent audit matched:",audit.strip(),flush=True)
    for T in (10**12,10**13,10**14):
        subprocess.run([exe,"32768",str(T),"13"],check=True)
```
