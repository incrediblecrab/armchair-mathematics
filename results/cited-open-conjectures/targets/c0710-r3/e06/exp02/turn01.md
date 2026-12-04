```python
import math, pathlib, shutil, subprocess, tempfile, time

work = pathlib.Path(tempfile.mkdtemp(prefix="short_triple_"))
print("work", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Z = __int128_t;
using M = __uint128_t;
using L = long long;
const int primes[] = {23,29,31,37,17,19,41,43,47,53,7,11,13,59,61,67,71,73,79,83,89,97,5,3};
constexpr int P = sizeof(primes)/sizeof(int);
struct Shape {
    int i,j;
    array<vector<M>,P> masks;
};
int pop(M m) {
    return __builtin_popcountll((uint64_t)m)+__builtin_popcountll((uint64_t)(m>>64));
}
L root(Z n) {
    L r=(L)sqrtl((long double)n);
    while ((Z)(r+1)*(r+1)<=n) ++r;
    while ((Z)r*r>n) --r;
    return r;
}
int main(int argc,char**argv) {
    int low=atoi(argv[1]), V=atoi(argv[2]), J=atoi(argv[3]), target=atoi(argv[4]);
    auto start=chrono::steady_clock::now();
    vector<Shape> shapes;
    array<vector<unsigned char>,P> ratio;
    for(int z=0;z<P;z++){
        int p=primes[z];
        ratio[z].resize(p*(V+1));
        for(int d=0;d<p;d++){
            int inv=0;
            if(d) {inv=1;while(d*inv%p!=1)++inv;}
            int r=0;
            for(int u=0;u<=V;u++){
                ratio[z][d*(V+1)+u]=d?r:p;
                r+=inv;if(r>=p)r-=p;
            }
        }
    }
    for(int j=2;j<=J;j++)for(int i=1;i<j;i++){
        Shape h; h.i=i; h.j=j;
        for(int z=0;z<P;z++){
            int p=primes[z];
            bool sq[100]={};
            for(int t=0;t<p;t++)sq[t*t%p]=true;
            for(int r=0;r<=p;r++){
                // Projective representative (u:v)=(r:1), or (1:0).
                int u=r==p?1:r,v=r==p?0:1;
                L X=(L)i*v*v-(L)j*u*u,D=j*u-i*v;
                L A=(X%p)*(X%p),q=4*D*u*v*(v-u)%p;
                M m=0;
                for(int k=j-56;k<=56;k++)
                    if(sq[((A+k*q)%p+p)%p])m|=(M)1<<(56+k);
                h.masks[z].push_back(m);
            }
        }
        shapes.push_back(move(h));
    }
    vector<int> spf(V+1);
    for(int t=2;t<=V;t++)if(!spf[t])
        for(int b=t;b<=V;b+=t)if(!spf[b])spf[b]=t;
    vector<char> good(V+1);
    const M window=((M)1<<57)-1;
    L seeds=0, survivors=0, winning_seeds=0;
    for(int v=max(low,2);v<=V;v++){
        fill(good.begin(),good.begin()+v,1);
        for(int t=v;t>1;){
            int p=spf[t];for(int u=p;u<v;u+=p)good[u]=0;
            do{t/=p;}while(t%p==0);
        }
        array<const unsigned char*,P> row;
        for(int z=0;z<P;z++)row[z]=ratio[z].data()+(v%primes[z])*(V+1);
        for(const auto& h:shapes){
            int i=h.i,j=h.j;
            int first=i*v/j+1,last=root(((L)i*v*v-1)/j);
            for(int u=first;u<=last;u++)if(good[u]){
                ++seeds;
                M mask=h.masks[0][row[0][u]] & h.masks[1][row[1][u]]
                      &h.masks[2][row[2][u]] & h.masks[3][row[3][u]];
                if(pop(mask)<target)continue;
                for(int z=4;z<P;z++){
                    mask&=h.masks[z][row[z][u]];
                    if((z%2==1)&&pop(mask)<target)break;
                }
                if(pop(mask)<target)continue;
                bool possible=false;
                for(int s=j-56;s<=0&&!possible;s++)
                    possible=pop((mask>>(s+56))&window)>=target;
                if(!possible)continue;
                ++survivors;
                L D=(L)j*u-(L)i*v,X=(L)i*v*v-(L)j*u*u;
                Z A=(Z)X*X,q=(Z)4*D*u*v*(v-u);
                M exact=0;
                for(int k=j-56;k<=56;k++){
                    Z n=A+k*q;
                    if(n<0)continue;
                    L x=root(n);
                    if((Z)x*x==n)exact|=(M)1<<(k+56);
                }
                if(exact&~mask){cerr<<"mask lost an actual square\n";return 2;}
                for(int s=j-56;s<=0;s++){
                    M hits=(exact>>(s+56))&window;
                    if(pop(hits)<target)continue;
                    // Check the forced-divisor implication on this particular pattern.
                    for(int z=0;z<P;z++){
                        int p=primes[z];bool seen[100]={};int distinct=0;
                        for(int n=0;n<57;n++)if((hits>>n)&1){
                            int r=n%p;if(!seen[r])seen[r]=true,++distinct;
                        }
                        if(2*distinct>p+1 && q%p!=0)return 3;
                    }
                    if(++winning_seeds<=4){
                        cout<<"witness i,j,u,v,s "<<i<<" "<<j<<" "<<u<<" "<<v<<" "<<s<<" offsets:roots";
                        for(int n=0;n<57;n++)if((hits>>n)&1)
                            cout<<" "<<n<<":"<<root(A+(s+n)*q);
                        cout<<"\n";
                    }
                    break;
                }
            }
        }
    }
    cout<<"v=["<<low<<","<<V<<"] j<="<<J<<" target="<<target
        <<" seeds="<<seeds<<" modular_survivors="<<survivors
        <<" qualifying_seeds="<<winning_seeds<<" sec="
        <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
'''
(work/"sieve.cpp").write_text(src)
exe = str(work/"sieve")
cxx = shutil.which("g++") or shutil.which("clang++")
assert cxx, "C++ compiler unavailable"
subprocess.run([cxx, "-O3", "-march=native", "-std=c++17", str(work/"sieve.cpp"), "-o", exe], check=True)

def hits(a,q):
    return [(n,math.isqrt(a+n*q)) for n in range(57)
            if a+n*q>=0 and math.isqrt(a+n*q)**2==a+n*q]
for i,j,u,v in [(1,2,3,5),(1,2,2,3)]:
    D,X=j*u-i*v,i*v*v-j*u*u
    A,q=X*X,4*D*u*v*(v-u)
    print("control", (i,j,u,v), (A,q), hits(A,q), flush=True)
for args in [(2,8,2,12),(2,1000,9,13),(2,4096,16,13)]:
    subprocess.run([exe,*map(str,args)],check=True)
```
