```python
import math
import pathlib
import shutil
import subprocess
import tempfile

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Z = __int128_t;
using M = __uint128_t;
using L = long long;
constexpr int primes[]={23,29,31,37,17,19,41,43,47,53,7,11,13,59,61,67,71,73,79,83,89,97,5,3};
constexpr int P=sizeof(primes)/sizeof(int);
struct Shape { int i,j; array<vector<M>,P> masks; };
int pop(M m){return __builtin_popcountll((uint64_t)m)+__builtin_popcountll((uint64_t)(m>>64));}
L root(Z n){
    L r=(L)sqrtl((long double)n);
    while((Z)(r+1)*(r+1)<=n)++r;
    while((Z)r*r>n)--r;
    return r;
}
int main(int argc,char**argv){
    int V=atoi(argv[1]),J=atoi(argv[2]),target=atoi(argv[3]);
    vector<Shape> shapes;
    array<vector<unsigned char>,P> ratio;
    for(int z=0;z<P;z++){
        int p=primes[z];
        ratio[z].resize(p*(V+1));
        for(int d=0;d<p;d++){
            int inv=0;
            if(d){inv=1;while(d*inv%p!=1)++inv;}
            int r=0;
            for(int u=0;u<=V;u++){
                ratio[z][d*(V+1)+u]=d?r:p;
                r+=inv;if(r>=p)r-=p;
            }
        }
    }
    for(int j=2;j<=J;j++)for(int i=1;i<j;i++){
        Shape h; h.i=i;h.j=j;
        for(int z=0;z<P;z++){
            int p=primes[z]; bool sq[100]={};
            for(int t=0;t<p;t++)sq[t*t%p]=true;
            for(int r=0;r<=p;r++){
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
    L seeds=0,survivors=0,winners=0;
    auto start=chrono::steady_clock::now();
    for(int v=2;v<=V;v++){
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
                M mask=h.masks[0][row[0][u]]&h.masks[1][row[1][u]]
                      &h.masks[2][row[2][u]]&h.masks[3][row[3][u]];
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
                    L x=root(n);if((Z)x*x==n)exact|=(M)1<<(k+56);
                }
                if(exact&~mask)return 2;
                for(int s=j-56;s<=0;s++){
                    M hits=(exact>>(s+56))&window;
                    if(pop(hits)<target)continue;
                    for(int p:primes){
                        bool seen[100]={};int distinct=0;
                        for(int n=0;n<57;n++)if((hits>>n)&1)
                            if(!seen[n%p])seen[n%p]=true,++distinct;
                        if(2*distinct>p+1&&q%p)return 3;
                    }
                    ++winners;
                    if(target>=13){
                        cout<<"CANDIDATE i j u v s: "<<i<<" "<<j<<" "<<u<<" "<<v<<" "<<s<<" offsets:roots";
                        for(int n=0;n<57;n++)if((hits>>n)&1)
                            cout<<" "<<n<<":"<<root(A+(s+n)*q);
                        cout<<endl;
                    }
                    break;
                }
            }
        }
        if(v==V||v==4096||v==8192||v==16384||v==24576||v==28672)
            cout<<"V J target seeds survivors winning_seeds: "
                <<v<<" "<<J<<" "<<target<<" "<<seeds<<" "<<survivors<<" "<<winners
                <<" q_bound="<<(16LL*v*v/56)<<" sec="
                <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
}
'''

with tempfile.TemporaryDirectory(prefix="conic_sieve_") as tmp:
    path = pathlib.Path(tmp)
    (path/"sieve.cpp").write_text(src)
    exe = str(path/"sieve")
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-march=native", str(path/"sieve.cpp"), "-o", exe], check=True)

    # Independent unmasked exact audit; a group of 12 hits must fit
    # together with offsets 0 and j in the same 57-term window.
    seeds = winners = 0
    for v in range(2, 37):
        for u in range(1, v):
            if math.gcd(u,v) != 1:
                continue
            for j in range(2, 17):
                for i in range(1, j):
                    D, X = j*u-i*v, i*v*v-j*u*u
                    if min(D,X) <= 0:
                        continue
                    seeds += 1
                    A, q = X*X, 4*D*u*v*(v-u)
                    hits = [k for k in range(j-56, 57)
                            if (n:=A+k*q)>=0 and math.isqrt(n)**2==n]
                    assert {0,i,j}.issubset(hits)
                    winners += any(max(j,b)-min(0,a)<=56 for a,b in zip(hits,hits[11:]))
    audit = subprocess.check_output([exe, "36", "16", "12"], text=True)
    stats = list(map(int, audit.split(": ",1)[1].split()[:6]))
    assert (stats[3],stats[5]) == (seeds,winners) and winners > 0
    print("unmasked audit matched:", audit.strip(), flush=True)
    subprocess.run([exe, "1000", "9", "13"], check=True)
    subprocess.run([exe, "32768", "16", "13"], check=True)
```
