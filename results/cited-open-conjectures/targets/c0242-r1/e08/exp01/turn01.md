```python
import math
import os
import shutil
import subprocess
import tempfile
from collections import Counter
from itertools import combinations

src = r"""
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U = uint64_t;
using Wide = __uint128_t;
constexpr U P = (U(1)<<61)-1, S = U(1)<<46;
U addm(U a,U b) { U x=a+b; return x>=P ? x-P : x; }
U subm(U a,U b) { return a>=b ? a-b : a+P-b; }
U mulm(U a,U b) {
    Wide x=Wide(a)*b;
    return addm(U(x)&P,U(x>>61));
}
U inverse(U x) {
    U y=1;
    for(U e=P-2;e;e>>=1) {
        if(e&1) y=mulm(y,x);
        x=mulm(x,x);
    }
    return y;
}
void times_small(vector<uint32_t>& v,U m) {
    U carry=0;
    for(auto& d:v) { U x=U(d)*m+carry; d=uint32_t(x); carry=x>>32; }
    if(carry) v.push_back(uint32_t(carry));
}
bool greater_exact(int N,int a,int b) {
    vector<uint32_t> x{uint32_t(b)}, y{uint32_t(a)};
    for(int r=a;r<b;r+=2) {
        times_small(x,N-r);
        times_small(y,N+r+2);
    }
    if(x.size()!=y.size()) return x.size()>y.size();
    return lexicographical_compare(y.rbegin(),y.rend(),x.rbegin(),x.rend());
}
static U inv[65537], w[65536], lo[65536], hi[65536], pref[32770];
static int bs[32770];
static U st[3][2][8];
int main(int argc,char** argv) {
    const int L=atoi(argv[1]), H=atoi(argv[2]), skip=atoi(argv[3]);
    vector<bool> prime(H+2,true);
    prime[0]=prime[1]=false;
    for(int i=2;i*i<=H+1;++i) if(prime[i])
        for(int j=i*i;j<=H+1;j+=i) prime[j]=false;
    inv[1]=1;
    for(int i=2;i<=H;++i) inv[i]=P-mulm(P/i,inv[P%i]);
    for(int n=L;n<=H;n+=2) {
        if(skip && (prime[n-2] || prime[n-1] || prime[n] || prime[n+1])) continue;
        for(int jump=0;jump<2;++jump) {
            const int N=n-jump, first=(N&1)?1:2;
            auto& s=st[n<16384?0:n<32768?1:2][jump];
            ++s[0];
            U low=S, high=S, coeff=1;
            int last=first;
            for(int r=first;;r+=2) {
                w[r]=mulm(r,coeff); lo[r]=r*low; hi[r]=r*high; last=r;
                if(r==N || (U(r)*(r+2)>=U(N) && hi[r]<=lo[first])) break;
                U num=N-r, den=N+r+2;
                low=low*num/den;
                high=(high*num+den-1)/den;
                coeff=mulm(mulm(coeff,num/2),inv[den/2]);
            }
            for(int a=first;U(a)*(a+2)<U(N);a+=2) {
                ++s[1];
                int m=0; pref[0]=1;
                for(int b=a+2;b<=last;b+=2) {
                    if(hi[b]<=lo[a]) break;
                    if(lo[b]<=hi[a]) {
                        ++s[2];
                        if(!greater_exact(N,a,b)) break;
                    }
                    ++s[3];
                    U d=subm(w[b],w[a]);
                    if(!d) { ++s[4]; continue; }
                    bs[m]=b;
                    pref[m+1]=mulm(pref[m],d);
                    ++m;
                }
                if(!m) continue;
                U z=mulm(w[a],inverse(pref[m]));
                for(int i=m-1;i>=0;--i) {
                    const int b=bs[i];
                    U aa=U(a)*a, bb=U(b)*b;
                    U q=addm(bb,mulm(bb-aa,mulm(z,pref[i])));
                    z=mulm(z,subm(w[b],w[a]));
                    if(q<=bb || q>U(N)*N) continue;
                    ++s[5];
                    U c=U(sqrt(double(q)));
                    while((c+1)*(c+1)<=q) ++c;
                    while(c*c>q) --c;
                    if(c*c!=q) continue;
                    ++s[6];
                    if((c&1)!=U(N&1)) continue;
                    ++s[7];
                    cout<<"H "<<n<<" "<<jump<<" "<<a<<" "<<b<<" "<<c<<"\n";
                }
            }
        }
    }
    for(int band=0;band<3;++band) for(int j=0;j<2;++j) {
        cout<<"S "<<band<<" "<<j;
        for(U x:st[band][j]) cout<<" "<<x;
        cout<<"\n";
    }
}
"""

def exact_moments(n, jump, radii):
    N = n - jump
    left = [(N-r)//2 for r in radii]
    sites = sorted(left + [N-k for k in left])
    bins = {k: math.comb(N, k) for k in left}
    def signed(k):
        x = bins[min(k, N-k)]
        return -x if k & 1 else x
    if not jump:
        return tuple(sum(signed(k)*(n-2*k)**j for k in sites) for j in range(4))

    # F(0)=0; the six jump sites give three intervals (sites[2i],sites[2i+1]].
    # Prefix sums use k falling i and the alternating partial-binomial identity.
    polys = ((1,), (n,-2), (n*n,4-4*n,4),
             (n**3,-6*n*n+12*n-8,12*n-24,-8))
    M = [0]*4
    for pos,t in enumerate(sites):
        base = signed(t)
        A = [base]
        fall = 1
        for i in range(1,4):
            fall *= t-i+1
            q, rem = divmod(base*n*fall, n-i)
            assert rem == 0
            A.append(q)
        for j,poly in enumerate(polys):
            M[j] += (1 if pos&1 else -1)*sum(x*y for x,y in zip(poly,A))
    return tuple(M)

def run(exe, low, high, skip):
    p = subprocess.run([exe,str(low),str(high),str(skip)],
                       capture_output=True, text=True, check=True)
    hits, stats = [], []
    for line in p.stdout.splitlines():
        tag, *nums = line.split()
        (hits if tag=="H" else stats).append(tuple(map(int,nums)))
    return sorted(hits), stats

cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if not cc:
    print("NO C++ COMPILER: use a Python/NumPy sweep instead")
else:
    with tempfile.TemporaryDirectory() as d:
        exe = os.path.join(d, "radii")
        subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],
                       input=src, text=True, check=True)

        control, _ = run(exe,5,35,0)
        brute = []
        for n in range(5,36,2):
            for jump in (0,1):
                N = n-jump
                rs = range(1 if N&1 else 2,N+1,2)
                w = {r:r*math.comb(N,(N-r)//2) for r in rs}
                for a,b,c in combinations(rs,3):
                    if w[b]>w[a] and (w[b]-w[a])*c*c == b*b*w[b]-a*a*w[a]:
                        brute.append((n,jump,a,b,c))
        assert control == sorted(brute)
        assert (5,0,1,3,5) in control
        for n,jump,a,b,c in control+[(17,1,2,6,14)]:
            N=n-jump
            sites={(N-r)//2 for r in (a,b,c)} | {(N+r)//2 for r in (a,b,c)}
            F=[(sum(t<k for t in sites)%2 if jump else int(k in sites))
               for k in range(n+1)]
            direct=tuple(sum((-1)**k*math.comb(n,k)*(n-2*k)**j*v
                             for k,v in enumerate(F)) for j in range(4))
            assert exact_moments(n,jump,(a,b,c)) == direct
        print("Small-row brute-force controls passed:",len(control),flush=True)

        hits, stats = run(exe,8193,65535,1)
        print("Bands: [8193,16383], [16385,32767], [32769,65535]; jump=0 weights, 1 switches")
        print("band jump rows admissible_a exact_order_fallbacks pairs zero_den in_range squares parity_squares")
        for row in stats:
            print(*row)
        print("Reconstructing",len(hits),"profiles",flush=True)
        counts = [Counter(), Counter()]
        examples = [[],[]]
        for n,jump,a,b,c in hits:
            M = exact_moments(n,jump,(a,b,c))
            assert M[0] == M[2] == 0
            compatible = (c-a)%4==0 and (b-a)%4==(0 if jump else 2)
            counts[jump][(compatible,M[1]==0,M[3]==0)] += 1
            if len(examples[jump])<3:
                examples[jump].append((n,(a,b,c),M[1]%((1<<61)-1),M[3]%((1<<61)-1)))
            if M == (0,0,0,0):
                print("COUNTEREXAMPLE n,jump,radii,M:",n,jump,(a,b,c),M,flush=True)
        for j in (0,1):
            print("jump",j,"(sign compatible, exact M1 zero, exact M3 zero):",dict(counts[j]))
            print("examples (n,radii,M1 mod P,M3 mod P):",examples[j])
```
