```python
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

def floorroot(x, k):
    if not x:
        return 0
    a = 1 << ((x.bit_length() + k - 1) // k)
    while True:
        b = ((k - 1)*a + x//a**(k - 1))//k
        if b >= a:
            return a
        a = b

rows = []
for kap in (1, 2):
    pc = 56*112**11//kap**12
    jnum, jden = 2**72*kap**21, 7**7*112**21
    joint = jden*pc**3//jnum
    tc = min(floorroot(joint, 36),
             max(floorroot(pc//15015, 5), floorroot(pc//1155, 4)))
    wc = floorroot(joint//29**12, 24)
    pp = {}
    for p in range(2 if kap == 1 else 3, wc + 1):
        if all(p % i for i in range(2, isqrt(p) + 1)):
            x = p
            while x <= wc:
                pp[x] = p
                x *= p
    ts = {1} | {d for d in pp if d <= tc}
    ts.update(d*e for d in pp if d*d < tc for e in pp
              if d < e and d*e <= tc and pp[d] != pp[e])
    for t in sorted(ts):
        for w in sorted(pp):
            if w > 112*t//kap:
                break
            if w < max(31,t) or gcd(w,t) != 1:
                continue
            c = jnum*w**24*max(29,t)**12
            if c > jden*pc**3:
                continue
            # Lower bound for the actual P, not just a w,t feasibility check.
            pmin = 1 + floorroot((c - 1)//jden, 3)
            rows.append(f"{kap} {t} {w} {pmin} {pc}\n")

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
using U = unsigned long long;
using B = __uint128_t;
B parseB(const string &s){ B x=0; for(char c:s)x=x*10+(c-'0'); return x; }
string strB(B x){ if(!x)return "0"; string s; for(;x;x/=10)s+=char('0'+x%10); reverse(s.begin(),s.end()); return s; }
U sq(U x){return x*x;}
U delta(U x,U y){return x>y?x-y:y-x;}
constexpr int K=102000;
int sp[K],nf[K],pr[K][7],ex[K][7],heavy[K];
using Opt=pair<U,int>;

// Enumerate the divisors of |x^2-y^2| by whole prime-power weights.
// The exponent chosen for a weight can be any positive exponent up to
// its valuation in the dividend.
void options(int x,int y,int lo,int hi,int w,U forbidden,U lower,vector<Opt>& out){
    out.clear();
    int a=abs(x-y),b=x+y;
    assert(a && b<K);
    if(nf[a]+nf[b]<lo || U(a)*b<lower)return;
    int p[14],e[14],n=0,i=0,j=0;
    while(i<nf[a] || j<nf[b]){
        int u=i<nf[a]?pr[a][i]:K, v=j<nf[b]?pr[b][j]:K, z=min(u,v),h=0;
        if(u==z)h+=ex[a][i++];
        if(v==z)h+=ex[b][j++];
        if(z<=w && forbidden%z){p[n]=z;e[n++]=h;}
    }
    if(n<lo)return;
    auto rec=[&](auto&& self,int i,int count,U val)->void{
        if(count+n-i<lo)return;
        if(i==n || count==hi){
            if(count>=lo && val>=lower)out.emplace_back(val,count);
            return;
        }
        self(self,i+1,count,val);
        int power=1;
        for(int j=0;j<e[i] && power<=w/p[i];++j){
            power*=p[i];
            self(self,i+1,count+1,val*power);
        }
    };
    rec(rec,0,0,1);
}

int main(){
    for(int p=2;p<K;p++)if(!sp[p])
        for(int i=p;i<K;i+=p)if(!sp[i])sp[i]=p;
    for(int i=2;i<K;i++){
        int r=i;
        while(r>1){
            int p=sp[r],a=0,pw=1;
            do{r/=p;pw*=p;++a;}while(r%p==0);
            pr[i][nf[i]]=p;ex[i][nf[i]++]=a;
            heavy[i]=max(heavy[i],pw);
        }
    }
    vector<Opt> left, cache[113][57];
    int stamp[113][57]={},group=0;
    U counts[3][5]={};
    set<tuple<B,U,U,U,U>> seeds;
    int k,t,w;
    string smin,smax;
    while(cin>>k>>t>>w>>smin>>smax){
        B pmin=parseB(smin),pc=parseB(smax);
        int nt=nf[t],amin=nt?3:0,amax=nt==1?4:3;
        int cmin=10-nt-amax,cmax=10-nt-amin,gmax=56/k;
        counts[k][0]++;
        for(int t2=1;t2<=t;t2++){
            if(t%t2 || gcd(t/t2,t2)!=1)continue;
            int t1=t/t2,lim=112*t2/(k*w);
            for(int c1=1;c1<=lim;c1++){
                if(gcd(c1,w*t)!=1 || heavy[c1]>w || (k==2 && !(c1&1)))continue;
                int clo=max(0,cmin-nf[c1]),chi=cmax-nf[c1];
                if(chi<clo)continue;
                ++group;
                int wc=w*c1;
                U scale=U(wc)*t;
                for(int M=1;M<=min(gmax,lim/c1);M++){
                    if(gcd(M,t2)!=1)continue;
                    int Lmax=gmax/M,nmax=min(gmax,lim/(M*c1));
                    U xmax=max(sq(Lmax*t2),sq(nmax*wc));
                    U ymax=max(sq(gmax*t2),sq(M*wc));
                    B den=B(scale)*xmax;
                    if(den*ymax<pmin)continue;
                    U c2lower=U((pmin-1)/den)+1;
                    for(int l=1;l<=gmax;l++){
                        int x=M*wc,y=l*t2;
                        if(nf[abs(x-y)]+nf[x+y]<clo || U(abs(x-y))*(x+y)<c2lower ||
                           gcd(l,wc)!=1)continue;
                        // For primes of q, the two factors giving one pair
                        // cannot both contain that prime (also at normalized 2).
                        U forbid=scale*M*l*(k==2?2:1);
                        options(x,y,clo,chi,w,forbid,c2lower,left);
                        if(left.empty())continue;
                        counts[k][1]+=left.size();
                        for(int n=1;n<=min(nmax,gmax/l);n++){
                            if(gcd(n,t)!=1)continue;
                            for(int L=1;L<=Lmax;L++){
                                if(gcd(L,wc*t1)!=1)continue;
                                auto &right=cache[n][L];
                                if(stamp[n][L]!=group){
                                    stamp[n][L]=group;
                                    options(n*wc,L*t2,amin,amax,w,scale*n*L*(k==2?2:1),1,right);
                                }
                                for(auto [A,na]:right)for(auto [c2,nc2]:left){
                                    if(nt+na+nf[c1]+nc2!=10 || gcd(A,c2)!=1)continue;
                                    B P=B(scale)*A*c2;
                                    if(P>pc || P<pmin)continue;
                                    counts[k][2]++;
                                    U d=U(n)*wc*c2,s=U(l)*A*t;
                                    if(d>=s)continue; // same-color unfolded difference < sum
                                    U z=U(M)*wc*A*t1,f=U(L)*c2*t2;
                                    array<U,4> R={s-d,s+d,delta(z,f),z+f};
                                    // R=2*root/b, so the common step in R^2 is 4P/k.
                                    sort(R.begin(),R.end());
                                    B step=4*P/k;
                                    if(B(R[3]-R[0])*(R[3]+R[0])>56*step)continue;
                                    counts[k][3]++;
                                    bool ok=true;
                                    for(int j=1;j<4;j++)
                                        if(B(R[j]-R[0])*(R[j]+R[0])%step){ok=false;break;}
                                    if(!ok)continue;
                                    counts[k][4]++;
                                    seeds.emplace(step,R[0],R[1],R[2],R[3]);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    for(int k=1;k<=2;k++){
        cout<<"stats "<<k;
        for(auto c:counts[k])cout<<' '<<c;
        cout<<'\n';
    }
    for(auto [q,x,y,z,f]:seeds)
        cout<<"seed "<<strB(q)<<' '<<x<<' '<<y<<' '<<z<<' '<<f<<'\n';
}
'''
with TemporaryDirectory() as td:
    cpp, exe = Path(td)/"split.cpp", Path(td)/"split"
    cpp.write_text(src)
    subprocess.run(["g++", "-std=c++17", "-O3", str(cpp), "-o", str(exe)], check=True)
    out = subprocess.run([str(exe)], input="".join(rows), text=True,
                         stdout=subprocess.PIPE, check=True).stdout

windows = {}
seeds = set()
for line in out.splitlines():
    if line.startswith("stats"):
        print("k, rows, left divisors, compatible-count splits, within span, congruent:",
              *line.split()[1:])
        continue
    _, q, *rs = line.split()
    q, rs = int(q), list(map(int, rs))
    if all(r % 2 == 0 for r in rs) and q % 4 == 0:
        q //= 4
        rs = [r//2 for r in rs]
    a = rs[0]**2
    if gcd(a,q) != 1:
        continue
    inds = tuple(sorted({(r*r-a)//q for r in rs}))
    assert all(r*r == a+q*i for r,i in zip(sorted(set(rs)),inds))
    if (q,a,inds) not in seeds:
        print("primitive seed (a,q,indices)", a,q,inds)
        seeds.add((q,a,inds))
    for j in range(inds[-1]-56, 1):
        start = a+j*q
        if (start,q) not in windows:
            hits = tuple(i for i in range(57) if (v:=start+i*q)>=0 and isqrt(v)**2==v)
            windows[start,q] = hits
            if len(hits)>=13:
                print("WIN",start,q,hits)
from collections import Counter
print("distinct primitive seeds, distinct windows, square-count histogram:",
      len(seeds), len(windows), sorted(Counter(map(len,windows.values())).items()))
```
