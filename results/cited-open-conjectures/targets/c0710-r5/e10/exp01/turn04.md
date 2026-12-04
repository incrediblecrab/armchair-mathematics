```python
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import which
import subprocess

def b(m):
    r = 3*m - (1 if m % 2 == 0 else 2)
    return (r*r-1)//24

jobs = []
for s in range(3, 9):
    for c in (1, 2):
        ps = (3, 5, 7, 11, 13, 17, 19, 23)
        L = max(1000001, prod(ps[:s]) if c == 1 else 8*prod(ps[:s-1]))
        ms = [m for m in range(13, (2 << s)+1) if not any(
            L**(2*j-s)*((m-1)//(1 << j))**(2*s) > c**(2*j)*(b(m)-1)**s
            for j in range((s+1)//2, s+1))]
        if ms:
            jobs.append(" ".join(map(str, (s, c, L, len(ms), *ms))))

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;
using I = int64_t;
using U = uint64_t;
using Wide = __int128_t;
constexpr int H=65536, SHIFT=25;
vector<int> ds[H+1], groupv[10][2], primes;
int om[H+1];
int b(int m) { int r=3*m-(m%2?2:1); return (r*r-1)/24; }
I inv(I a,I m) {
    I r=a,t=m,x=1,y=0;
    while(t) { I h=r/t; I z=r-h*t; r=t; t=z; z=x-h*y; x=y; y=z; }
    assert(r==1); return (x%m+m)%m;
}
void run(int s,int c,I L,const vector<int>& ms) {
    int G=1<<s, B=b(ms.back())-1, MM=4*B+2*G;
    assert(MM<=H && G*G<=H);
    I pcmin=(L+c*c-1)/(c*c);
    vector<array<int,3>> shapes;
    for(int k=1;k<=G;k++) for(int l=1;k*l<=G;l++)
        if(c==2 || !((k-l)%2)) shapes.push_back({k,l,k*l});
    vector<U> raw;
    for(size_t i=0;i<shapes.size();i++) for(size_t j=i+1;j<shapes.size();j++) {
        auto [k,l,g]=shapes[i]; auto [K,J,g2]=shapes[j];
        int A=K*K-k*k, D=J*J-l*l, F=abs(D);
        auto save=[&](int P,int C) {
            if(P>C || om[P]+om[C]!=s || I(P)*C<pcmin) return;
            if(c==1 ? (!(P&1)||!(C&1)) : ((P&1)==(C&1))) return;
            if(gcd(P,C)!=1) return;
            I h4=I(A/C)*P+I(D/P)*C-2*(g2-g);
            if(h4%4) return;
            I h=h4/4;
            if(max<I>(g,h+g2)-min<I>(0,h)>B) return;
            I z=abs(I(k)*P-I(l)*C), Z=abs(I(K)*P-I(J)*C);
            if((z%2)!=(c==2) || (Z%2)!=(c==2)) return;
            I u=c*z/2, v=c*Z/2, q=I(c*c)*P*C;
            if(gcd(u,q)!=1) return;
            assert(v*v-u*u==h*q && u<(1LL<<SHIFT));
            raw.push_back((U(q)<<SHIFT)|U(u));
        };
        auto interval=[&](int fixed,I lo,I hi,bool fixP) {
            int w=s-om[fixed];
            if(w<0 || lo>hi || (c==1 && !(fixed&1))) return;
            int parity=c==1?1:1-fixed%2;
            auto &v=groupv[w][parity];
            auto stop=upper_bound(v.begin(),v.end(),hi);
            for(auto it=lower_bound(v.begin(),stop,lo);it!=stop;++it)
                if(fixP) save(fixed,*it); else save(*it,fixed);
        };
        if(!D) {
            for(int C:ds[A])
                interval(C,(pcmin+C-1)/C,min(C,MM/(A/C)),false);
        } else if(!A) {
            for(int P:ds[F])
                if(gcd(P,l*J)==1)
                    interval(P,max<I>(P,(pcmin+P-1)/P),MM/(F/P),true);
        } else {
            if(I(A)*min(A,F)<pcmin || om[A]+om[F]<s) continue;
            for(int P:ds[F]) {
                I lo=max<I>(P,(pcmin+P-1)/P);
                if(lo>A || (c==1 && !(P&1)) || gcd(P,l*J)!=1) continue;
                auto &v=ds[A];
                for(auto it=lower_bound(v.begin(),v.end(),lo);it!=v.end();++it)
                    save(P,*it);
            }
        }
    }
    cout<<"reconstructed s="<<s<<" c="<<c<<" pair_records="<<raw.size()<<endl;
    sort(raw.begin(),raw.end());
    raw.erase(unique(raw.begin(),raw.end()),raw.end());
    I nq=0,goodq=0,seeds=0,windows=0,cross=0;
    for(size_t i=0;i<raw.size();) {
        I q=I(raw[i]>>SHIFT), T=q/c;
        size_t end=i+1; while(end<raw.size() && I(raw[end]>>SHIFT)==q) ++end;
        ++nq;
        vector<I> f;
        I rem=T;
        for(int p:primes) {
            if(I(p)*p>rem) break;
            if(rem%p) continue;
            I t=1; do { rem/=p;t*=p; } while(rem%p==0);
            f.push_back(t);
        }
        if(rem>1) f.push_back(rem);
        assert(int(f.size())==s);
        sort(f.rbegin(),f.rend());
        vector<I> ts{1};
        for(I v:f) ts.push_back(ts.back()*v);
        assert(ts.back()==T);
        vector<pair<int,I>> elig;
        I ymax=0;
        for(int m:ms) {
            I z=0, area=q*(b(m)-1);
            for(int j=0;j<=s;j++) z=max(z,ts[j]*((m-1)>>j));
            if(Wide(z)*z>area) continue;
            elig.emplace_back(m,(area-z*z)/(2*z));
            // Delta>=z and y=(span+Delta^2)/(2*Delta);
            // the bound using area decreases up to sqrt(area).
            ymax=max(ymax,(area+z*z)/(2*z));
        }
        if(elig.empty()) { i=end;continue; }
        ++goodq;
        vector<pair<I,I>> residues;
        for(;i<end;++i) {
            I u=I(raw[i]&((U(1)<<SHIFT)-1));
            residues.emplace_back(u*u%q,u);
        }
        sort(residues.begin(),residues.end());
        vector<I> inverses;
        for(I v:f) inverses.push_back(inv((T/v)%v,v));
        I prev=-1;
        for(auto [a,u]:residues) {
            if(a==prev) continue;
            prev=a; ++seeds;
            array<I,256> R;
            R[0]=u%T; int n=1;
            for(int j=0;j<s;j++) {
                I v=f[j], t=T/v;
                I step=((v-(2*(u%v)*inverses[j])%v)%v)*t;
                for(int k=0;k<n;k++) {
                    I y=R[k]+step; R[n+k]=y>=T?y-T:y;
                }
                n*=2;
            }
            array<I,768> roots;
            int nr=0;
            for(int k=0;k<n;k++)
                for(int h=0;h<3 && R[k]+h*T<=ymax;h++)
                    roots[nr++]=R[k]+h*T;
            if(nr<elig.front().first) continue;
            sort(roots.begin(),roots.begin()+nr);
            for(auto [m,xmax]:elig) for(int k=0;k+m<=nr;k++) {
                I x=roots[k],y=roots[k+m-1];
                if(x>=T || x>xmax) break;
                ++windows; cross+=(y>=T);
                if(Wide(y-x)*(y+x)<Wide(q)*b(m)) {
                    cout<<"WIN s="<<s<<" q="<<q<<" first_root="<<x<<" N="<<b(m)<<" indices=";
                    for(int t=k;t<k+m;t++)
                        cout<<" "<<I(Wide(roots[t]-x)*(roots[t]+x)/q);
                    cout<<endl; exit(0);
                }
            }
        }
    }
    cout<<"DONE s="<<s<<" c="<<c<<" q_before="<<nq<<" q_after="<<goodq
        <<" residue_seeds="<<seeds<<" endpoint_bounded_windows="<<windows
        <<" crossing_windows="<<cross<<endl;
}
int main() {
    for(int d=1;d<=H;d++) for(int x=d;x<=H;x+=d) ds[x].push_back(d);
    for(int p=2;p<=H;p++) if(!om[p]) {
        primes.push_back(p); for(int x=p;x<=H;x+=p) ++om[x];
    }
    for(int x=1;x<=H;x++) groupv[om[x]][x%2].push_back(x);
    int s,c,n; I L;
    while(cin>>s>>c>>L>>n) {
        vector<int> ms(n); for(int &m:ms) cin>>m;
        run(s,c,L,ms);
    }
}
'''
compiler = which("g++") or which("clang++")
assert compiler, "no local C++ compiler"
with TemporaryDirectory() as td:
    source, exe = Path(td)/"split.cpp", Path(td)/"split"
    source.write_text(src)
    subprocess.run([compiler, "-std=c++17", "-O3", str(source), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], input="\n".join(jobs)+"\n", text=True, check=True)
```
