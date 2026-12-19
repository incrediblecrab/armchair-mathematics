```python
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import which
import subprocess

def b(m):
    r = 3*m - (2 if m & 1 else 1)
    return (r*r-1)//24

jobs = []
for s in range(1, 9):
    for c in (1, 2):
        ps = (3, 5, 7, 11, 13, 17, 19, 23)
        L = max(1000001, prod(ps[:s]) if c == 1 else 8*prod(ps[:s-1]))
        remaining = [m for m in range(13, (2 << s)+1) if not any(
            L**(2*j-s)*((m-1)//(1 << j))**(2*s) > c**(2*j)*(b(m)-1)**s
            for j in range((s+1)//2, s+1))]
        if remaining:
            jobs.append(f"{s} {c} {L} {max(remaining)}")

# Independent window check: retain every reconstructed seed, including those
# rejected by the modulus projection, and use the full period q. No endpoint
# bound is used. Compute the exact minimum excess for 13 <= m <= top.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I=int64_t;
using W=__int128_t;
constexpr int H=65536;
vector<int> ds[H+1], buckets[10][2], ps;
int omega[H+1];
int b(int m) { int r=3*m-((m&1)?2:1); return (r*r-1)/24; }
I inverse(I a,I b) {
    I p=1,q=0,m=b;
    while(b) {
        I h=a/b,t=a%b; a=b;b=t;t=p-h*q;p=q;q=t;
    }
    assert(a==1);return (p%m+m)%m;
}
void run(int s,int c,I L,int top) {
    int G=1<<s,B=b(top)-1,MM=4*B+2*G;
    assert(max(G*G,MM)<=H);
    I pc=(L+c*c-1)/(c*c);
    vector<array<int,2>> shapes;
    for(int k=1;k<=G;++k) for(int l=1;k*l<=G;++l)
        if(c==2 || ((k^l)&1)==0) shapes.push_back({k,l});
    vector<pair<I,I>> rec;
    for(int i=0;i<(int)shapes.size();++i) for(int j=0;j<i;++j) {
        auto [k,l]=shapes[j]; auto [K,J]=shapes[i];
        int A=K*K-k*k, D=J*J-l*l, F=abs(D);
        auto add=[&](int P,int C) {
            if(P>C || omega[P]+omega[C]!=s || I(P)*C<pc || gcd(P,C)!=1) return;
            if(c==1 ? !((P&1)&&(C&1)) : !((P^C)&1)) return;
            I e=I(k)*P-I(l)*C,E=I(K)*P-I(J)*C;
            if((abs(e)%2)!=(c==2) || (abs(E)%2)!=(c==2)) return;
            I x=c*abs(e)/2, y=c*abs(E)/2, q=I(c*c)*P*C;
            if(gcd(q,x)!=1) return;
            I diff=y*y-x*x;
            if(diff%q) return;
            I h=diff/q;
            if(max<I>(k*l,h+K*J)-min<I>(0,h)>B) return;
            rec.emplace_back(q,x);
        };
        auto interval=[&](int fixed,I lo,I hi,bool fixedP) {
            if(lo>hi || omega[fixed]>s || (c==1 && !(fixed&1))) return;
            auto &v=buckets[s-omega[fixed]][c==1?1:1-fixed%2];
            auto stop=upper_bound(v.begin(),v.end(),hi);
            for(auto it=lower_bound(v.begin(),stop,lo);it!=stop;++it)
                if(fixedP) add(fixed,*it); else add(*it,fixed);
        };
        if(!A) {
            for(int P:ds[F])
                interval(P,max<I>(P,(pc+P-1)/P),MM/(F/P),true);
        } else if(!D) {
            for(int C:ds[A])
                interval(C,(pc+C-1)/C,min(C,MM/(A/C)),false);
        } else if(I(A)*min(A,F)>=pc && omega[A]+omega[F]>=s) {
            for(int P:ds[F]) {
                I lo=max<I>(P,(pc+P-1)/P);
                if(lo>A) continue;
                for(auto it=lower_bound(ds[A].begin(),ds[A].end(),lo);it!=ds[A].end();++it)
                    add(P,*it);
            }
        }
    }
    sort(rec.begin(),rec.end());
    I nr=rec.size(),nq=0,ns=0,nwin=0,best=I(1)<<40,wq=0,wx=0,wy=0;
    int wm=0;
    for(size_t i=0;i<rec.size();) {
        I q=rec[i].first,t=q;
        vector<pair<I,I>> residues;
        do {
            I x=rec[i++].second; residues.emplace_back(x*x%q,x);
        } while(i<rec.size() && rec[i].first==q);
        sort(residues.begin(),residues.end());
        ++nq;
        vector<I> f;
        for(int p:ps) {
            if(I(p)*p>t) break;
            if(t%p) continue;
            I v=1; do { v*=p;t/=p; } while(t%p==0);
            f.push_back(v);
        }
        if(t!=1) f.push_back(t);
        assert((int)f.size()==s);
        vector<I> ones{1};
        auto flip=[&](I step) {
            int n=ones.size();
            for(int k=0;k<n;k++) ones.push_back((ones[k]+step)%q);
        };
        for(I v:f) {
            I e=(q/v)*inverse((q/v)%v,v);
            flip((2*q-2*e)%q);
        }
        if(c==2) flip(q/2);
        sort(ones.begin(),ones.end());
        assert(adjacent_find(ones.begin(),ones.end())==ones.end());
        int n=ones.size();
        assert(n==c*G && top<=n);
        for(I y:ones) assert(W(y)*y%q==1);
        I prev=-1;
        W cap=W(q)*(best+b(top));
        array<I,1024> R;
        for(auto [a,u]:residues) {
            if(a==prev) continue;
            prev=a; ++ns;
            nwin+=I(n)*(top-12);
            for(int k=0;k<n;++k) R[k]=(ones[k]*u)%q;
            sort(R.begin(),R.begin()+n);
            for(int k=0;k<top-1;++k) R[n+k]=R[k]+q;
            for(int k=0;k<n;++k) {
                I x=R[k],y=R[k+12];
                if(W(y-x)*(y+x)>=cap) continue;
                for(int m=13;m<=top;++m) {
                    y=R[k+m-1]; W span=W(y-x)*(y+x);
                    if(span>=cap) break;
                    if(span<W(q)*(best+b(m))) {
                        assert(span%q==0);
                        best=I(span/q)-b(m); wq=q; wm=m; wx=x; wy=y;
                        cap=W(q)*(best+b(top));
                        if(best<0) {
                            cout<<"WIN q="<<q<<" first_root="<<x<<" N="<<b(m)<<" indices=";
                            for(int z=k;z<k+m;z++) cout<<" "<<I(W(R[z]-x)*(R[z]+x)/q);
                            cout<<endl; exit(0);
                        }
                    }
                }
            }
        }
    }
    cout<<"s="<<s<<" c="<<c<<" records="<<nr<<" moduli="<<nq<<" residues="<<ns
        <<" full_period_windows_covered="<<nwin;
    if(ns) cout<<" min_excess="<<best<<" q="<<wq<<" m="<<wm
               <<" first_root="<<wx<<" last_root="<<wy<<" benchmark_index="<<b(wm);
    cout<<endl;
}
int main() {
    for(int d=1;d<=H;d++) for(int x=d;x<=H;x+=d) ds[x].push_back(d);
    for(int p=2;p<=H;p++) if(!omega[p]) {
        ps.push_back(p);for(int x=p;x<=H;x+=p) ++omega[x];
    }
    for(int x=1;x<=H;++x) buckets[omega[x]][x%2].push_back(x);
    int s,c,top;I L;
    while(cin>>s>>c>>L>>top) run(s,c,L,top);
}
'''
with TemporaryDirectory() as td:
    source, exe = Path(td)/"check.cpp", Path(td)/"check"
    source.write_text(src)
    subprocess.run([which("g++") or which("clang++"), "-std=c++17", "-O3",
                    str(source), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], input="\n".join(jobs)+"\n", text=True, check=True)
```
