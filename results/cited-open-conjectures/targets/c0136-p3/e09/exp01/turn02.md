```python
import os, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="dvv22-", dir=".")).resolve()
print("Checkpoint directory:", work.name, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
using L = __uint128_t;
constexpr U B = 19073486328125ULL; // 5^19; three digits modulo 5^57
constexpr int W = 63;
struct Z { U x=0,y=0,z=0; };
struct Acc {
    L x=0,y=0,z=0;
    void add(Z a,U m) { x+=L(a.x)*m; y+=L(a.y)*m; z+=L(a.z)*m; }
    Z reduce() const {
        L v=y+x/B, t=z+v/B;
        return {U(x%B),U(v%B),U(t%B)};
    }
};
Z times(Z a,U m) { Acc t; t.add(a,m); return t.reduce(); }
int P[66][67], inc[65][65][65], parts[65];
U choose_[65][65];
vector<Z> f[65],dil[65];
Z odd_[65];
int w,g,idx,loaded,filled;
auto start_=chrono::steady_clock::now();
double elapsed() { return chrono::duration<double>(chrono::steady_clock::now()-start_).count(); }
int limit_;
int rank_change(const int* p,int n,int omit,int extra) {
    int t=0,k=0;
    auto put=[&](int a){t+=a; k+=P[t][a+1];};
    for(int i=n-1;i>=0;--i) if(i!=omit) {
        if(extra>=p[i]) {put(extra);extra=0;}
        put(p[i]);
    }
    if(extra) put(extra);
    return k;
}
Z with_ones(int h,int k,int wt,int n,int zeros,int ones) {
    assert(wt%3==zeros);
    Z z=f[wt][k];
    for(int j=0;j<ones;j++) {
        int base=n+zeros+j;
        z=(base==0 && h==1) ? Z{3,0,0} : times(z,3*(2*h-2+base));
    }
    return z;
}
struct Slot {const Z *a=nullptr,*b=nullptr; int h=0;};
struct Plan {Slot s[65];};
Plan plans[33][33];
const Z* side(int wt,int a) {
    if(a==1) return dil[wt].data();
    if(a==0) return f[wt].data();
    return f[wt+a-1].data()+P[wt+a-1][a];
}
void prep() {
    for(int u=1;u<=w/2;u++) for(int a=0;2*a<=u-1;a++) {
        int b=u-1-a,rest=w-u;
        for(int t=0;t<=rest;t++) {
            Slot& s=plans[u][a].s[t]; s={};
            if((t+a+2)%3) continue;
            int h=(t+a+2)/3;
            if(h==0 || h>=g) continue;
            s={side(t,a),side(rest-t,b),h};
        }
    }
}
struct Groups {int e[64],c[64],l=0;};
struct Split {
    const Plan &plan;
    const Groups &gr;
    Acc sums[23]{};
    bool slow;
    inline void term(int t,int i,int j,U m) {
        const Slot &s=plan.s[t]; if(!s.h) return;
        Z a=s.a[i],b=s.b[j];
        Acc p{L(a.x)*b.x,L(a.x)*b.y+L(a.y)*b.x,
              L(a.x)*b.z+L(a.y)*b.y+L(a.z)*b.x};
        Acc &v=sums[s.h];
        if(slow) v.add(p.reduce(),m);
        else {v.x+=p.x*m;v.y+=p.y*m;v.z+=p.z*m;}
    }
    void dfs(int pos,int t,int v,int i,int j,U m) {
        int e=gr.e[pos], c=gr.c[pos];
        if(pos+1==gr.l) {
            for(int k=0;k<=c;k++)
                term(t+k*e,i+inc[e][k][t],j+inc[e][c-k][v],m*choose_[c][k]);
        } else {
            for(int k=0;k<=c;k++)
                dfs(pos+1,t+k*e,v+(c-k)*e,i+inc[e][k][t],j+inc[e][c-k][v],
                    m*choose_[c][k]);
        }
    }
};
Z calc(int n) {
    const int zeros=w%3;
    Acc ans;
    if(zeros) {
        for(int i=0,j;i<n;i=j) {
            int v=parts[i]; for(j=i+1;j<n && parts[j]==v;j++) {}
            int k=rank_change(parts,n,i,v-1);
            Z z=with_ones(g,k,w-1,n-(v==1),zeros-1,v==1);
            ans.add(z,U(j-i)*(2*v+3));
        }
        return ans.reduce();
    }
    if(n==1) return odd_[w+1];
    const int u=parts[0],rt=w-u;
    const int tail=rank_change(parts+1,n-1,-1,0);
    for(int i=1,j;i<n;i=j) {
        int v=parts[i]; for(j=i+1;j<n && parts[j]==v;j++) {}
        int k=rank_change(parts+1,n-1,i-1,u+v);
        assert(k<idx);
        ans.add(f[w][k],U(j-i)*(2*v+3));
    }
    Groups all;
    for(int i=n-1,j;i>=1;i=j) {
        int e=parts[i]; for(j=i-1;j>=1 && parts[j]==e;j--) {}
        all.e[all.l]=e; all.c[all.l++]=i-j;
    }
    for(int a=0;2*a<=u-1;a++) {
        int b=u-1-a,wt=rt,k=tail,nn=n-1;
        for(int x : {b,a}) if(x>=2) {
            wt+=x-1;k+=P[wt][x];++nn;
        }
        Z z=with_ones(g-1,k,wt,nn,(a==0)+(b==0),(a==1)+(b==1));
        ans.add(z,U(12*g)*(a==b ? 1:2));
        // For a=b fix one particular (largest) remaining label on the left.
        // For a<b the reversed ordered pair supplies the other half of DVV.
        Groups gr=all;
        int fixed=0;
        if(a==b) {fixed=gr.e[0]; --gr.c[0];}
        Split s{plans[u][a],gr,{},n-1>37};
        s.dfs(0,fixed,0,0,0,1); // a singleton partition always has rank zero
        for(int h=1;h<g;h++) {
            const Acc &v=s.sums[h];
            if(v.x || v.y || v.z) ans.add(v.reduce(),choose_[g][h]);
        }
    }
    return ans.reduce();
}
bool visit(int rem,int lo,int n) {
    if(!rem) {
        if(idx>=loaded) {f[w][idx]=calc(n);++filled;}
        if(w%3==0 && w<W) dil[w][idx]=times(f[w][idx],3*(2*g-2+n));
        ++idx;
        return idx<=loaded || idx%1024!=0 || elapsed()<limit_;
    }
    parts[n]=rem;
    if(!visit(0,rem,n+1)) return false;
    for(int e=rem/2;e>=lo;e--) {
        parts[n]=e;
        if(!visit(rem-e,e,n+1)) return false;
    }
    return true;
}
int main(int argc,char** argv) {
    limit_=argc>1?atoi(argv[1]):200;
    static_assert(sizeof(Z)==24);
    for(int e=1;e<=66;e++) P[0][e]=1;
    for(int e=W;e>=1;e--) for(int t=1;t<=W;t++)
        P[t][e]=P[t][e+1]+(t>=e?P[t-e][e]:0);
    for(int e=1;e<=W;e++) for(int t=0;t<=W;t++)
        for(int k=1;t+k*e<=W;k++)
            inc[e][k][t]=inc[e][k-1][t]+P[t+k*e][e+1];
    for(int n=0;n<=W;n++) {
        choose_[n][0]=choose_[n][n]=1;
        for(int j=1;j<n;j++) choose_[n][j]=choose_[n-1][j-1]+choose_[n-1][j];
    }
    odd_[0]={1,0,0}; for(int d=1;d<=64;d++) odd_[d]=times(odd_[d-1],2*d+1);
    f[0]={{1,0,0}};dil[0]={{3,0,0}};
    for(w=1;w<=W;w++) {
        g=(w+3-w%3)/3;
        int count=P[w][1]; f[w].resize(count);
        if(w%3==0 && w<W) dil[w].resize(count);
        string file="w"+to_string(w)+".bin";
        ifstream in(file,ios::binary|ios::ate);loaded=0;
        if(in) {
            auto bytes=in.tellg(); assert(bytes>=0 && bytes%24==0);
            loaded=bytes/24; assert(loaded<=count); in.seekg(0);
            in.read(reinterpret_cast<char*>(f[w].data()),bytes); assert(in);
            in.close();
        }
        if(loaded==count && (w%3!=0 || w==W)) continue;
        if(w%3==0 && loaded<count) prep();
        idx=filled=0;
        bool done=visit(w,1,0);
        if(filled) {
            ofstream out(file,ios::binary|ios::app);
            out.write(reinterpret_cast<const char*>(f[w].data()+loaded),24LL*filled);
            out.close(); assert(out);
        }
        if(filled && (w%3==0 || !done))
            cout<<"weight "<<w<<": "<<idx<<"/"<<count<<"  seconds "<<elapsed()<<endl;
        if(!done) return 0;
        assert(idx==count);
    }
    cout<<"COMPLETE"<<endl;
}
'''
(work/"scan.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","scan.cpp","-o","scan"],cwd=work,check=True)
subprocess.run(["./scan","222"],cwd=work,check=True)
from fractions import Fraction
from math import factorial, prod
import struct
def check(parts, h, expected):
    w=sum(parts)
    from functools import cache
    @cache
    def p(t,e):
        if t==0: return 1
        if t<e: return 0
        return p(t,e+1)+p(t-e,e)
    t=k=0
    for e in sorted(parts,reverse=True):
        t+=e; k+=p(t,e+1)
    path=work/f"w{w}.bin"
    if not path.exists() or path.stat().st_size<24*(k+1): return
    with path.open("rb") as f:
        f.seek(24*k); digits=struct.unpack("=QQQ",f.read(24))
    C=24**h*factorial(h)*prod(prod(range(1,2*e+4,2)) for e in parts)
    N=expected*C
    assert N.denominator==1 and N%5**57==sum(x*5**(19*i) for i,x in enumerate(digits))
    print("Independent exact-fraction check passed:",h,tuple(e+1 for e in parts))
check((1,1,3,7),5,Fraction(27629,33177600))
check((11,52),22,Fraction(69587370504007,166279704997990466395438288446099920833556250624000000))
```
