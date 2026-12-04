```python
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U = uint64_t;
using I = int64_t;
using W = array<int,8>;

int pc(U x) { return __builtin_popcountll(x); }
int idx(U x) { return __builtin_ctzll(x); }
U bit(int i) { return U(1)<<i; }

vector<W> marks;
void generate(W &w, int i) {
    if (i<8) {
        for (int x=w[i-1]+1; x<=32-(7-i); ++x) {
            w[i]=x;
            generate(w,i+1);
        }
        return;
    }
    int g[8]={37-w[7]};
    for (int k=1;k<8;++k) g[k]=w[k]-w[k-1];
    for (int s=1;s<8;++s) {
        int j=0;
        while (j<8 && g[(j+s)%8]==g[j]) ++j;
        if (j<8 && g[(j+s)%8]>g[j]) return;
    }
    marks.push_back(w);
}

struct Search {
    int a, n=0, hi[35], tm[56], winT[56], win4[35], nt=0;
    U shift[37], conflict[56], force[56];
    I h[256], loss[35], gain[56], best=-1;
    I passMoment=0, passPool=0, passRelax=0, nodes=0;
    int moment[37][37]={};
    W w{}, winner{};
    explicit Search(int a):a(a) {
        for (int t=0;t<37;++t) {
            shift[t]=0;
            for (int x:{0,1,2,a,a+1}) shift[t]|=bit((t+x)%37);
        }
        for (int x=1;x<37;++x) for (int y=x+1;y<37;++y)
            moment[x][y]=1<<(15-pc(shift[0]|shift[x]|shift[y]));
    }
    I cost(U q) const {
        I c=0;
        for (;q;q&=q-1) c+=loss[idx(q)];
        return c;
    }
    void record(I value,U chosen,U paid) {
        if (value<=best) return;
        bool acc[256]={};
        nt=0;
        for (U q=chosen;q;q&=q-1) {
            int m=tm[idx(q)];
            acc[m]=true;
            winT[nt++]=m;
        }
        for (int m=0;m<256;++m)
            if (pc(m)>=5 && !acc[255-m]) acc[m]=true;
        for (int j=0;j<35;++j) {
            win4[j]=hi[j]^((paid&bit(j))?255:0);
            acc[win4[j]]=true;
        }
        I check=0;
        for (int m=0;m<256;++m) if (acc[m]) {
            check+=h[m];
            for (int k=0;k<=m;++k) assert(!acc[k] || (m&k));
        }
        assert(check==value);
        winner=w;
        best=value;
    }
    void branch(U free,U paid,I val,U used) {
        ++nodes;
        if (val>best) record(val,used,paid);
        if (!free) return;
        I ub=val;
        for (U s=free;s;) {
            int i=idx(s);
            s&=s-1;
            U partners=s&conflict[i];
            s^=partners&-partners;
            ub+=gain[i];
        }
        if (ub<=best) return;
        int i=idx(free);
        free&=free-1;
        branch(free&~conflict[i],paid|force[i],
               val+gain[i]-cost(force[i]&~paid),used|bit(i));
        branch(free,paid,val,used);
    }
    void exact(W v,bool sieve) {
        w=v;
        if (sieve) {
            int M=0;
            for (int i=0;i<6;++i) for (int j=i+1;j<7;++j)
                for (int k=j+1;k<8;++k) M+=moment[v[j]-v[i]][v[k]-v[i]];
            if ((I(M)<<22)<=best) return;
            ++passMoment;
        }
        U u[256]={};
        h[0]=I(1)<<37;
        for (int i=0;i<8;++i) for (int j=0;j<(1<<i);++j) {
            int m=(1<<i)+j;
            u[m]=u[j]|shift[v[i]];
            h[m]=I(1)<<(37-pc(u[m]));
        }
        for (int b=1;b<256;b*=2) for (int z=0;z<256;z+=2*b)
            for (int j=0;j<b;++j) h[z+j]-=h[z+j+b];
        I pool=0,base=0;
        for (int m=0;m<256;++m) {
            if (pc(m)>=3) pool+=h[m];
            if (pc(m)>=5) base+=h[m];
        }
        if (pool<=best) return;
        if (sieve) ++passPool;
        int nf=0;
        for (int m=0;m<128;++m) if (pc(m)==4) {
            int f=h[m]>=h[255-m]?m:255-m;
            hi[nf]=f; loss[nf++]=h[f]-h[255-f]; base+=h[f];
        }
        assert(nf==35);
        n=0;
        I ub=base;
        for (int m=0;m<256;++m) if (pc(m)==3 && h[m]>h[255-m]) {
            tm[n++]=m; ub+=h[m]-h[255-m];
        }
        if (ub<=best) return;
        if (sieve) ++passRelax;
        sort(tm,tm+n,[this](int x,int y) {
            I d=h[x]-h[255-x],e=h[y]-h[255-y];
            return d!=e?d>e:x<y;
        });
        for (int i=0;i<n;++i) {
            int x=tm[i];
            gain[i]=h[x]-h[255-x];
            conflict[i]=force[i]=0;
            for (int j=0;j<n;++j) if (!(x&tm[j])) conflict[i]|=bit(j);
            for (int j=0;j<35;++j) if (!(x&hi[j])) force[i]|=bit(j);
        }
        record(base,0,0);
        for (int p=0;p<8;++p) {
            U used=0,paid=0;
            I val=base;
            for (int i=0;i<n;++i) if ((tm[i]&(1<<p))!=0) {
                I delta=gain[i]-cost(force[i]&~paid);
                if (delta>0) {
                    used|=bit(i);
                    paid|=force[i];
                    val+=delta;
                }
            }
            record(val,used,paid);
        }
        branch(bit(n)-1,0,base,0);
    }
    void printcert() const {
        printf("W"); for (int x:winner) printf(" %d",x);
        printf("; T"); for (int i=0;i<nt;++i) printf(" %d",winT[i]);
        printf("; F4"); for (int x:win4) printf(" %d",x);
        puts("");
    }
};

int main() {
    setbuf(stdout,nullptr);
    auto start=chrono::steady_clock::now();
    W w{};
    generate(w,1);
    assert(marks.size()==1043460);
    const W warm[]={
        {0,1,4,5,6,9,10,11},{0,1,2,3,4,5,6,7},
        {0,5,6,7,8,12,13,14},{0,6,7,8,9,14,15,16},
        {0,7,8,9,10,16,17,18},{0,8,9,10,11,18,19,20},
        {0,9,10,11,12,20,21,22},{0,1,12,13,14,24,25,26},
        {0,1,12,13,14,24,25,26},{0,1,2,3,14,15,16,25},
        {0,1,2,3,15,16,17,24},{0,1,2,3,16,17,18,23},
        {0,1,2,17,18,19,20,21}
    };
    I global=-1;
    for (int a:{5,13,6,12,17,7,8,9,10,11,14,15,16}) {
        Search s(a);
        s.exact(warm[a-5],false);
        s.exact(W{0,1,2,3,4,5,6,7},false);
        for (size_t j=0;j<marks.size();++j) {
            s.exact(marks[j],true);
            if ((j&8191)==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>255) {
                printf("Partial a=%d, completed %zu orbits, incumbent %lld\n",a,j+1,(long long)s.best);
                s.printcert();
                return 0;
            }
        }
        printf("a=%d exact optimum=%lld; passed moment/pool/relaxed=%lld/%lld/%lld; branch nodes=%lld\n",
               a,(long long)s.best,(long long)s.passMoment,(long long)s.passPool,
               (long long)s.passRelax,(long long)s.nodes);
        if (s.best>global) { global=s.best; s.printcert(); }
    }
    printf("Exhaustive global optimum: %lld of %lld\n",(long long)global,1LL<<32);
}
"""
cxx = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cxx is None:
    print("Native compiler unavailable; turn 1 strict-excess exclusion still applies.")
else:
    with tempfile.TemporaryDirectory() as td:
        p = Path(td)
        (p / "search.cc").write_text(src)
        subprocess.run([cxx, "-O3", "-march=native", "-std=c++17",
                        str(p / "search.cc"), "-o", str(p / "search")], check=True)
        subprocess.run([str(p / "search")], check=True, timeout=275)
```
