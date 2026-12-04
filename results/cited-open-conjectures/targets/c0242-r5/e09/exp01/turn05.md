```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE, TimeoutExpired
from time import monotonic
from bisect import bisect_left
from itertools import product
from collections import Counter
import shutil
from sympy import primerange

N, K = 8211, 4092
todo = [203,219,220,221,222,223,423,424,425,426,427,801,802,819,
        929,930,931,932,933,1265,1266,1267,1268,1269,1691,1692,1693,
        1694,1695,2233,2433,2434,2435,2436,2437,2655,3065]
B = [1]
for k in range(1,K+1):
    B.append(-B[-1]*(N-k+1)//k)
H = [b*k*(N-k)//(N*(N-1)) for k,b in enumerate(B)]
ends = sorted(N-int(p) for p in primerange(K+14,N) if 2 <= N-p <= K)
assert all(N-e > N//2 for e in ends)

# Each invocation is independent. A state cap, probe cap, time limit, or
# nonempty final stage is OPEN, never an exclusion.
cpp = r'''
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <vector>
using namespace std;
struct Col { int b,h; };
struct Join {
    int p,t,u,e,d,m,l,oldw,neww,nbits;
    size_t nr,limit;
    bool stopped=false;
    const vector<int8_t>& old;
    vector<int8_t>& out;
    vector<Col> c;
    vector<int32_t> head,link;
    vector<uint32_t> key;
    Join(int p_,int t_,int u_,int e_,const vector<int8_t>& a,vector<int8_t>& o)
       :p(p_),t(t_),u(u_),e(e_),old(a),out(o) {
        d=e-u; oldw=u-t+1; neww=e-t+1; c.resize(neww);
        for(auto& col:c) cin>>col.b>>col.h;
    }
    int wrap(int x) const { return x<0 ? x+p : (x>=p ? x-p : x); }
    uint32_t hashkey(uint32_t x) const {
        x ^= x>>16; x *= 0x7feb352dU; x ^= x>>15; x *= 0x846ca68bU; x ^= x>>16;
        return x & ((1U<<nbits)-1);
    }
    void table(int j,int b,int h,int i) {
        if(j<0) {
            uint32_t k=uint32_t(b*p+h), slot=hashkey(k);
            key[i]=k; link[i]=head[slot]; head[slot]=i; return;
        }
        Col x=c[oldw+l+j];
        table(j-1,wrap(b-x.b),wrap(h-x.h),3*i);
        table(j-1,b,h,3*i+1);
        table(j-1,wrap(b+x.b),wrap(h+x.h),3*i+2);
    }
    void probe(int j,int b,int h,int i,const int8_t* a) {
        if(stopped) return;
        if(j>=0) {
            Col x=c[oldw+j];
            probe(j-1,wrap(b-x.b),wrap(h-x.h),3*i,a);
            probe(j-1,b,h,3*i+1,a);
            probe(j-1,wrap(b+x.b),wrap(h+x.h),3*i+2,a);
            return;
        }
        uint32_t k=(b?p-b:0)*p+(h?p-h:0);
        for(int z=head[hashkey(k)];z!=-1;z=link[z]) if(key[z]==k) {
            if(out.size()/neww>=limit) { stopped=true; return; }
            size_t pos=out.size(); out.resize(pos+neww);
            int8_t* w=out.data()+pos;
            memcpy(w,a,oldw);
            int li=i,ri=z;
            for(int j=0;j<l;++j) { w[oldw+j]=li%3-1; li/=3; }
            for(int j=0;j<m;++j) { w[oldw+l+j]=ri%3-1; ri/=3; }
        }
    }
    bool execute() {
        size_t ns=old.size()/oldw;
        double best=1e100;
        m=0;
        for(int j=0;j<=min(d,14);++j) {
            double cost=max(pow(3.,j),ns*pow(3.,d-j));
            if(cost<best) { best=cost;m=j; }
        }
        l=d-m;
        if(l>16 || ns*pow(3.,l)>125000000.) return false;
        nr=1;for(int j=0;j<m;++j) nr*=3;
        nbits=0;while((1U<<nbits)<nr) ++nbits;
        head.assign(1U<<nbits,-1);link.resize(nr);key.resize(nr);
        table(m-1,0,0,0);
        limit=min(size_t(4200000),size_t(150000000/neww));
        size_t est=size_t(min(double(limit),20+1.12*ns*pow(3.,d)/(double(p)*p)));
        out.reserve(est*neww);
        for(size_t s=0;s<ns && !stopped;++s) {
            const int8_t* w=old.data()+s*oldw;
            int b=0,h=0;
            for(int j=0;j<oldw;++j) { b+=w[j]*c[j].b;h+=w[j]*c[j].h; }
            probe(l-1,wrap(b%p),wrap(h%p),0,w);
        }
        return !stopped;
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int t,nst; if(!(cin>>t>>nst)) return 1;
    vector<int8_t> a(1,1);
    int u=t;
    for(int s=0;s<nst;++s) {
        int p,e;cin>>p>>e;
        vector<int8_t> out;
        Join J(p,t,u,e,a,out);
        if(!J.execute()){ cout<<"OPEN "<<p<<"\n";return 0; }
        size_t cnt=out.size()/(e-t+1);
        cout<<p<<" "<<cnt<<"\n";
        if(!cnt) return 0;
        a.swap(out);u=e;
    }
}
'''
def payload(t, stages):
    lines = [f"{t} {len(stages)}"]
    for p,e,cols in stages:
        assert len(cols)==e-t+1
        lines.append(f"{p} {e}")
        lines.extend(f"{b%p} {h%p}" for b,h in cols)
    return "\n".join(lines)+"\n"

with TemporaryDirectory(prefix="foldjoin-") as tmp:
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if not cc:
        print("No C++ compiler. No additional exclusions.")
    else:
        f=Path(tmp)/"join.cpp"; exe=Path(tmp)/"join"
        f.write_text(cpp)
        run([cc,"-std=c++17","-O3",str(f),"-o",str(exe)],check=True)
        def search(t,stages,limit):
            return run([str(exe)],input=payload(t,stages),text=True,
                       stdout=PIPE,check=True,timeout=limit).stdout.splitlines()
        # Verify multiplicities, digit reconstruction, and multi-stage use
        # against exhaustive ternary enumeration, including residue collisions.
        t=0
        test=[(5,5,[(1,0),(2,1),(3,2),(4,3),(0,4),(1,0)]),
              (7,9,[(j*j+1,3*j+2) for j in range(10)])]
        ctl=[(1,)]
        counts=[]
        for p,e,cols in test:
            ctl=[w+x for w in ctl for x in product((-1,0,1),repeat=e+1-len(w))
                 if all(sum(v*c[h] for v,c in zip(w+x,cols))%p==0 for h in (0,1))]
            counts.append(f"{p} {len(ctl)}")
        assert search(0,test,5)==counts
        print("control",counts,flush=True)
        start=monotonic()
        left=[]; excluded=Counter()
        for t in todo:
            budget=238-(monotonic()-start)
            if budget<2:
                left.append(t); continue
            stages=[]
            for e in ends[bisect_left(ends,t):][:9]:
                p=N-e
                stages.append((p,e,list(zip(B[t:e+1],H[t:e+1]))))
            try:
                trace=search(t,stages,min(50,budget))
            except TimeoutExpired:
                print(t,"OPEN: timeout",flush=True); left.append(t); continue
            print(t,"; ".join(trace),flush=True)
            if trace and trace[-1].split()[-1]=="0" and not trace[-1].startswith("OPEN"):
                excluded[len(trace)]+=1
            else:
                left.append(t)
        print("additional exclusions by stage",sorted(excluded.items()),
              "remaining",left,"seconds",round(monotonic()-start,1),flush=True)
```
