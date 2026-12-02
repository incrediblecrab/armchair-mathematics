```python
import os, shutil, subprocess, tempfile, time
from pathlib import Path
from math import comb
import sympy as sp

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="chow73-", dir=".")).resolve()
print("Work directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using I=int64_t;
using Code=uint16_t;
using Poly=array<I,5>;
struct Edge { int lo,hi; };

struct Index {
    vector<int> slot=vector<int>(16);
    vector<U> key;
    static U hashkey(U x) {
        x^=x>>30; x*=0xbf58476d1ce4e5b9ULL;
        x^=x>>27; x*=0x94d049bb133111ebULL; return x^(x>>31);
    }
    int locate(U x) {
        int mask=int(slot.size())-1, i=hashkey(x)&mask;
        while(slot[i] && key[slot[i]-1]!=x) i=(i+1)&mask;
        return i;
    }
    int get(U x) {
        if(10*(key.size()+1)>7*slot.size()) {
            slot.assign(2*slot.size(),0);
            for(int j=0;j<(int)key.size();++j) slot[locate(key[j])]=j+1;
        }
        int i=locate(x);
        if(slot[i]) return slot[i]-1;
        key.push_back(x); slot[i]=key.size(); return slot[i]-1;
    }
};

template<int Q> struct Field {
    int powq[10]; vector<Code> norm;
    vector<vector<Code>> tab[10];
    Field() {
        powq[0]=1;
        for(int i=1;i<=9;++i) powq[i]=Q*powq[i-1];
        norm.resize(powq[9]);
        for(int v=1;v<powq[9];++v) {
            int w=v,neg=0,lead=0;
            for(int i=0;w;++i,w/=Q) {
                lead=w%Q; neg+=((Q-lead)%Q)*powq[i];
            }
            norm[v]=(lead==1?v:neg);
        }
        for(int d=1;d<=9;++d) tab[d].resize(powq[d]);
    }
    // Quotient by v: clear its leading pivot, drop that coordinate,
    // and normalize the remaining projective column.
    const Code* quotient(int d,int v) {
        auto &t=tab[d][v];
        if(!t.empty()) return t.data();
        assert(v && norm[v]==v);
        int p=0; while(powq[p+1]<=v) ++p;
        assert(v/powq[p]==1);
        t.resize(powq[d]);
        for(int w=0;w<powq[d];++w) {
            int c=(w/powq[p])%Q, u=0;
            if(!c) u=(w%powq[p])+(w/powq[p+1])*powq[p];
            else if(Q==2) {
                int a=w^v; u=(a%powq[p])+(a/powq[p+1])*powq[p];
            } else {
                int a=w,b=v;
                for(int i=0;i<d;++i,a/=Q,b/=Q)
                    if(i!=p) u+=((a%Q+Q*Q-c*(b%Q))%Q)*powq[i-(i>p)];
            }
            t[w]=norm[u];
        }
        return t.data();
    }
    int rank(vector<Code> v) {
        int k=0;
        for(int i=0;i<(int)v.size();++i) if(v[i]) {
            auto t=quotient(9-k,v[i]); ++k;
            for(int j=i+1;j<(int)v.size();++j) v[j]=t[v[j]];
        }
        return k;
    }
};

template<int N> struct Lattice {
    vector<Edge> edges[9][N];
    int sz[10]={1}, n;
    vector<Poly> h[10];

    template<int Q> void build(Field<Q>& f,vector<Code> cols) {
        n=cols.size();
        using Row=array<Code,N>;
        vector<Row> cur(1);
        copy(cols.begin(),cols.end(),cur[0].begin());
        vector<U> fibre(f.powq[9]);
        U full=(U(1)<<n)-1;
        for(int k=0;k<9;++k) {
            vector<Row> next;
            Index ids;
            for(int i=0;i<(int)cur.size();++i) {
                const auto &v=cur[i];
                for(int j=0;j<n;++j) fibre[v[j]]|=U(1)<<j;
                U flat=fibre[0], left=full^flat;
                while(left) {
                    int j=__builtin_ctzll(left);
                    U added=fibre[v[j]];
                    int g=ids.get(flat|added);
                    if(g==(int)next.size()) {
                        const Code* t=f.quotient(9-k,v[j]);
                        next.emplace_back();
                        for(int a=0;a<n;++a) next.back()[a]=t[v[a]];
                    }
                    edges[k][j].push_back({i,g});
                    left^=added;
                    fibre[v[j]]=0;
                }
                fibre[0]=0;
            }
            cur.swap(next); sz[k+1]=cur.size();
        }
        assert(sz[9]==1);
    }

    template<int W> void transfer(int b) {
        vector<array<I,W>> z[10];
        for(int a=0;a<=b;++a) z[a].resize(sz[a]);
        for(int i=0;i<sz[b];++i)
            for(int l=0;l<W;++l) z[b][i][l]=h[b][i][l];
        // Unique increasing minimum-label chain in every flat interval.
        // Traversing it backwards sums each containing rank-b flat once.
        for(int j=n-1;j>=0;--j) for(int a=b-1;a>=0;--a)
            for(auto e:edges[a][j])
                for(int l=0;l<W;++l) z[a][e.lo][l]+=z[a+1][e.hi][l];
        for(int a=0;a<b;++a) {
            int d=b-a, sign=(d%2?1:-1);
            for(int i=0;i<sz[a];++i) {
                if(b==9) assert(z[a][i][0]==1);
                I s=0;
                for(int l=0;l<5 && l<=9-a;++l) {
                    if(l<W) s+=z[a][i][l];
                    if(l>d && l-d-1<W) s-=z[a][i][l-d-1];
                    h[a][i][l]+=sign*s;
                }
            }
        }
    }

    void invert() {
        // A H* = Z(-x), A_FG = (-1)^d (1+x+...+x^d).
        // Work modulo x^5; palindromicity fixes the other coefficients.
        for(int a=0;a<=9;++a) {
            h[a].resize(sz[a]); int d=9-a;
            if(d<5) for(auto &v:h[a]) v[d]=(d%2?-1:1);
        }
        for(int b=9;b>=1;--b) {
            switch(min(5,max(1,9-b))) {
                case 1: transfer<1>(b); break; case 2: transfer<2>(b); break;
                case 3: transfer<3>(b); break; case 4: transfer<4>(b); break;
                case 5: transfer<5>(b); break;
            }
        }
    }
};

template<int Q,int N> void run(int mask) {
    static Field<Q> f;
    vector<Code> cols;
    if(Q==3) {
        vector<Code> A(9),B(9);
        for(int i=0;i<9;++i) {
            auto e=[&](int j){return f.powq[(i+j)%9];};
            cols.push_back(e(0));
            A[i]=f.norm[e(0)+e(1)+e(3)];
            B[i]=f.norm[e(0)+e(2)+((mask>>i&1)?1:2)*e(3)];
        }
        for(int i=0;i<9;++i)
            assert(f.rank({A[i],B[i],cols[(i+1)%9],cols[(i+2)%9]})
                   ==((mask>>i&1)?3:4));
        if(mask==3)
            assert(f.rank({A[0],B[0],cols[1],cols[2],A[1],B[1],cols[3]})==5);
        cols.insert(cols.end(),A.begin(),A.end());
        cols.insert(cols.end(),B.begin(),B.end());
    } else {
        for(int i=0;i<7;++i) {
            auto e=[&](int j){return 1<<((i+j)%7);};
            int a=e(0)^e(1)^e(3), b=e(0)^e(2)^e(3);
            for(int t=0;t<2;++t) {
                cols.push_back(a^(t*128)); cols.push_back(b^(t*256));
                cols.push_back(e(0)^(t*384));
            }
        }
        const int extras[]={127,128,256,384};
        for(int i=0;i<4;++i) if(mask>>i&1) cols.push_back(extras[i]);
    }
    assert(f.rank(cols)==9);
    Lattice<N> p; p.build(f,cols); p.invert();
    for(auto s:p.sz) cout<<s<<" ";
    for(auto v:p.h[0][0]) cout<<v<<" ";
    cout<<endl;
}
int main() {
    int q,m;
    while(cin>>q>>m) { if(q==3) run<3,27>(m); else run<2,46>(m); }
}
'''
(work/"calc.cpp").write_text(src)
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if not compiler:
    print("No C++ compiler; use a vectorized Python implementation next turn.")
else:
    subprocess.run([compiler, "-O3", "-std=c++17", str(work/"calc.cpp"),
                    "-o", str(work/"calc")], check=True)
    driver = r'''
import subprocess, time, sys, json
from pathlib import Path
from math import comb
import sympy as sp
work=Path(__file__).resolve().parent
cache=work/"results.jsonl"
done={(d["q"],d["mask"]) for d in map(json.loads,cache.read_text().splitlines())} if cache.exists() else set()
def rotate(m,k): return ((m<<k)|(m>>(9-k)))&511
reps=[m for m in range(512) if m==min(rotate(m,k) for k in range(9))]
assert len(reps)==60 and 3 in reps
cases=[(3,m) for m in [3]+[m for m in reps if m!=3]]+[(2,m) for m in range(16)]
budget=float(sys.argv[1])
x=sp.Symbol("x")
with subprocess.Popen([str(work/"calc")],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) as p:
    start=time.monotonic()
    slow=0
    for q,m in cases:
        if (q,m) in done: continue
        if time.monotonic()-start+max(8,1.8*slow)>budget: break
        t=time.monotonic()
        p.stdin.write(f"{q} {m}\n"); p.stdin.flush()
        line=p.stdout.readline()
        if not line: raise RuntimeError(f"worker stopped: field={q} mask={m} exit={p.poll()}")
        v=list(map(int,line.split())); assert len(v)==15
        flats=v[:10]; h=v[10:]+v[10:14][::-1]
        g=[]
        for i in range(5): g.append(h[i]-sum(g[j]*comb(8-2*j,i-j) for j in range(i)))
        H=sp.Poly.from_list(h[::-1],x)
        count=int(H.count_roots(-sp.oo,0))
        degree=int(H.degree())
        assert H.eval(0)>0 and degree==8
        # A deficient distinct-root count alone would not rule out multiplicities.
        multcount=sum(int(e)*int(f.count_roots(-sp.oo,0)) for f,e in H.sqf_list()[1])
        vals=[g[0],sum(a*(-1)**i*32**(4-i) for i,a in enumerate(g)),
              sum(a*(-1)**i*4**(4-i) for i,a in enumerate(g)),
              sum(a*(-1)**i for i,a in enumerate(g)),g[-1]]
        signs=[(a>0)-(a<0) for a in vals]
        d=dict(q=q,mask=m,flats=flats,H=h,G=g,negative_distinct=count,
               negative_multiplicity=multcount,separator_signs=signs)
        with cache.open("a") as out: print(json.dumps(d),file=out)
        done.add((q,m))
        dt=time.monotonic()-t; slow=max(slow,dt)
        print(q,m,"flats",sum(flats),"G",g,"roots",count,multcount,"signs",signs,
              "sec",round(dt,2),flush=True)
        if m==3 and q==3: print("initial flats by rank",flats,"initial H",h,flush=True)
        if multcount!=degree: print("CANDIDATE",d,flush=True); break
    p.stdin.close()
print("completed",len(done),"/ 76; cache",cache,flush=True)
'''
    (work/"sweep.py").write_text(driver)
    import sys
    subprocess.run([sys.executable, "-u", str(work/"sweep.py"),
                    str(max(10,265-(time.monotonic()-start)))],check=True)
```
