```python
import itertools
import math
import os
import shutil
import subprocess
import tempfile
from collections import Counter
from fractions import Fraction
import sympy as sp

def orbit(m):
    out = set()
    for p in itertools.permutations(range(3)):
        for q in itertools.permutations(range(3)):
            cells = [(p[i], q[j]) for i in range(3) for j in range(3)
                     if m >> (3*i+j) & 1]
            for tr in (False, True):
                out.add(sum(1 << (3*j+i if tr else 3*i+j) for i,j in cells))
    return out

seen = set()
reps = []
for m in [7, 273, *range(512)]:
    if m not in seen:
        reps.append(m)
        seen.update(orbit(m))
assert len(seen) == 512 and sum(len(orbit(m)) for m in reps) == 512

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint64_t;
using I = long long;
struct Node {
    U m;
    int r;
    array<unsigned char,16> eq{};
    vector<int> cov, lower;
};
vector<Node> a;
unordered_map<U,int> ids;
U tab[16][7][128], hyp[511];
int col[49], line[4]={0,3,5,6};
U permute(U x,int g) {
    U out=0;
    for(int i=0;i<7;i++,x>>=7) out |= tab[g][i][x&127];
    return out;
}
int rankof(U m) {
    unsigned basis[9]={}; int rank=0;
    while(m) {
        unsigned v=col[__builtin_ctzll(m)]; m &= m-1;
        while(v) {
            int k=31-__builtin_clz(v);
            if(!basis[k]) {basis[k]=v; ++rank; break;}
            v^=basis[k];
        }
    }
    return rank;
}
int getid(U x) {
    auto it=ids.find(x);
    if(it!=ids.end()) return it->second;
    int i=a.size();
    Node n{}; n.m=x; n.r=rankof(x);
    for(int g=0;g<16;g++) {
        int c=ids.emplace(permute(x,g),16*i+g).first->second;
        assert(c/16==i);
        n.eq[g]=c%16;
    }
    a.push_back(move(n));
    return i*16;
}
I narrow(__int128 v) {
    assert(v>=LLONG_MIN && v<=LLONG_MAX);
    return (I)v;
}
int main(int argc,char** argv) {
    U full=(U(1)<<49)-1;
    for(int u=1;u<=7;u++) for(int v=1;v<=7;v++) {
        int j=7*(u-1)+v-1;
        for(int k=0;k<3;k++) if(u>>k&1) col[j]|=v<<(3*k);
        for(int b=1;b<512;b++)
            if(!__builtin_parity(unsigned(col[j]&b))) hyp[b-1]|=U(1)<<j;
    }
    for(int g=0;g<16;g++) for(int i=0;i<7;i++) for(int b=0;b<128;b++)
        for(int j=0;j<7;j++) if(b>>j&1) {
            int u=i+1,v=j+1;
            if(__builtin_parity(unsigned(u))) u^=line[g/4];
            if(__builtin_parity(unsigned(v))) v^=line[g%4];
            tab[g][i][b]|=U(1)<<(7*(u-1)+v-1);
        }
    ids.reserve(750000);
    assert(getid(full)==0);
    for(size_t i=0;i<a.size();i++) {
        U x=a[i].m; int r=a[i].r;
        vector<int> c;
        for(U h:hyp) if((x&h)!=x) {
            int z=getid(x&h);
            if(a[z/16].r==r-1) c.push_back(z);
        }
        sort(c.begin(),c.end());
        c.erase(unique(c.begin(),c.end()),c.end());
        a[i].cov=move(c);
    }
    vector<int> level[10],sizeorb(a.size());
    I sizes[10]={};
    for(size_t i=0;i<a.size();i++) {
        for(int g=0;g<16;g++) sizeorb[i]+=(a[i].eq[g]==g);
        sizes[a[i].r]+=sizeorb[i];
        level[a[i].r].push_back(i);
    }
    cout<<"AMBIENT"; for(I s:sizes) cout<<" "<<s; cout<<endl;
    ids.clear(); ids.rehash(0);

    // Every incidence row counts actual subflats, grouped by the 16 translations.
    vector<int> stamp(a.size()*16,-1), touched, queue;
    vector<unsigned char> count(a.size());
    for(int i=0;i<(int)a.size();i++) {
        touched.clear(); queue.clear(); queue.push_back(16*i);
        for(size_t k=0;k<queue.size();k++) {
            int z=queue[k],g=z%16;
            for(int c:a[z/16].cov) {
                int w=c/16, target=16*w+a[w].eq[(c%16)^g];
                if(stamp[target]==i) continue;
                stamp[target]=i; queue.push_back(target);
                if(!count[w]++) touched.push_back(w);
            }
        }
        a[i].lower.reserve(touched.size());
        for(int w:touched) {
            a[i].lower.push_back(w*32+count[w]);
            count[w]=0;
        }
    }
    // p[d] is (1+x+...+x^d)/(1+x)^d in t=x/(1+x)^2.
    I p[10][5]={}; p[0][0]=p[1][0]=1;
    for(int d=2;d<=9;d++) for(int j=0;j<=d/2;j++)
        p[d][j]=p[d-1][j]-(j?p[d-2][j-1]:0);
    for(int arg=1;arg<argc;arg++) {
        int m=atoi(argv[arg]); U R=0;
        for(int u=1;u<=7;u++) for(int v=1;v<=7;v++) {
            int i=find(line+1,line+4,u)-(line+1);
            int j=find(line+1,line+4,v)-(line+1);
            bool keep=m<0 ? (i==3 && j==3) :
                            (i==3 || j==3 || (m>>(3*i+j)&1));
            if(keep) R|=U(1)<<(7*(u-1)+v-1);
        }
        vector<unsigned char> active(a.size());
        vector<array<I,5>> F(a.size());
        vector<I> chains(a.size());
        I G[5]={}, profile[10]={};
        for(int r=0;r<=9;r++) for(int i:level[r]) {
            // Canonical deduplication: retain the unique span of each intersection.
            if(rankof(a[i].m&R)!=r) continue;
            active[i]=1; profile[r]+=sizeorb[i];
            if(!r) {F[i][0]=chains[i]=1; continue;}
            I sums[9][5]={};
            for(int e:a[i].lower) {
                int w=e/32,n=e%32;
                if(!active[w]) continue;
                int s=a[w].r;
                if(s==r-1) chains[i]=narrow((__int128)n*chains[w]+chains[i]);
                for(int j=0;j<=s/2;j++)
                    sums[s][j]=narrow((__int128)n*F[w][j]+sums[s][j]);
            }
            // Invert B_st=(-1)^d [d+1]_x (Prop. 4.6).
            // For H at the top use [d]_x instead (Prop. 4.7).
            __int128 out[5]={};
            for(int s=0;s<r;s++) {
                int d=r-s, b=d-(r==9), sign=d%2?1:-1;
                for(int j=0;j<=s/2;j++) for(int k=0;k<=b/2;k++)
                    out[j+k]+=(__int128)sign*sums[s][j]*p[b][k];
            }
            for(int j=0;j<5;j++) {
                assert(out[j]>=0);
                if(r==9) G[j]=narrow(out[j]); else F[i][j]=narrow(out[j]);
            }
        }
        assert(profile[9]==1);
        cout<<"CASE "<<m;
        for(I x:G) cout<<" "<<x;
        cout<<" "<<chains[0];
        for(I n:profile) cout<<" "<<n;
        cout<<endl;
    }
}
'''
compiler = next((p for name in ('c++','g++','clang++') if (p:=shutil.which(name))), None)
if not compiler:
    print("NO C++ COMPILER")
else:
    with tempfile.TemporaryDirectory() as td:
        exe = os.path.join(td, 'tensor')
        subprocess.run([compiler,'-O3','-std=c++17','-x','c++','-','-o',exe],
                       input=src, text=True, check=True)
        run = subprocess.run([exe,*map(str,[-1,*reps])],text=True,
                             stdout=subprocess.PIPE,check=True)
    t = sp.Symbol('t')
    rows = {}
    counts = Counter()
    for ln in run.stdout.splitlines():
        if ln.startswith('AMBIENT'):
            print(ln)
            continue
        _,m,*rest = ln.split()
        m = int(m)
        a = list(map(int,rest))
        g = tuple(a[:5])
        poly = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ)
        sf = poly.sqf_part()
        sturm = sf.sturm()
        def var(signs):
            ss = [s for s in signs if s]
            return sum(a!=b for a,b in zip(ss,ss[1:]))
        V = (var([sp.sign(q.LC())*(-1)**q.degree() for q in sturm]),
             var([sp.sign(q.eval(0)) for q in sturm]))
        rows[m] = g
        if m != -1:
            counts[sf.degree(),*V] += len(orbit(m))
        print("mask",m,"weight",1 if m<0 else len(orbit(m)),"G",g,
              "Sturm",V,"maxflags",a[5],"flat_profile",a[6:])
        if V[0]-V[1] != sf.degree():
            print("ROOT DEFICIT", m, poly.as_expr(), sf.degree(), V)
    assert rows[-1] == (1071,227757,3296135,6771618,1165297)
    print("orbit reps",len(reps),"weighted (squarefree degree,Vminus,Vzero)",dict(counts))
    def eval_int(g,z):
        n,d=z.numerator,z.denominator
        return sum(c*n**i*d**(4-i) for i,c in enumerate(g))
    grid = sorted({Fraction(-p,q) for p in range(1,17) for q in range(1,257)})
    # Seek simple common rational separators, certified by integer evaluations.
    new = [rows[m] for m in reps]
    def common(z,sgn):
        return all(sgn*eval_int(g,z)>0 for g in new)
    ordered = sorted(grid,key=lambda z:(abs(z.numerator)+z.denominator,z.denominator))
    for middle in ordered:
        if not common(middle,1): continue
        left = next((z for z in ordered if z<middle and common(z,-1)),None)
        right = next((z for z in ordered if z>middle and common(z,-1)),None)
        if left is not None and right is not None:
            zs = [left,middle,right]
            print("common separators",zs,"minimum signed cleared evaluations",
                  [min(s*eval_int(g,z) for g in new) for z,s in zip(zs,[-1,1,-1])])
            break
```
