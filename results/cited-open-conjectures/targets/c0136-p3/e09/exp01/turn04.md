```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial, gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import struct
import subprocess

# Generate and inspect the table in the same run; no cross-turn files are needed.
src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <vector>
using namespace std;
using U=uint64_t;
using L=__uint128_t;
constexpr int W=63;
constexpr U B=19073486328125ULL;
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
int P[66][67],inc[65][65][65],parts[65],w,g,idx;
U bin[65][65];
vector<Z> f[65],dil[65];
Z odd[65];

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
struct Groups {int e[64]{},c[64]{},l=0;};
struct Split {
    const Plan &plan;
    const Groups &gr;
    Acc sums[23]{};
    bool slow;
    void term(int t,int i,int j,U m) {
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
        for(int k=0;k<=c;k++) {
            int ii=i+inc[e][k][t],jj=j+inc[e][c-k][v];
            U mult=m*bin[c][k];
            if(pos+1==gr.l) term(t+k*e,ii,jj,mult);
            else dfs(pos+1,t+k*e,v+(c-k)*e,ii,jj,mult);
        }
    }
};
Z calc(int n) {
    int zeros=w%3;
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
    if(n==1) return odd[w+1];
    int u=parts[0],rt=w-u,tail=rank_change(parts+1,n-1,-1,0);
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
        for(int x : {b,a}) if(x>=2) {wt+=x-1;k+=P[wt][x];++nn;}
        Z z=with_ones(g-1,k,wt,nn,(a==0)+(b==0),(a==1)+(b==1));
        ans.add(z,U(12*g)*(a==b ? 1:2));
        Groups gr=all;
        int fixed=0;
        if(a==b) {fixed=gr.e[0]; --gr.c[0];}
        Split s{plans[u][a],gr,{},n-1>37};
        s.dfs(0,fixed,0,0,0,1);
        for(int h=1;h<g;h++) {
            const Acc &v=s.sums[h];
            if(v.x || v.y || v.z) ans.add(v.reduce(),bin[g][h]);
        }
    }
    return ans.reduce();
}
void visit(int rem,int lo,int n) {
    parts[n]=rem;
    f[w][idx]=calc(n+1);
    if(w%3==0 && w<W) dil[w][idx]=times(f[w][idx],3*(2*g-2+n+1));
    ++idx;
    for(int e=rem/2;e>=lo;e--) {
        parts[n]=e;
        visit(rem-e,e,n+1);
    }
}
int main() {
    static_assert(sizeof(Z)==24);
    for(int e=1;e<=66;e++) P[0][e]=1;
    for(int e=W;e>=1;e--) for(int t=1;t<=W;t++)
        P[t][e]=P[t][e+1]+(t>=e?P[t-e][e]:0);
    for(int e=1;e<=W;e++) for(int t=0;t<=W;t++)
        for(int k=1;t+k*e<=W;k++)
            inc[e][k][t]=inc[e][k-1][t]+P[t+k*e][e+1];
    for(int n=0;n<=W;n++) {
        bin[n][0]=bin[n][n]=1;
        for(int j=1;j<n;j++) bin[n][j]=bin[n-1][j-1]+bin[n-1][j];
    }
    odd[0]={1,0,0}; for(int d=1;d<=64;d++) odd[d]=times(odd[d-1],2*d+1);
    f[0]={{1,0,0}}; dil[0]={{3,0,0}};
    for(w=1;w<=W;w++) {
        g=w/3+1;
        int count=P[w][1]; f[w].resize(count);
        if(w%3==0 && w<W) dil[w].resize(count);
        if(w%3==0) prep();
        idx=0; visit(w,1,0); assert(idx==count);
        if(w==12 || w==54 || w==W) {
            ofstream out("w"+to_string(w),ios::binary);
            out.write(reinterpret_cast<const char*>(f[w].data()),24LL*count);
            out.close(); assert(out);
        }
    }
}
'''

with TemporaryDirectory(dir=".") as tmp:
    work = Path(tmp)
    (work/"scan.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","scan.cpp","-o","scan"],cwd=work,check=True)
    subprocess.run(["./scan"],cwd=work,check=True)
    tables = {w:(work/f"w{w}").read_bytes() for w in (12,54,63)}

g, W, B = 22, 63, 5**19
M = B**3
H = 24**g * factorial(g)
odd = [prod(range(1,2*a+2,2)) for a in range(65)]
limb = struct.Struct("=QQQ")

def v5(x):
    assert x
    v = 0
    while x%5 == 0:
        x //= 5
        v += 1
    return v

@cache
def p(t,e):
    if t == 0: return 1
    if t < e: return 0
    return p(t,e+1) + p(t-e,e)

def residue(a):
    w = k = 0
    for d in sorted(a,reverse=True):
        w += d-1
        k += p(w,d)
    x,y,z = limb.unpack_from(tables[w],24*k)
    return x+B*(y+B*z)

for h,a,I in [
    (5,(2,2,4,8),Fraction(27629,33177600)),
    (19,(6,6,6,40),Fraction(105069727415278540463,5972057976437059395201277629266997018624000))
]:
    N = 24**h * factorial(h) * prod(odd[t] for t in a) * I
    assert N.denominator == 1 and N%M == residue(a)

# Dijkgraaf's two-point formula checks all 31 asymmetric and near-balanced pairs.
b = [Fraction(0) for _ in range(3*g+1)]
for j in range(g+1):
    m = g-j
    den = 24**m * factorial(m) * 4**j * odd[j]
    for i in range(m+1):
        for t in range(j+1):
            b[3*i+j+t] += Fraction(comb(m,i)*comb(j,t),den)
two = []
for c in b[:-1]:
    two.append(c - (two[-1] if two else 0))
assert two[-1] == b[-1] and two == two[::-1]
for a in range(2,33):
    d = 65-a
    N = two[a]*H*odd[a]*odd[d]
    assert N.denominator==1 and N%M==residue((a,d))

cnt = [[0]*64 for _ in range(64)]
cnt[0][0] = 1
for d in range(1,64):
    for w in range(d,64):
        for n in range(1,w+1):
            cnt[w][n] += cnt[w-d][n-1]

seen, equal, lower, upper = (Counter() for _ in range(4))
examples = {}
excess = []
record = bytearray(64)
entries = limb.iter_unpack(tables[W])
vw = [v5(d) for d in odd]
vp = {5**i:i for i in range(20)}

def examine(rem,lo,pos,s):
    record[pos] = rem+1
    n = pos+1
    vC = s+vw[rem+1]
    assert vC-11 <= 56
    x,y,z = next(entries)
    assert max(x,y,z)<B
    vN = (vp[gcd(x,B)] if x else 19+vp[gcd(y,B)] if y
          else 38+vp[gcd(z,B)] if z else 57)
    e = max(0,vC-vN)
    seen[n] += 1
    upper[n] = max(upper[n],e)
    if vN<57:
        lower[n] = max(lower[n],e)
    if e>=11:
        assert vN<57
        a = tuple(record[:n])
        if e==11:
            equal[n] += 1
            key = (len(set(a)),a)
            if n not in examples or key<examples[n]:
                examples[n] = key
        elif len(excess)<10:
            excess.append((a,e))
    for t in range(rem//2,lo-1,-1):
        record[pos] = t+1
        examine(rem-t,t,n,s+vw[t+1])

examine(W,1,0,v5(H))
assert next(entries,None) is None
assert all(seen[n]==cnt[W][n] for n in range(1,64))
print("Entire genus:",sum(seen.values()),"tuples; maximum interval:",
      (max(lower.values()),max(upper.values())))
print("Retained lengths: n, count, maximum interval, number attaining 11")
for n in range(2,64,5):
    print(n,seen[n],(lower[n],upper[n]),equal[n])
print("Equality counts (retained, all):",sum(equal[n] for n in range(2,64,5)),sum(equal.values()))
print("First excesses:",excess)
for n in sorted(set(([min(examples)] if examples else []) +
                    [n for n in range(2,64,5) if n in examples][:2])):
    a = examples[n][1]
    C = H*prod(odd[t] for t in a)
    R = residue(a)
    c,r = v5(C),v5(R)
    assert c-r==11
    m = 5**min(3,57-r)
    unit = (R//5**r)*pow(C//5**c,-1,m)%m
    print("Witness:",a,"v5(C), v5(N), N mod 5^57:",c,r,R,
          "; 5^11 I mod",m,"=",unit)
```
