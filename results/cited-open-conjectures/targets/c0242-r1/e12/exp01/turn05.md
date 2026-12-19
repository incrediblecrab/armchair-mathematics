```python
import math
import shutil
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

import numpy as np
from sympy import primerange

# Finish the interrupted row, restarting at the verified unique zero assignment
# at 4111. Compute every coefficient from the full integer binomial row.
n = 8261
m = n - 3
w = [1]
for i in range(1, m + 1):
    w.append(-w[-1] * (m - i + 1) // i)
assert w[m // 2] == (-1)**(m // 2) * math.comb(m, m // 2)

root = list(range(n + 1))
def find(k):
    while k != root[k]:
        k = root[k]
    return k

def tie(i, j):
    i, j = sorted((find(i), find(j)))
    root[j] = i

for i in range(n - 8258 + 1):
    tie(i, i + 4129)
    tie(i, i + 8258)
for i in range(n - 8259 + 1):
    tie(i, i + 8259)
    tie(i + 2753, i + 5506)
root = [find(k) for k in range(n + 1)]
aliases = [(1 << k, 1 << v) for k, v in enumerate(root) if k != v]

def canon(mask):
    for bit, representative in aliases:
        if mask & bit:
            mask = (mask ^ bit) | representative
    return mask

def interval(a, b):
    return ((1 << (b - a + 1)) - 1) << a

def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

known = canon(interval(0, n-8147) | interval(8147, n) | interval(4111, n-4111))
supports = {}
for p in map(int, primerange(3001, 8147)):
    a, r = divmod(m, p)
    if p in (4111, 4127, 4129) or a not in (1, 2) or r + 3 >= p:
        continue
    supports[p] = canon(sum(interval(j*p, j*p+r+3) for j in range(a+1)))

src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
constexpr U one=0x0001000100010001ULL;
int p;
U add(U x,U y){
    U z=x+y;
    return z-(((z+(32768-p)*one)&(one<<15))>>15)*p;
}
vector<U> sums(const vector<U>& c,int a,int b){
    vector<U> v(size_t(1)<<(b-a));
    for(int k=a;k<b;k++){
        size_t h=size_t(1)<<(k-a);
        for(size_t j=0;j<h;j++)v[h+j]=add(v[j],c[k]);
    }
    return v;
}
U hashkey(U x){
    x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;
    x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);
}
struct Table{
    vector<U> keys;vector<I> ids;size_t mask;
    void reset(size_t n){
        size_t h=2;while(h<2*n)h*=2;
        keys.assign(h,~U(0));ids.resize(h);mask=h-1;
    }
    void put(U k,I x){
        size_t j=hashkey(k)&mask;
        while(keys[j]!=~U(0))j=(j+1)&mask;
        keys[j]=k;ids[j]=x;
    }
    template<class F> void get(U k,F f)const{
        size_t j=hashkey(k)&mask;
        while(keys[j]!=~U(0)){
            if(keys[j]==k)f(ids[j]);
            j=(j+1)&mask;
        }
    }
};
struct Half{
    int cut;vector<U> head,tail;vector<I> ids,start;
    Half(const vector<U>& c,int a,int b,int k):cut(k){
        head=sums(c,a,a+k);auto t=sums(c,a+k,b);
        start.assign(p+1,0);
        for(U x:t)start[(x&65535)+1]++;
        partial_sum(start.begin(),start.end(),start.begin());
        auto ptr=start;tail.resize(t.size());ids.resize(t.size());
        for(I i=0;i<t.size();i++){
            I j=ptr[t[i]&65535]++;tail[j]=t[i];ids[j]=i;
        }
    }
    int need(int g,U x)const{
        int u=g-int(x&65535);return u<0?u+p:u;
    }
    size_t count(int g)const{
        size_t n=0;for(U x:head){int u=need(g,x);n+=start[u+1]-start[u];}
        return n;
    }
    template<class F> void each(int g,F f)const{
        for(I i=0;i<head.size();i++){
            U x=head[i];int u=need(g,x);
            for(I j=start[u];j<start[u+1];j++)f(add(x,tail[j]),i|(ids[j]<<cut));
        }
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int d,J;cin>>p>>d>>J;
    vector<U> c(d),target(J);
    for(U& x:c)cin>>x;
    for(U& x:target)cin>>x;
    assert(cin&&J>0);
    int lg=0;while((1ULL<<lg)<size_t(J))lg++;
    int h=min(d,(d+lg+1)/2),b=d-h;
    assert(h<32&&b<32);
    for(int i=h;i<d;i++)c[i]=add(p*one-c[i],0);
    auto hit=[&](int j,I x,I y){cout<<j<<' '<<(U(x)|(U(y)<<h))<<'\n';};
    Table tab;
    if(max(h,b)<=20){
        auto L=sums(c,0,h),R=sums(c,h,d);tab.reset(L.size());
        for(I x=0;x<L.size();x++)tab.put(L[x],x);
        for(int j=0;j<J;j++)for(I y=0;y<R.size();y++)
            tab.get(add(R[y],target[j]),[&](I x){hit(j,x,y);});
    }else{
        Half L(c,0,h,h/2),R(c,h,d,max(0,(b-lg)/2));
        for(int g=0;g<p;g++){
            size_t cnt=L.count(g);if(!cnt)continue;
            tab.reset(cnt);L.each(g,[&](U x,I i){tab.put(x,i);});
            for(int j=0;j<J;j++){
                U t=target[j];int u=g-int(t&65535);if(u<0)u+=p;
                R.each(u,[&](U k,I y){tab.get(add(k,t),[&](I x){hit(j,x,y);});});
            }
        }
    }
}
'''
def pack(row):
    return sum(int(x) << (16*s) for s, x in enumerate(row))

T = 3136
q = Fraction(T, n-T+1)
B = q/(1-q*q) + 2*q*(1+q*q)/((n-2*T)*(1-q*q)**2)
assert B < 1
center = canon(interval(3137, n-3137))
root_ix = np.array(root)
parents = [0]
closed = False
with tempfile.TemporaryDirectory(prefix="degree8261_") as tmp:
    cpp, exe = Path(tmp)/"join.cpp", Path(tmp)/"join"
    cpp.write_text(src)
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc, "-std=c++17", "-O3", "-march=native", str(cpp), "-o", str(exe)],
                   check=True)
    while parents and supports:
        p = min(supports, key=lambda p: ((supports[p] & ~known).bit_count(), -p))
        support = supports.pop(p)
        free = list(indices(support & ~known))
        known |= support
        residue = np.array([x % p for x in w], dtype=np.int64)
        raw = np.zeros((n+1, 4), dtype=np.int64)
        for s in range(4):
            raw[s:s+m+1, s] = residue
        actual = np.flatnonzero(raw.any(axis=1))
        assert canon(sum(1 << int(i) for i in actual)) == support
        A = np.zeros_like(raw)
        np.add.at(A, root_ix, raw)
        A %= p
        targets = [pack((-A[list(indices(z))].sum(axis=0)) % p) for z in parents]
        args = [p, len(free), len(parents), *(pack(A[i]) for i in free), *targets]
        run = subprocess.run([str(exe)], input=" ".join(map(str, args))+"\n",
                             capture_output=True, text=True, check=True)
        out = []
        for line in run.stdout.splitlines():
            j, mask = map(int, line.split())
            z = parents[j] | sum(1 << free[i] for i in indices(mask))
            assert not np.any(A[list(indices(z))].sum(axis=0) % p)
            out.append(z)
        assert len(out) == len(set(out)) and (0 in out) == (not closed)
        if p in (3989, 3889, 7759, 3547, 6917, 6911, 3271, 3259, 3137, 3121, 3119):
            print("JOIN", n, p, "free", len(free), "parents", len(parents),
                  "matches", len(out), flush=True)
        if p in (3989, 3889, 7759, 3547):
            assert len(out) == {3989:58, 3889:1373, 7759:1, 3547:1}[p]
        parents = out
        if p == 3137:
            assert center & ~known == 0
            constant = [z for z in parents if (z & center) in (0, center)]
            print("CLOSURE", n, "B", B, "constant-block branches", len(constant),
                  "of which identically zero on assigned bits", constant.count(0), flush=True)
            parents = [z for z in parents if (z & center) not in (0, center)]
            closed = True
        if p == 3119 and parents:
            print("STILL OPEN after 3119:", len(parents), flush=True)
    print("EXCLUDED" if closed and not parents else "UNRESOLVED", n,
          "remaining", len(parents), flush=True)
```
