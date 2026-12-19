```python
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
from time import monotonic
import shutil
import subprocess
import tempfile

cpp = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
constexpr U ones=0x0001000100010001ULL;
int p;
U bias;
U addv(U x,U y){
    U s=x+y;
    return s-(((s+bias)&(ones<<15))>>15)*p;
}
U readv(){
    U v=0,x;
    for(int h=0;h<4;h++){cin>>x;v|=x<<(16*h);}
    return v;
}
U hashv(U x){
    x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;
    x^=x>>27;x*=0x94d049bb133111ebULL;
    return x^(x>>31);
}
I tag(U x){return ((x>>16)&8191)|(((x>>32)&1023)<<13);}
vector<U> sums(const vector<U>& a,int l,int r){
    vector<U> v(size_t(1)<<(r-l));
    for(int i=l;i<r;i++){size_t m=size_t(1)<<(i-l);
        for(size_t j=0;j<m;j++)v[m+j]=addv(v[j],a[i]);
    }
    return v;
}
struct Strip{
    int k;vector<U> hi,lo;vector<I> id,off;
    Strip(const vector<U>& a):k(min(int(a.size()),int(a.size()/2)+(a.size()>=26?2:0))),
        hi(sums(a,k,a.size())),off(p+1){
        auto v=sums(a,0,k);lo.resize(v.size());id.resize(v.size());
        for(U x:v)++off[(x&65535)+1];
        for(int i=1;i<=p;i++)off[i]+=off[i-1];
        auto pos=off;
        for(I j=0;j<v.size();j++){I t=pos[v[j]&65535]++;lo[t]=v[j];id[t]=j;}
    }
    template<class F> void visit(int l,int r,U shift,F emit)const{
        for(I i=0;i<hi.size();i++){
            U v=addv(hi[i],shift);int x=v&65535;
            auto range=[&](I a,I b){
                for(I j=a;j<b;j++)emit(addv(v,lo[j]),(i<<k)|id[j]);
            };
            if(l==0 && r==p){range(0,lo.size());continue;}
            int a=l-x,b=r-x;
            if(a<0)range(off[a+p],off[min(b+p,p)]);
            if(b>0)range(off[max(a,0)],off[b]);
        }
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int g,T,l0,r0;cin>>p>>g>>T>>l0>>r0;
    bias=ones*(32768-p);
    vector<U>a(g),b(g),ts(T);
    for(U&x:a)x=readv();for(U&x:b)x=readv();for(U&x:ts)x=readv();
    Strip L(a),R(b);
    int width=max(U(1),min(U(p),(U(p)<<17)/(U(1)<<g)));
    vector<U> base,keys,filter;vector<I> idx,ids;
    for(int l=l0;l<r0;l+=width){
        int r=min(l+width,r0);base.clear();idx.clear();
        L.visit(l,r,0,[&](U x,I i){base.push_back(x);idx.push_back(i);});
        if(base.empty())continue;
        size_t cap=2;while(2*cap<3*base.size())cap*=2;
        keys.assign(cap,~U(0));ids.resize(cap);
        if(g>=26)filter.assign(1<<17,0);
        for(size_t i=0;i<base.size();i++){
            U x=base[i];
            if(!filter.empty()){I t=tag(x);filter[t>>6]|=U(1)<<(t&63);}
            size_t j=hashv(x)&(cap-1);
            while(keys[j]!=~U(0))j=(j+1)&(cap-1);
            keys[j]=x;ids[j]=idx[i];
        }
        for(int t=0;t<T;t++)R.visit(l,r,ts[t],[&](U x,I y){
            if(!filter.empty()){I a=tag(x);if(!(filter[a>>6]&(U(1)<<(a&63))))return;}
            size_t j=hashv(x)&(cap-1);
            while(keys[j]!=~U(0)){
                if(keys[j]==x)cout<<t<<' '<<ids[j]<<' '<<y<<'\n';
                j=(j+1)&(cap-1);
            }
        });
    }
}
'''

n, N = 8194, 8191
primes = [p for p in range(N, 4098, -2)
          if all(p % q for q in range(3, isqrt(p)+1, 2))]
W = [1]
for j in range(N):
    W.append(-W[-1]*(N-j)//(j+1))
assert all(W[N-j] == -W[j] for j in range(N+1))

def canonical(p):
    d = n+1-p
    assert d % 2 == 0
    u = ((1 << d)-1)//3
    return {(0, 0), (2*u, u)}

def finish(states):
    d = 4096
    middle = list(range(d, n+1-d))
    assert middle == [4096, 4097, 4098]
    records = []
    hits = 0
    for parent, (L,R) in enumerate(sorted(states)):
        exterior = [i for i in range(d) if L >> i & 1]
        exterior += [n-i for i in range(d) if R >> i & 1]
        for mask in range(8):
            support = exterior + [k for j,k in enumerate(middle) if mask >> j & 1]
            S = tuple(sum(W[k-h] for k in support if 0 <= k-h <= N) for h in range(4))
            records.append((parent, mask, S))
            if support and not any(S):
                hits += 1
                print("COUNTEREXAMPLE:", n, sorted(support), S, flush=True)
    unit = gcd(*(x for _,_,S in records for x in S))
    assert unit > 0 and abs(W[4095]) % unit == 0
    print("Window unit = binom(8191,4095) /", abs(W[4095])//unit)
    for parent, mask, S in records:
        print("parent", parent, "middle mask", mask, "S/unit", tuple(x//unit for x in S))
    print("Integer completions:", len(records), "nonconstant zero vectors:", hits, flush=True)

def search(exe, old=5623, seconds=275):
    out = sorted(canonical(old))
    anchor = old
    start = monotonic()
    for p in primes[primes.index(old)+1:]:
        d, D, g = n+1-old, n+1-p, old-p
        assert D == d+g and 2*D <= n+1 and g <= 32
        v = [x % p for x in W[:D]]
        A = [tuple(v[i-h] if i >= h else 0 for h in range(4)) for i in range(D)]
        assert all(W[j] % p == 0 for j in range(N-p+1, p))
        E = [sum(x << (32*h) for h,x in enumerate(row)) for row in A]
        assert D*(p-1) < 2**32
        cut = max(0, d-36)
        def weight(mask, offset):
            val = 0
            while mask:
                bit = mask & -mask
                val += E[offset+bit.bit_length()-1]
                mask ^= bit
            return val
        @lru_cache(None)
        def prefix(mask):
            return weight(mask, 0)
        def vector(mask):
            x = prefix(mask & ((1 << cut)-1)) + weight(mask >> cut, cut)
            return tuple((x >> (32*h)) & 0xffffffff for h in range(4))
        groups = {}
        for L,R in out:
            a,b = vector(L), vector(R)[::-1]
            target = tuple((y-x) % p for x,y in zip(a,b))
            groups.setdefault(target, []).append((L,R))
        ts = list(groups)
        rows = A[d:] + [row[::-1] for row in A[d:]] + ts
        data = "\n".join(" ".join(map(str,row)) for row in rows) + "\n"
        new = []
        chunks = 8 if g == 32 else 1
        if g >= 26:
            print("Joining", old, p, "gap", g, "targets", len(ts), flush=True)
        for z in range(chunks):
            lo,hi = z*p//chunks, (z+1)*p//chunks
            rem = seconds-(monotonic()-start)
            try:
                if rem < 1:
                    raise subprocess.TimeoutExpired(str(exe), 0)
                text = f"{p} {g} {len(ts)} {lo} {hi}\n"+data
                s = subprocess.run([exe], input=text, text=True, capture_output=True,
                                   check=True, timeout=rem).stdout
            except subprocess.TimeoutExpired:
                print("Unfinished prime", p, "completed first-coordinate range [0,", lo,
                      "); last fully processed prime", old, "survivors", len(out),
                      "last two-mask anchor", anchor, flush=True)
                return
            for line in s.splitlines():
                t,x,y = map(int,line.split())
                lres,rres = weight(x,d),weight(y,d)
                assert all((((lres >> (32*h)) & 0xffffffff) -
                            ((rres >> (32*(3-h))) & 0xffffffff)) % p == ts[t][h]
                           for h in range(4))
                new.extend((L | (x << d), R | (y << d)) for L,R in groups[ts[t]])
            if chunks > 1:
                print("Range", lo, hi, "cumulative matches", len(new), "elapsed",
                      round(monotonic()-start,1), flush=True)
        unique = set(new)
        assert len(new) == len(unique) and canonical(p) <= unique
        if len(new) == 2:
            anchor = p
        if g >= 22 or len(out) != 2 or len(new) != 2 or p == 4099:
            print("DONE", p, "gap", g, "parents", len(out), "survivors", len(new),
                  "elapsed", round(monotonic()-start,1), flush=True)
        out,old = new,p
    assert old == 4099
    print("Sieve complete:", old, "bits per endpoint:", n+1-old, "survivors:", len(out))
    finish(out)

with tempfile.TemporaryDirectory() as w:
    src,exe = Path(w)/"join.cpp", Path(w)/"join"
    src.write_text(cpp)
    subprocess.run([shutil.which("c++"), "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True)
    search(str(exe))
```
