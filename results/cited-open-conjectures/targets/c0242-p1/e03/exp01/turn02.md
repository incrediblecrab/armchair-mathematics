```python
import os, shutil, subprocess, sys, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="endpoint8194-", dir=".")).resolve()
print("Private checkpoint directory:", work, flush=True)
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if not compiler:
    print("No native compiler; use a NumPy bucket join.")
    work.rmdir()
else:
    (work / "join.cpp").write_text(r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U = uint64_t;
struct Entry { U key; unsigned id; };
const U ones = 0x0001000100010001ULL, flags = ones << 15;
unsigned p;
U bias;
U addv(U x,U y) {
    U s=x+y;
    return s-(((s+bias)&flags)>>15)*p;
}
U readv() {
    U x=0, v;
    for(int h=0;h<4;++h){cin>>v; x|=v<<(16*h);}
    return x;
}
vector<U> sums(const vector<U>& a,int begin,int end) {
    vector<U> v(size_t(1)<<(end-begin));
    for(int i=begin;i<end;++i){
        size_t m=size_t(1)<<(i-begin);
        for(size_t j=0;j<m;++j) v[j+m]=addv(v[j],a[i]);
    }
    return v;
}
struct Strip {
    int k;
    vector<U> hi;
    vector<Entry> lo;
    vector<unsigned> offsets;
    Strip(const vector<U>& a): k(a.size()/2),hi(sums(a,k,a.size())),offsets(p+1) {
        auto v=sums(a,0,k);
        for(unsigned j=0;j<v.size();++j)lo.push_back({v[j],j});
        sort(lo.begin(),lo.end(),[](Entry x,Entry y){return (x.key&65535)<(y.key&65535);});
        unsigned j=0;
        for(unsigned t=0;t<=p;++t){
            while(j<lo.size() && (lo[j].key&65535)<t)++j;
            offsets[t]=j;
        }
    }
    template<class Emit> void visit(int a,int b,U shift,Emit emit) const {
        for(unsigned i=0;i<hi.size();++i){
            U v=addv(hi[i],shift);
            int x=int(v&65535);
            for(int t: {0,int(p)}){
                int l=max(0,a-x+t), r=min(int(p),b-x+t);
                if(l>=r) continue;
                for(unsigned j=offsets[l];j<offsets[r];++j)
                    emit(addv(v,lo[j].key),(U(i)<<k)|lo[j].id);
            }
        }
    }
};
U hashkey(U x){
    x^=x>>30; x*=0xbf58476d1ce4e5b9ULL;
    x^=x>>27; x*=0x94d049bb133111ebULL;
    return x^(x>>31);
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int g,T,K,first,last; cin>>p>>g>>T>>K>>first>>last;
    bias=ones*(32768-p);
    vector<U>a(g),b(g),targets(T);
    for(auto& x:a)x=readv();
    for(auto& x:b)x=readv();
    for(auto& x:targets)x=readv();
    Strip L(a),R(b);
    for(int z=first;z<last;++z){
        int l=int(U(z)*p/K),r=int(U(z+1)*p/K);
        vector<pair<U,U>> base;
        L.visit(l,r,0,[&](U x,U id){base.emplace_back(x,id);});
        if(base.empty()) continue;
        size_t cap=2;
        while(2*cap<3*base.size())cap*=2;
        vector<U> keys(cap,~U(0)),ids(cap);
        for(auto e:base){
            size_t j=hashkey(e.first)&(cap-1);
            while(keys[j]!=~U(0)) j=(j+1)&(cap-1);
            keys[j]=e.first;ids[j]=e.second;
        }
        for(int t=0;t<T;++t)R.visit(l,r,targets[t],[&](U x,U right){
            size_t j=hashkey(x)&(cap-1);
            while(keys[j]!=~U(0)){
                if(keys[j]==x) cout<<t<<' '<<ids[j]<<' '<<right<<'\n';
                j=(j+1)&(cap-1);
            }
        });
    }
}
''')
    subprocess.run([compiler, "-O3", "-std=c++17", str(work/"join.cpp"), "-o", str(work/"join")], check=True)
    (work / "run.py").write_text(r'''
import json, os, subprocess, sys
from pathlib import Path
from time import monotonic
from sympy import primerange

w = Path(__file__).resolve().parent
cp = w/"checkpoint.json"
def save():
    tmp = w/"checkpoint.new"
    tmp.write_text(json.dumps(st, separators=(",",":")))
    os.replace(tmp, cp)

n, N = 8194, 8191
st = (json.loads(cp.read_text()) if cp.exists() else
      dict(old=8147, states=[[0,0],[0xaaaaaaaaaaaa,0x555555555555]], cursor=0, matches=[]))
save()
primes = list(reversed(list(primerange(4099, N+1))))
print("Gaps >=30:", [(a,b,a-b) for a,b in zip(primes,primes[1:]) if a-b>=30], flush=True)
W = [1]
for j in range(N):
    W.append((-W[-1]*(N-j))//(j+1))
def exact(j): return W[j] if 0<=j<=N else 0
def encode(row): return sum(x<<(32*h) for h,x in enumerate(row))
def weighted(mask, cols):
    ans = 0
    while mask:
        bit = mask & -mask
        ans += cols[bit.bit_length()-1]
        mask ^= bit
    return ans
def coords(word): return tuple((word>>(32*h))&0xffffffff for h in range(4))

start = monotonic()
budget = float(sys.argv[1]) if len(sys.argv)>1 else 235
worklimit = int(sys.argv[2]) if len(sys.argv)>2 else 20_000_000_000
for p in primes[primes.index(st["old"])+1:]:
    old, parents = st["old"], st["states"]
    d, D, g, r = n-old+1, n-p+1, old-p, N-p
    assert D==d+g and 2*D<=n+1
    c = [1]
    for j in range(r):
        c.append((-c[-1]*(r-j)*pow(j+1,-1,p))%p)
    def cc(j): return c[j] if 0<=j<=r else 0
    assert all(v%p==(cc(j)-cc(j-p))%p for j,v in enumerate(W))
    A = [tuple(cc(i-h) for h in range(4)) for i in range(D)]
    B = [tuple(cc(n-i-p-h) for h in range(4)) for i in range(D)]
    E,H = list(map(encode,A)),list(map(encode,B))
    groups = {}
    for L,R in parents:
        vl,vr=coords(weighted(L,E)),coords(weighted(R,H))
        target=tuple((y-x)%p for x,y in zip(vl,vr))
        groups.setdefault(target,[]).append((L,R))
    targets = list(groups)
    total = (1+len(targets))*(1<<g)
    K = min(p,max(1,(1<<g)//(1<<17)))
    if total>worklimit:
        print("BLOCKED pending prime",p,"gap",g,"targets",len(targets),
              "strip entries including probes",total,"last complete",old,len(parents),flush=True)
        break
    text = "\n".join(" ".join(map(str,row)) for row in A[d:]+B[d:]+targets)+"\n"
    while st["cursor"]<K:
        i=st["cursor"]
        if monotonic()-start>=budget:
            save()
            print("PAUSED last complete",old,len(parents),"pending",p,
                  "buckets",i,"of",K,"matches so far",len(st["matches"]),flush=True)
            sys.exit(0)
        end=min(K,i+max(1,45_000_000*K//total))
        header=f"{p} {g} {len(targets)} {K} {i} {end}\n"
        s=subprocess.run([str(w/"join")], input=header+text, text=True, capture_output=True, check=True).stdout
        for line in s.splitlines():
            t,x,y=map(int,line.split())
            lres=coords(weighted(x,E[d:]))
            rres=coords(weighted(y,H[d:]))
            assert tuple((v-z)%p for v,z in zip(lres,rres))==targets[t]
            st["matches"].append([t,x,y])
        st["cursor"]=end
    out=[]
    for t,x,y in st["matches"]:
        out.extend((L|(x<<d),R|(y<<d)) for L,R in groups[targets[t]])
    assert (0,0) in out and len(out)==len(set(out))
    st=dict(old=p,states=out,cursor=0,matches=[])
    save()
    print("stage",p,"gap",g,"bits/side",D,"parents",len(parents),"targets",len(targets),
          "survivors",len(out),"elapsed",round(monotonic()-start,1),flush=True)

if st["old"]==4099:
    checked=hits=0
    for L,R in st["states"]:
        exterior=[i for i in range(4096) if L>>i&1]+[n-i for i in range(4096) if R>>i&1]
        for mask in range(8):
            support=exterior+[4096+j for j in range(3) if mask>>j&1]
            S=tuple(sum(exact(k-h) for k in support) for h in range(4))
            checked+=1
            if support and S==(0,0,0,0):
                hits+=1
                print("COUNTEREXAMPLE:",n,sorted(support),S)
    print("Exact integer completions",checked,"nonconstant hits",hits)
''')
    subprocess.run([sys.executable, "-u", str(work/"run.py"), "235"], check=True)
```
