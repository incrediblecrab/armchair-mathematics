```python
# Compile the minimum-rank predicate as an ordered Boolean decision diagram.
# Shard only on rank prefixes; no bound on the gap or its carry depth.
import hashlib
import pathlib
import shutil
import subprocess
import tempfile
import time

work = pathlib.Path(tempfile.mkdtemp(prefix="necklace39-"))
print("ARTIFACT_DIRECTORY", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>
#include <vector>
using namespace std;
using U = uint64_t;
struct Node { int v,l,h; };
static_assert(sizeof(Node)==12);
static U hash64(U x) {
    x ^= x>>30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x>>27; x *= 0x94d049bb133111ebULL;
    return x^(x>>31);
}
static U key(int v,int l,int h) {
    return (U(v)<<58)|(U(l)<<29)|U(h);
}
struct Store {
    int n;
    vector<Node> a;
    vector<int> tab;
    Store(int n):n(n),tab(256) { reset(); }
    void reset() {
        fill(tab.begin(),tab.end(),0);
        a.resize(2); a[0]=a[1]={n,0,0};
    }
    int slot(U k) const {
        int p=hash64(k)&(tab.size()-1);
        while(int x=tab[p]) {
            auto t=a[x];
            if(key(t.v,t.l,t.h)==k) break;
            p=(p+1)&(tab.size()-1);
        }
        return p;
    }
    int mk(int v,int l,int h) {
        if(l==h) return l;
        if(v>=a[l].v || v>=a[h].v) throw logic_error("BDD ordering");
        if(a.size()*10>tab.size()*7) {
            tab.assign(2*tab.size(),0);
            for(int i=2;i<(int)a.size();i++) {
                auto t=a[i]; tab[slot(key(t.v,t.l,t.h))]=i;
            }
        }
        int p=slot(key(v,l,h));
        if(tab[p]) return tab[p];
        int i=a.size();
        if(i>=(1<<29)) throw logic_error("node index overflow");
        a.push_back({v,l,h}); return tab[p]=i;
    }
    int child(int x,int v,int b) const {
        return a[x].v!=v ? x : (b?a[x].h:a[x].l);
    }
};
struct Entry { U k=0; int epoch=0,result=0; };
struct Engine {
    int n,H,epoch=0;
    Store local,global;
    vector<Entry> memo;
    vector<int> copied;
    using Bits=array<signed char,64>;
    Engine(int n):n(n),H((n+1)/2),local(n),global(n),memo(32768) {}
    int op(int v,int x,int y) { // v=63: conjunction; otherwise ITE(bit[v],y,x)
        if(x==y) return x;
        if(v==63) {
            if(x>y) swap(x,y);
            if(x==0) return 0;
            if(x==1) return y;
        }
        int t=min(local.a[x].v,local.a[y].v);
        if(v<=t) return local.mk(v,local.child(x,v,0),local.child(y,v,1));
        U k=key(v,x,y);
        Entry &e=memo[hash64(k)&(memo.size()-1)];
        if(e.epoch==epoch && e.k==k) return e.result;
        int l=op(v,local.child(x,t,0),local.child(y,t,0));
        int h=op(v,local.child(x,t,1),local.child(y,t,1));
        int r=local.mk(t,l,h); e={k,epoch,r}; return r;
    }
    int comparison(Bits a,int s,int p,int q) {
        // Rotation by s has rank bit a[(i+s)%n] XOR q XOR (wrapped AND p).
        // On the equality path at least one operand is known: H>=ceil(n/2).
        int var[64],tie[64],other[64],m=0,r=1;
        a[s-1]=q;
        for(int i=0;i<n;i++) {
            int j=i+s;
            int c=q;
            if(j>=n) { j-=n; c^=p; }
            int x=a[i],y=a[j];
            if(x>=0 && y>=0) {
                if(x!=(y^c)) { r=(x==0); break; }
            } else {
                if(x<0 && y<0) throw logic_error("unbound comparison");
                int u=x<0?i:j;
                int b=(x<0?y:x)^c;
                var[m]=u; tie[m]=b;
                other[m++]=x<0 ? b : (x==0);
                a[u]=b;
            }
        }
        while(m) {
            --m; int b=tie[m],z=other[m];
            r=op(var[m],b?z:r,b?r:z);
        }
        return r;
    }
    int transfer(int x) {
        if(x<2) return x;
        if(copied[x]>=0) return copied[x];
        auto t=local.a[x];
        int l=transfer(t.l),h=transfer(t.h);
        return copied[x]=global.mk(t.v,l,h);
    }
    int suffix(int pref) {
        local.reset(); ++epoch;
        Bits a; a.fill(-1);
        for(int i=0;i<H;i++) a[i]=(pref>>(H-1-i))&1;
        int roots[2];
        for(int p=0;p<2;p++) {
            a[n-1]=p; int r=1;
            for(int s=1;s<n && r;s++) {
                int q=a[s-1],z;
                if(q>=0) z=comparison(a,s,p,q);
                else {
                    int l=comparison(a,s,p,0),h=comparison(a,s,p,1);
                    z=op(s-1,l,h);
                }
                r=op(63,r,z);
            }
            roots[p]=r;
        }
        int r=op(n-1,roots[0],roots[1]);
        if(pref==0) {
            int nz=0;
            for(int v=n-1;v>=H;v--) nz=local.mk(v,nz,1);
            r=op(63,r,nz);
        }
        copied.assign(local.a.size(),-1);
        return transfer(r);
    }
    int build(int d,int pref) {
        for(int s=1;s<d;s++) {
            int len=d-s,mask=(1<<len)-1;
            int rotated=(pref&mask)^(((pref>>len)&1)?mask:0);
            if((pref>>s)>rotated) return 0;
        }
        if(d==H) return suffix(pref);
        int l=build(d+1,2*pref),h=build(d+1,2*pref+1);
        return global.mk(d,l,h);
    }
};
static U inv(U x) {
    for(int s=1;s<64;s*=2) x^=x>>s;
    return x;
}
int main(int argc,char**argv) {
    if(argc!=5) return 2;
    int n=atoi(argv[1]),d=atoi(argv[2]),pref=atoi(argv[3]);
    Engine e(n); int root=e.build(d,pref);
    auto &a=e.global.a;
    vector<U> cnt(a.size()); cnt[1]=1;
    auto count=[&](int x,int start){return cnt[x]<<(a[x].v-start);};
    for(size_t i=2;i<a.size();i++) {
        auto t=a[i]; cnt[i]=count(t.l,t.v+1)+count(t.h,t.v+1);
    }
    if(n<=17) {
        U mask=(U(1)<<n)-1;
        for(U r=U(pref)<<(n-d);r<(U(pref+1)<<(n-d));r++) {
            U w=r^(r>>1),v=w;
            bool expected=w!=0 && w!=mask;
            for(int i=1;i<n;i++) {
                v=((v<<1)&mask)|(v>>(n-1));
                if(inv(v)<r) expected=false;
            }
            int x=root;
            while(x>=2) {
                auto t=a[x]; x=((r>>(n-1-t.v))&1)?t.h:t.l;
            }
            if(bool(x)!=expected) {
                fprintf(stderr,"predicate mismatch n=%d r=%llu\n",n,(unsigned long long)r);
                return 3;
            }
        }
    }
    FILE *f=fopen(argv[4],"wb");
    if(!f) return 4;
    int hdr[]={n,d,pref,root,(int)a.size()};
    if(fwrite(hdr,4,5,f)!=5 || fwrite(a.data(),12,a.size(),f)!=a.size() || fclose(f)) return 5;
    printf("n=%d prefix=%d/%d nodes=%zu accepted=%llu",n,pref,d,a.size(),
           (unsigned long long)count(root,d));
}
'''
(work / "minima.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
assert cc, "No C++ compiler for the BDD backend"
exe = str(work / "minima")
subprocess.run([cc, "-O3", "-std=c++17", str(work / "minima.cpp"), "-o", exe], check=True)

start = time.monotonic()
def run(n, d, p):
    dest = work / f"m{n}-{d}-{p}.bdd"
    tmp = dest.with_suffix(".partial")
    result = subprocess.run([exe, str(n), str(d), str(p), str(tmp)],
                            capture_output=True, text=True,
                            timeout=max(1, 260-(time.monotonic()-start)))
    if result.returncode:
        raise RuntimeError((result.returncode, result.stdout, result.stderr))
    tmp.replace(dest)
    with dest.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    print(result.stdout, "sha256="+digest, "elapsed=%.1fs"%(time.monotonic()-start), flush=True)

for n in (5, 6, 9, 12, 15, 16, 17):
    run(n, 1, 0)
print("Small predicates checked rank-by-rank against explicit Gray-word rotations.", flush=True)
for p in range(16):  # five-bit prefixes 00000 through 01111; MSB 1 cannot be nonconstant-minimal
    try:
        run(39, 5, p)
    except subprocess.TimeoutExpired:
        print("RESUME_AT_PREFIX", p, flush=True)
        break
```
