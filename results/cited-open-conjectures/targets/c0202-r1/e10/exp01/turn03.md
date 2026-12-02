```python
# Self-contained replay: build and check each shard in this run. The printed
# certificate indexes exempt sources by independently computed minimum rank.
import hashlib
import json
import math
import shutil
import struct
import subprocess
import tempfile
from collections import Counter
from pathlib import Path
import numpy as np

tmp = tempfile.TemporaryDirectory(prefix="dd39-proof-")
work = Path(tmp.name)
source = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>
using namespace std;
using U=uint64_t;
struct Node {int v,l,h;};
static_assert(sizeof(Node)==12 && sizeof(int)==4);
U hash64(U x) {
    x^=x>>30; x*=0xbf58476d1ce4e5b9ULL;
    x^=x>>27; x*=0x94d049bb133111ebULL; return x^(x>>31);
}
U key(int v,int l,int h) {return (U(v)<<58)|(U(l)<<29)|U(h);}
struct Store {
    int n; vector<Node>a; vector<int>tab;
    Store(int n):n(n),tab(256){reset();}
    void reset(){fill(tab.begin(),tab.end(),0); a.resize(2); a[0]=a[1]={n,0,0};}
    int slot(U k)const {
        int p=hash64(k)&(tab.size()-1);
        while(int x=tab[p]){
            auto t=a[x]; if(key(t.v,t.l,t.h)==k)break;
            p=(p+1)&(tab.size()-1);
        } return p;
    }
    int mk(int v,int l,int h){
        if(l==h)return l;
        if(v>=a[l].v || v>=a[h].v)throw logic_error("order");
        if(a.size()*10>tab.size()*7){
            tab.assign(2*tab.size(),0);
            for(int i=2;i<(int)a.size();i++){auto t=a[i];tab[slot(key(t.v,t.l,t.h))]=i;}
        }
        int p=slot(key(v,l,h)); if(tab[p])return tab[p];
        int i=a.size(); if(i>=(1<<29))throw logic_error("index");
        a.push_back({v,l,h});return tab[p]=i;
    }
    int child(int x,int v,int b)const{return a[x].v!=v?x:(b?a[x].h:a[x].l);}
};
struct Entry{U k=0;int epoch=0,result=0;};
struct Engine {
    int n,H,epoch=0; Store local,global; vector<Entry>memo; vector<int>copied;
    using Bits=array<signed char,64>;
    Engine(int n):n(n),H((n+1)/2),local(n),global(n),memo(32768){}
    int op(int v,int x,int y){
        if(x==y)return x;
        if(v==63){if(x>y)swap(x,y);if(x==0)return 0;if(x==1)return y;}
        int t=min(local.a[x].v,local.a[y].v);
        if(v<=t)return local.mk(v,local.child(x,v,0),local.child(y,v,1));
        U k=key(v,x,y);Entry &e=memo[hash64(k)&(memo.size()-1)];
        if(e.epoch==epoch && e.k==k)return e.result;
        int l=op(v,local.child(x,t,0),local.child(y,t,0));
        int h=op(v,local.child(x,t,1),local.child(y,t,1));
        int r=local.mk(t,l,h);e={k,epoch,r};return r;
    }
    int comparison(Bits a,int s,int p,int q){
        // a is the rank, p its last bit, q its bit just before the rotation.
        // On the equality path a rotated rank bit is a[j] xor c.
        int var[64],tie[64],other[64],m=0,r=1;
        a[s-1]=q;
        for(int i=0;i<n;i++){
            int j=i+s,c=q;if(j>=n){j-=n;c^=p;}
            int x=a[i],y=a[j];
            if(x>=0 && y>=0){if(x!=(y^c)){r=(x==0);break;}}
            else{
                if(x<0 && y<0)throw logic_error("unbound comparison");
                int u=x<0?i:j,b=(x<0?y:x)^c;
                var[m]=u;tie[m]=b;other[m++]=x<0?b:(x==0);a[u]=b;
            }
        }
        while(m){--m;int b=tie[m],z=other[m];r=op(var[m],b?z:r,b?r:z);}
        return r;
    }
    int transfer(int x){
        if(x<2)return x;if(copied[x]>=0)return copied[x];
        auto t=local.a[x];int l=transfer(t.l),h=transfer(t.h);
        return copied[x]=global.mk(t.v,l,h);
    }
    int suffix(int pref){
        local.reset();++epoch;Bits a;a.fill(-1);
        for(int i=0;i<H;i++)a[i]=(pref>>(H-1-i))&1;
        int roots[2];
        for(int p=0;p<2;p++){
            a[n-1]=p;int r=1;
            for(int s=1;s<n && r;s++){
                int q=a[s-1],z;
                if(q>=0)z=comparison(a,s,p,q);
                else{int l=comparison(a,s,p,0),h=comparison(a,s,p,1);z=op(s-1,l,h);}
                r=op(63,r,z);
            }
            roots[p]=r;
        }
        int r=op(n-1,roots[0],roots[1]);
        if(pref==0){
            int nz=0;for(int v=n-1;v>=H;v--)nz=local.mk(v,nz,1);
            r=op(63,r,nz);
        }
        copied.assign(local.a.size(),-1);return transfer(r);
    }
    int build(int d,int pref){
        for(int s=1;s<d;s++){
            int len=d-s,mask=(1<<len)-1;
            int rotated=(pref&mask)^(((pref>>len)&1)?mask:0);
            if((pref>>s)>rotated)return 0;
        }
        if(d==H)return suffix(pref);
        int l=build(d+1,2*pref),h=build(d+1,2*pref+1);
        return global.mk(d,l,h);
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    int n=atoi(argv[1]),d=atoi(argv[2]),p=atoi(argv[3]);
    Engine e(n);int root=e.build(d,p);auto &a=e.global.a;
    FILE*f=fopen(argv[4],"wb");if(!f)return 3;
    int hdr[]={n,d,p,root,(int)a.size()};
    if(fwrite(hdr,4,5,f)!=5 || fwrite(a.data(),12,a.size(),f)!=a.size())return 4;
    return fclose(f)!=0;
}
'''
cpp = work / "minima.cpp"
cpp.write_text(source)
exe = work / "minima"
cc = shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc, "-O3", "-std=c++17", str(cpp), "-o", str(exe)], check=True)

def build(n, d, p):
    path = work / f"{n}-{d}-{p}.bdd"
    subprocess.run([str(exe), str(n), str(d), str(p), str(path)], check=True)
    return path

def gray(a):
    return a ^ (a >> 1)

def inverse(x):
    for s in (1, 2, 4, 8, 16, 32):
        x ^= x >> s
    return x

def rot(x, s, n):
    return ((x << s) & ((1 << n)-1)) | (x >> (n-s))

def minrank(x, n):
    return min(inverse(rot(x, s, n)) for s in range(n))

def load(path):
    raw = path.read_bytes()
    z = np.frombuffer(raw, dtype="<i4")
    n,d,p,root,m = map(int, z[:5])
    assert len(z) == 5+3*m
    return raw, n,d,p,root,m, z[5:].reshape(m,3)

for n in (9, 16, 17):
    raw, _,_,_,root,m,T = load(build(n, 1, 0))
    r = np.arange(1 << (n-1))
    state = np.full(len(r), root, dtype=np.int32)
    for d in range(n):
        change = T[state,0] == d
        state[change] = T[state[change], 1+((r[change] >> (n-1-d)) & 1)]
    direct = [t != 0 and minrank(gray(t),n) == t for t in range(len(r))]
    assert np.array_equal(state, direct)
print("DIRECT_PREDICATE_CHECKS_OK", [9,16,17], flush=True)

n,D = 39,5
mask = (1 << n)-1
exempt = sorted({minrank(u*(mask//((1<<d)-1)), n)
                 for d in (3,13) for u in range(1,(1<<d)-1)
                 if u.bit_count() & 1})
ex_index = {a:i for i,a in enumerate(exempt)}
totals, fails = Counter(), Counter()
pairs, shard_hashes = [], []
previous, accepted = None, 0

def check_shard(p):
    raw, nn,dd,pp,root,m,T = load(build(n,D,p))
    assert (nn,dd,pp)==(n,D,p) and 0<=root<m
    shard_hashes.append(hashlib.sha256(raw).digest())
    v,l,h = T.T
    assert v[0]==v[1]==n and np.all((D<=v[2:]) & (v[2:]<n))
    for ch in (l,h):
        assert np.all((0<=ch[2:]) & (ch[2:]<np.arange(2,m)))
        assert np.all(v[ch[2:]]>v[2:])
    assert np.all(l[2:]!=h[2:])

    # lo = distance to start, slack = distance to end. Skipped free
    # variables change neither distance. cnt counts natural-width suffixes.
    lo,slack,cnt = (np.zeros(m,dtype=np.int64) for _ in range(3))
    cnt[1]=1
    for d in range(n-1,D-1,-1):
        I=np.flatnonzero(v==d); L,R=l[I],h[I]; half=1<<(n-1-d)
        lo[I]=np.where(L!=0,lo[L],half+lo[R])
        slack[I]=np.where(R!=0,slack[R],half+slack[L])
        cnt[I]=(cnt[L]<<(v[L]-d-1))+(cnt[R]<<(v[R]-d-1))
    count=int(cnt[root])<<(int(v[root])-D)
    if not count:
        assert root==0
        return None

    # Top-down multiplicities count *all* copies of reduced DAG nodes.
    mult=np.zeros(m,dtype=np.int64); mult[root]=1
    layers={}; internal=0
    for d in range(D,n):
        I=np.flatnonzero(mult)
        L=np.where(v[I]==d,l[I],I); R=np.where(v[I]==d,h[I],I)
        both=(L!=0)&(R!=0)
        # Reflection fails exactly when the two distances to the cut differ.
        bad=both & (slack[L]!=lo[R])
        add=int(mult[I[both]].sum()); internal+=add
        totals[n-d]+=add; fails[n-d]+=int(mult[I[bad]].sum())
        layers[d]=I,L,R,bad
        nxt=np.zeros_like(mult)
        np.add.at(nxt,L,mult[I]); np.add.at(nxt,R,mult[I])
        nxt[0]=0; mult=nxt
    assert internal==count-1 and mult[1]==count

    def edges(x,d):
        return (int(l[x]),int(h[x])) if v[x]==d else (x,x)
    def ordinal(t):
        acc,x=0,root
        for d in range(D,n):
            L,R=edges(x,d)
            if (t>>(n-1-d))&1:
                acc+=int(cnt[L])<<(int(v[L])-d-1);x=R
            else:
                x=L
        return acc,x==1

    marked=np.zeros(m,dtype=bool); live={}; direct={}
    for d in range(n-1,D-1,-1):
        I,L,R,bad=layers.pop(d)
        M=I[bad|marked[L]|marked[R]]
        live[d]=set(map(int,M));direct[d]=set(map(int,I[bad]))
        marked.fill(False);marked[M]=True
    def visit(x,d,pref):
        if d==n or x not in live[d]: return
        L,R=edges(x,d)
        if x in direct[d]:
            cut=(2*pref+1)<<(n-1-d)
            a=(cut-1)-int(slack[L]); b=cut+int(lo[R])
            oa,oka=ordinal(a); ob,okb=ordinal(b)
            assert oka and okb and ob==oa+1
            pairs.append((a,b,accepted+oa))
        visit(L,d+1,2*pref); visit(R,d+1,2*pref+1)
    visit(root,D,p)
    first=(p<<(n-D))+int(lo[root])
    last=((p+1)<<(n-D))-1-int(slack[root])
    assert ordinal(first)==(0,True) and ordinal(last)==(count-1,True)
    return first,last,count

for p in range(1<<(D-1)):
    result=check_shard(p)
    if result is None: continue
    first,last,count=result
    if previous is not None:
        z=previous^first; k=z.bit_length(); totals[k]+=1
        if z!=(1<<k)-1:
            fails[k]+=1; pairs.append((previous,first,accepted-1))
    previous=last;accepted+=count

burnside=sum(1<<math.gcd(n,s) for s in range(n))//n-2
assert accepted==burnside and sum(totals.values())==accepted-1
assert Counter((a^b).bit_length() for a,b,o in pairs)==+fails
assert len(set(a for a,b,o in pairs))==len(pairs)
bitmaps=Counter(); types=Counter(); candidates=[]; controls=[]
rows=hashlib.sha256()
for a,b,o in sorted(pairs):
    x,y=gray(a),gray(b)
    assert minrank(x,n)==a and minrank(y,n)==b
    period=next(s for s in range(1,n+1) if rot(x,s,n)==x)
    rw=(x>>(n-period)).bit_count()
    exc=period<n and (rw&1)!=0
    assert exc==(a in ex_index)
    dist=[(x^rot(y,s,n)).bit_count() for s in range(n)]
    assert dist[0]>1
    k=(a^b).bit_length()
    if exc: bitmaps[k]|=1<<ex_index[a]
    types[period,dist[0],min(dist)]+=1
    rec=dict(a=a,b=b,ordinal0=o,word_a=f"{x:039b}",word_b=f"{y:039b}",
             k=k,period=period,rootweight=rw,relative_distances=dist)
    (controls if exc else candidates).append(rec)
    rows.update(struct.pack("<QQQ",a,b,o)+bytes(dist))

print("ACCEPTED",accepted,"INTERNAL_PAIRS",accepted-1,"BURNSIDE",burnside)
print("EXEMPT_SOURCES",len(exempt),"DISPLAYED_FAILURES",len(pairs),
      "NONEXEMPT_FAILURES",len(candidates))
print("PERIOD_DISPLAYED_MIN_ROTATION_DISTANCE", sorted(types.items()))
print("SHARD_MANIFEST_SHA256",hashlib.sha256(b"".join(shard_hashes)).hexdigest())
print("FAILURE_ROWS_SHA256",rows.hexdigest())
print("SPLIT_CERTIFICATE: k, total, failures, nonexempt_failures, "
      "hex bitmap indexing sorted distinct exempt ranks (LSB=index 0)")
for k in range(1,n+1):
    print(k,totals[k],fails[k],fails[k]-bitmaps[k].bit_count(),format(bitmaps[k],"x"))

def zero_cover(a,b):
    # Cover every interior rank by aligned blocks whose restricted BDD is FALSE.
    t=a+1; cover=[]; cache={}
    while t<b:
        size=min(t&-t,1<<((b-t).bit_length()-1),1<<(n-D))
        p=t>>(n-D); depth=n-(size.bit_length()-1)
        if p not in cache:
            _,_,_,_,root,_,T=load(work/f"{n}-{D}-{p}.bdd")
            cache[p]=root,T
        x,T=cache[p]
        while x>=2 and int(T[x,0])<depth:
            d=int(T[x,0]); x=int(T[x,1+((t>>(n-1-d))&1)])
        assert x==0
        cover.append((t,size));t+=size
    assert sum(size for _,size in cover)==b-a-1
    return cover

example=(candidates or controls)[0] if pairs else None
if example:
    a,b=example["a"],example["b"]
    example["empty_gap_blocks_start_size"]=zero_cover(a,b)
    if b-a<=100_000:
        lowering=Counter()
        for t in range(a+1,b):
            w=gray(t)
            s=next(s for s in range(1,n) if inverse(rot(w,s,n))<t)
            lowering[s]+=1
        example["interior_first_lowering_shift_histogram"]=sorted(lowering.items())
    print("CANDIDATE" if candidates else "SMALLEST_EXEMPT_CONTROL",
          json.dumps(example,separators=(",",":")))
tmp.cleanup()
```
