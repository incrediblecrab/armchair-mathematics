```python
from pathlib import Path
from math import comb, prod
from collections import Counter
import hashlib, os, shutil, subprocess, tempfile, time
import numpy as np

start = time.monotonic()
cat = Path("/tmp/ps29-txik18hk")
assert cat.is_dir() and not cat.is_symlink() and cat.stat().st_uid == os.getuid()
assert hashlib.sha256((cat/"roots.bin").read_bytes()).hexdigest() == "fbe2ef1318faf3e5ffc626c12210aaf6bb5444b0577906c6d0615202f9e11942"
work = Path(tempfile.mkdtemp(prefix="join-", dir=cat))
print("work:", work, flush=True)
roots = np.memmap(cat/"roots.bin", "<u8", "r").reshape(-1,32)
counts = Counter(map(int, roots[:,0]))

def profiles(n, cap):
    if not n:
        yield ()
    for s in range(min(n,cap), 0, -1):
        for f in profiles(n-s,s):
            yield (s,)+f

def cardinality(f):
    return prod(comb(counts[s]+m-1,m) for s,m in Counter(f).items())

# Split a sorted profile contiguously. Each side is internally canonical.
# If the boundary sizes agree, the final join also requires last(left) >= first(right).
ps = sorted(profiles(28,14), key=lambda f: -cardinality(f))
assert sum(map(cardinality,ps)) == 5469566585
tables, joins = {}, []
for f in ps:
    options = []
    for i in range(1,len(f)):
        a,b = f[:i],f[i:]
        d = min(sum(a),sum(b))
        A,B = (a,sum(a)>sum(b)), (b,sum(a)<=sum(b))
        na,nb = cardinality(a),cardinality(b)
        words = (d+2)*((A not in tables)*na+(B not in tables)*nb)
        options.append((words + (d+2)*(na+nb)//8, na+nb, -d, A, B))
    _,_,_,A,B = min(options)
    joins.append((tables.setdefault(A,len(tables)),tables.setdefault(B,len(tables))))
rows = sum(cardinality(f) for f,h in tables)
nbytes = sum(8*(min(sum(f),28-sum(f))+2)*cardinality(f) for f,h in tables)
print("profiles, side tables, side rows, table bytes, largest side:",
      len(ps),len(tables),rows,nbytes,max(cardinality(f) for f,h in tables),flush=True)
assert shutil.disk_usage(work).free > nbytes + 150_000_000
with (work/"plans").open("x") as out:
    print(len(tables),len(joins),file=out)
    for (f,dual),i in tables.items():
        print(i, int(dual), cardinality(f), len(f), *f, file=out)
    for a,b in joins:
        print(a,b,file=out)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t; using W=__uint128_t;
constexpr U P=(U(1)<<61)-1;
U red(W x){
    U y=(U(x)&P)+(U(x>>61)&P)+U(x>>122);
    y=(y&P)+(y>>61);
    return y>=P?y-P:y;
}
U power(U a,U b){
    U v=1;
    for(;b;b>>=1,a=red(W(a)*a)) if(b&1)v=red(W(v)*a);
    return v;
}
struct Meta {uint16_t first,last;uint32_t rank;};
static_assert(sizeof(Meta)==8);
struct Table {
    int id,dual,n,dim,w; vector<int> f, ids, keys;
    vector<Meta> meta;
    vector<U> coef;
};
array<U,32> root[53272]; int ends[15]; U invs[30];
void emit(Table &t,int pos,int size,int key,const U *v){
    if(pos==(int)t.f.size()){
        unsigned r=t.keys.size();
        t.keys.push_back(key);
        t.meta.push_back({uint16_t(t.ids.front()),uint16_t(t.ids.back()),r});
        if(!t.dual)t.coef.insert(t.coef.end(),v,v+t.dim);
        else for(int j=0;j<t.dim;j++){
            W x=0;
            for(int k=0;k<=size;k++)x+=W(v[k])*invs[1+j+k];
            t.coef.push_back(red(x));
        }
        return;
    }
    int s=t.f[pos],end=ends[s];
    if(pos && t.f[pos-1]==s)end=min(end,t.ids[pos-1]+1);
    U buf[29];
    for(int i=ends[s-1];i<end;i++){
        t.ids[pos]=i;
        const U* h=root[i].data()+2;
        if(!size) copy(h,h+s+1,buf);
        else for(int k=0;k<=size+s;k++){
            W x=0;
            for(int j=max(0,k-s);j<=min(k,size);j++)x+=W(v[j])*h[k-j];
            buf[k]=red(x);
        }
        emit(t,pos+1,size+s,key+int(root[i][1]),buf);
    }
}
int main(int argc,char **argv){
    assert(argc==2);
    ifstream cat(argv[1],ios::binary);
    cat.read((char*)root,sizeof(root)); assert(cat.gcount()==sizeof(root));
    for(auto &r:root)ends[r[0]]++;
    partial_sum(ends,ends+15,ends);
    for(int j=1;j<=29;j++)invs[j]=power(P+1-(U(1)<<j),P-2);
    ifstream plans("plans"); int nt,nj; plans>>nt>>nj;
    ofstream idx("index");
    FILE *co=fopen("coefs","wb"),*me=fopen("metadata","wb");
    assert(co&&me&&idx.good());
    setvbuf(co,nullptr,_IOFBF,1024*1024);
    setvbuf(me,nullptr,_IOFBF,256*1024);
    U roff=0,woff=0;
    for(int ti=0;ti<nt;ti++){
        int count; Table t; plans>>t.id>>t.dual>>t.n>>count;
        assert(t.id==ti); t.f.resize(count); t.ids.resize(count);
        for(int &s:t.f)plans>>s;
        t.w=accumulate(t.f.begin(),t.f.end(),0);
        t.dim=1+min(t.w,28-t.w);
        assert(t.dual ? t.w+t.dim==29 : t.w+1==t.dim);
        t.coef.reserve(size_t(t.n)*t.dim);
        t.keys.reserve(t.n); t.meta.reserve(t.n);
        U one=1; emit(t,0,0,0,&one);
        assert((int)t.keys.size()==t.n && t.coef.size()==size_t(t.n)*t.dim);
        vector<unsigned> order(t.n);
        iota(order.begin(),order.end(),0);
        stable_sort(order.begin(),order.end(),[&](unsigned a,unsigned b){return t.keys[a]<t.keys[b];});
        int prev=-1;
        for(int j=0;j<t.n;j++){
            int r=order[j], k=t.keys[r];
            if(k!=prev){
                int e=j+1; while(e<t.n && t.keys[order[e]]==k)e++;
                idx<<ti<<' '<<k<<' '<<roff<<' '<<woff<<' '<<e-j<<'\n';
                prev=k;
            }else assert(t.meta[order[j-1]].first<=t.meta[r].first);
            assert(fwrite(&t.meta[r],sizeof(Meta),1,me)==1);
            assert(fwrite(&t.coef[size_t(r)*t.dim],sizeof(U),t.dim,co)==size_t(t.dim));
            roff++; woff+=t.dim;
        }
    }
    assert(fclose(co)==0 && fclose(me)==0); idx.close(); assert(idx.good());
    cout<<"side rows and coefficient words written: "<<roff<<" "<<woff<<"\n";
}
'''
(work/"make.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","-o","make_tables","make.cpp"],cwd=work,check=True)
subprocess.run(["./make_tables",str(cat/"roots.bin")],cwd=work,check=True,timeout=245)
assert (work/"coefs").stat().st_size + (work/"metadata").stat().st_size == nbytes

# Independent exact spot checks of both sides of the transformation and of rank decoding.
import bisect, itertools, random
p=2**61-1
inv=[0]+[pow(1-2**j,-1,p) for j in range(1,30)]
groups=np.loadtxt(work/"index",dtype=np.uint64,ndmin=2)
co=np.memmap(work/"coefs","<u8","r")
me=np.memmap(work/"metadata",dtype=[("first","<u2"),("last","<u2"),("rank","<u4")],mode="r")
tablist=list(tables)
ends=np.cumsum([0]+[counts[s] for s in range(1,15)]).tolist()
def unrank(f,rank):
    ids=[]
    for j,s in enumerate(f):
        cap=ids[-1]+1 if j and f[j-1]==s else ends[s]
        eq=0
        while j+1+eq<len(f) and f[j+1+eq]==s: eq+=1
        tail=cardinality(f[j+1+eq:])
        # C(x+eq+1,eq+1) choices through the x-th root, zero indexed.
        lo,hi=0,cap-ends[s-1]
        while lo<hi:
            mid=(lo+hi)//2
            if comb(mid+eq+1,eq+1)*tail<=rank: lo=mid+1
            else: hi=mid
        assert ends[s-1]+lo<cap
        rank-=comb(lo+eq,eq+1)*tail
        ids.append(ends[s-1]+lo)
    assert not rank
    return ids
rng=random.Random(292611)
for _ in range(300):
    ti,k,r,w,n=map(int,groups[rng.randrange(len(groups))])
    f,dual=tablist[ti]
    j=rng.randrange(n)
    m=me[r+j]; ids=unrank(f,int(m["rank"]))
    assert ids[0]==m["first"] and ids[-1]==m["last"]
    assert sum(int(roots[i,1]) for i in ids)==k
    a=[1]
    for i,s in zip(ids,f):
        h=list(map(int,roots[i,2:3+s]))
        b=[0]*(len(a)+s)
        for v,x in enumerate(a):
            for u,y in enumerate(h): b[v+u]+=x*y
        a=[x%p for x in b]
    d=1+min(sum(f),28-sum(f))
    expected=([sum(x*inv[1+v+h] for v,x in enumerate(a))%p for h in range(d)] if dual else a)
    assert list(map(int,co[w+j*d:w+(j+1)*d]))==expected
print("index groups:",len(groups),"independently checked rows:",300,
      "elapsed seconds:",round(time.monotonic()-start,2))
```
