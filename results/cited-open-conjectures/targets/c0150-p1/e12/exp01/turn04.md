```python
from collections import Counter
from functools import lru_cache
from math import comb, prod
from pathlib import Path
import ctypes as C
import hashlib, os, shutil, subprocess, tempfile, time
import numpy as np

START = 0
clock = time.monotonic
t0 = clock()
p = 2**61-1
inv = [0]+[pow(1-2**j,-1,p) for j in range(1,30)]
sz, tag, child, H, end = [], [], [], [], [0]

def forests(w,cap):
    if not w:
        yield ()
        return
    for i in range(min(cap+1,end[w])):
        for a in forests(w-sz[i],i):
            yield (i,)+a

def mul(a,b,m):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return [x%m for x in c]

for s in range(1,15):
    for f in forests(s-1,len(sz)-1):
        a=[1]
        for i in f: a=mul(a,H[i],p)
        sz.append(s); child.append(f)
        tag.append({1:1,2:32,3:1024}.get(s,0)+sum(tag[i] for i in f))
        H.append([sum(x*inv[j] for j,x in enumerate(a,1))%p]+[(-x)%p for x in a])
    end.append(len(sz))

roots=np.zeros((len(sz),32),dtype="<u8")
for i,s in enumerate(sz):
    roots[i,:2]=s,tag[i]
    roots[i,2:3+s]=H[i]
    roots[i,17:17+len(child[i])]=[j+1 for j in child[i]]
assert hashlib.sha256(roots.tobytes()).hexdigest()=="fbe2ef1318faf3e5ffc626c12210aaf6bb5444b0577906c6d0615202f9e11942"
del H

dp=[Counter() for _ in range(29)]
dp[0][0]=1
for (s,k),m in sorted(Counter(zip(sz,tag)).items()):
    for w in range(28-s,-1,-1):
        for r in range(1,1+(28-w)//s):
            z=comb(m+r-1,r)
            for u,n in dp[w].items(): dp[w+r*s][u+r*k]+=n*z
cnt=dp.pop()
del dp
batch=sorted(cnt,key=lambda k:(cnt[k],k))
assert len(batch)==1295 and sum(cnt.values())==5469566585

def profiles(w,cap):
    if not w: yield ()
    for s in range(min(w,cap),0,-1):
        for f in profiles(w-s,s): yield (s,)+f

@lru_cache(None)
def card(f):
    return prod(comb(end[s]-end[s-1]+r-1,r) for s,r in Counter(f).items())

tabs,joins={},[]
for f in sorted(profiles(28,14),key=lambda f:-card(f)):
    options=[]
    for j in range(1,len(f)):
        a,b=f[:j],f[j:]
        A,B=(a,sum(a)>sum(b)),(b,sum(a)<=sum(b))
        d=1+min(sum(a),sum(b))
        na,nb=card(a),card(b)
        options.append(((d+1)*(8*((A not in tabs)*na+(B not in tabs)*nb)+na+nb),A,B))
    _,A,B=min(options)
    joins.append((tabs.setdefault(A,len(tabs)),tabs.setdefault(B,len(tabs))))
tabs=list(tabs)
nr=sum(card(f) for f,h in tabs)
nw=sum(card(f)*(1+min(sum(f),28-sum(f))) for f,h in tabs)
assert (len(joins),len(tabs),nr)==(3345,2146,1456710)

src=r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t; using W=__uint128_t;
constexpr U P=(U(1)<<61)-1;
inline U red(W x){
    U y=(U(x)&P)+(U(x>>61)&P)+U(x>>122);
    y=(y&P)+(y>>61);
    return y>=P?y-P:y;
}
struct Meta {uint16_t first,last;uint32_t rank;};
static_assert(sizeof(Meta)==8);
struct Table{int d,dual,w,n;vector<int> f,groups;};
struct Group{int table,key,n,minlast,maxlast;Meta* m;U* c;};
struct Job{int a,b;};
vector<Table> ts;
vector<Group> gs;
vector<Job> jobs[32768];
const U *root,*iv;
int bound14[15],ids[29];
vector<U> tmp;vector<int> keys;vector<Meta> metas;

void emit(Table &t,int pos,int w,int key,const U *v){
    if(pos==int(t.f.size())){
        unsigned r=keys.size();
        keys.push_back(key); metas.push_back({uint16_t(ids[0]),uint16_t(ids[pos-1]),r});
        if(!t.dual)tmp.insert(tmp.end(),v,v+t.d);
        else for(int j=0;j<t.d;j++){
            W x=0;
            for(int i=0;i<=w;i++)x+=W(v[i])*iv[1+i+j];
            tmp.push_back(red(x));
        }
        return;
    }
    int s=t.f[pos],hi=bound14[s]; U buf[29];
    if(pos&&t.f[pos-1]==s)hi=ids[pos-1]+1;
    for(int id=bound14[s-1];id<hi;id++){
        ids[pos]=id;
        const U* h=root+32*id+2;
        if(!w)copy(h,h+s+1,buf);
        else for(int k=0;k<=s+w;k++){
            W x=0;
            for(int i=max(0,k-s);i<=min(k,w);i++)x+=W(v[i])*h[k-i];
            buf[k]=red(x);
        }
        emit(t,pos+1,w+s,key+int(root[32*id+1]),buf);
    }
}
extern "C" U build(const U* roots,const U* inverse,U* co,Meta* me,U nw,U nr){
    root=roots;iv=inverse;
    for(int i=0;i<53272;i++)bound14[root[32*i]]++;
    partial_sum(bound14,bound14+15,bound14);
    ifstream plan("plans"); int nt,nj;plan>>nt>>nj;assert(plan);
    ts.resize(nt); U wo=0,ro=0;
    for(int ti=0;ti<nt;ti++){
        Table &t=ts[ti];int nf;plan>>t.dual>>t.n>>nf;t.f.resize(nf);
        for(int &s:t.f)plan>>s;
        t.w=accumulate(t.f.begin(),t.f.end(),0);
        t.d=1+min(t.w,28-t.w);
        assert(t.dual?t.w+t.d==29:t.w+1==t.d);
        tmp.clear();keys.clear();metas.clear();
        tmp.reserve(size_t(t.n)*t.d);keys.reserve(t.n);metas.reserve(t.n);
        U one=1;emit(t,0,0,0,&one);
        assert(keys.size()==size_t(t.n)&&tmp.size()==size_t(t.n)*t.d);
        vector<unsigned> order(t.n);iota(order.begin(),order.end(),0);
        stable_sort(order.begin(),order.end(),[&](unsigned a,unsigned b){return keys[a]<keys[b];});
        assert(ro+t.n<=nr&&wo+U(t.n)*t.d<=nw);
        for(int j=0;j<t.n;j++){
            unsigned r=order[j];
            if(!j||keys[r]!=keys[order[j-1]]){
                t.groups.push_back(gs.size());
                gs.push_back({ti,keys[r],0,65535,0,me+ro,co+wo});
            }
            Group &g=gs.back();g.n++;
            g.minlast=min(g.minlast,int(metas[r].last));
            g.maxlast=max(g.maxlast,int(metas[r].last));
            me[ro++]=metas[r];
            if(g.n>1)assert(me[ro-2].first<=me[ro-1].first);
            copy_n(tmp.data()+size_t(r)*t.d,t.d,co+wo);wo+=t.d;
        }
    }
    assert(ro==nr&&wo==nw);
    vector<U>().swap(tmp);vector<int>().swap(keys);vector<Meta>().swap(metas);
    U njob=0;
    for(int i=0;i<nj;i++){
        int a,b;plan>>a>>b;assert(plan);
        assert(ts[a].dual!=ts[b].dual&&ts[a].w+ts[b].w==28&&ts[a].d==ts[b].d);
        for(int u:ts[a].groups)for(int v:ts[b].groups){
            if(gs[u].maxlast<gs[v].m[0].first)continue;
            int k=gs[u].key+gs[v].key;assert(k<32768);
            jobs[k].push_back({u,v});njob++;
        }
    }
    return njob;
}
struct Direct{
    U *p;
    inline void put(U x,const Group&,int,const Group&,int){*p++=x;}
};
struct Spill{
    FILE *f[16];U buf[16][2048];unsigned n[16]={};
    void flush(int i){
        if(fwrite(buf[i],sizeof(U),n[i],f[i])!=n[i])abort();
        n[i]=0;
    }
    inline void put(U x,const Group&,int,const Group&,int){
        unsigned i=x>>57;buf[i][n[i]++]=x;if(n[i]==2048)flush(i);
    }
};
struct Trace{
    U want;FILE *f;
    inline void put(U x,const Group&a,int i,const Group&b,int j){
        if(x==want)fprintf(f,"%d %u %d %u\n",a.table,a.m[i].rank,b.table,b.m[j].rank);
    }
};
template<int D,class Out> U block(const Group&a,const Group&b,Out &out,U cap){
    U done=0;const U *v=a.c;
    bool unrestricted=a.minlast>=b.m[b.n-1].first;
    for(int i=0;i<a.n;i++,v+=D){
        int n=b.n;
        if(!unrestricted && a.m[i].last<b.m[n-1].first){
            int lo=0,hi=n,x=a.m[i].last;
            while(lo<hi){int m=(lo+hi)/2;if(b.m[m].first<=x)lo=m+1;else hi=m;}
            n=lo;
        }
        done+=n;if(done>cap)abort();
        const U *h=b.c;
        for(int j=0;j<n;j++,h+=D){
            W x=0;
            #pragma GCC unroll 16
            for(int z=0;z<D;z++)x+=W(v[z])*h[z];
            out.put(red(x),a,i,b,j);
        }
    }
    return done;
}
template<class Out> void scan(int k,U n,Out &out){
    U used=0;
    for(Job jb:jobs[k]){
        const Group&a=gs[jb.a],&b=gs[jb.b];
        switch(ts[a.table].d){
#define CASE(d) case d: used+=block<d>(a,b,out,n-used);break;
        CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6) CASE(7) CASE(8)
        CASE(9) CASE(10) CASE(11) CASE(12) CASE(13) CASE(14) CASE(15)
#undef CASE
        default:abort();
        }
    }
    assert(used==n);
}
extern "C" void run(int k,U n,U* dst,int mode,U target){
    if(!mode){Direct o{dst};scan(k,n,o);assert(o.p==dst+n);}
    else if(mode==1){
        Spill o;char name[32];for(int i=0;i<16;i++){
            sprintf(name,"bucket-%d",i);o.f[i]=fopen(name,"wb");assert(o.f[i]);
        }
        scan(k,n,o);for(int i=0;i<16;i++){o.flush(i);assert(!fclose(o.f[i]));}
    }else{
        Trace o{target,fopen("hits","w")};assert(o.f);scan(k,n,o);assert(!fclose(o.f));
    }
}
'''

def unrank(f,r):
    ids=[]
    for j,s in enumerate(f):
        h=0
        while j+h+1<len(f) and f[j+h+1]==s: h+=1
        tail=card(f[j+h+1:])
        limit=ids[-1]+1 if j and f[j-1]==s else end[s]
        lo,hi=0,limit-end[s-1]
        while lo<hi:
            mid=(lo+hi)//2
            if comb(mid+h+1,h+1)*tail<=r: lo=mid+1
            else: hi=mid
        assert end[s-1]+lo<limit
        r-=comb(lo+h,h+1)*tail
        ids.append(end[s-1]+lo)
    assert r==0
    return tuple(ids)

@lru_cache(None)
def treecode(f):
    return "("+"".join(sorted(treecode(child[i]) for i in f))+")"

def exact(f):
    # Compute D_29 F modulo q^407 by signed Kronecker encoding.
    B=1<<256; M=B**407
    assert 2**29*comb(434,28)<B//2
    iv=[0]+[pow(1-B**j,-1,M) for j in range(1,30)]
    def val(g):
        a=[1]
        for i in g: a=mul(a,msg(i),M)
        return a,sum(x*iv[j] for j,x in enumerate(a,1))%M
    @lru_cache(None)
    def msg(i):
        a,v=val(child[i])
        return [v]+[(-x)%M for x in a]
    v=val(f)[1]*prod(1-B**j for j in range(1,30))%M
    ans=[]
    for j in range(407):
        x=v%B
        if x>B//2: x-=B
        ans.append(x); v=(v-x)//B
    return ans

def check_array(a):
    a.sort()
    hits=set()
    for lo in range(1,len(a),1<<19):
        hi=min(len(a),lo+(1<<19))
        ix=np.flatnonzero(a[lo:hi]==a[lo-1:hi-1])+lo
        hits.update(map(int,a[ix]))
    return hits,int(np.bitwise_xor.reduce(a,initial=np.uint64(0)))

with tempfile.TemporaryDirectory(prefix="ps29-") as directory:
    prev=os.getcwd()
    os.chdir(directory)
    try:
        with open("plans","x") as f:
            print(len(tabs),len(joins),file=f)
            for a,h in tabs: print(int(h),card(a),len(a),*a,file=f)
            for a,b in joins: print(a,b,file=f)
        Path("worker.cpp").write_text(src)
        subprocess.run(["c++","-std=c++17","-O3","-march=native","-shared","-fPIC",
                        "worker.cpp","-o","worker.so"],check=True)
        lib=C.CDLL(str(Path("worker.so").resolve()))
        ptr=C.c_void_p
        lib.build.argtypes=[ptr,ptr,ptr,ptr,C.c_uint64,C.c_uint64]
        lib.build.restype=C.c_uint64
        lib.run.argtypes=[C.c_int,C.c_uint64,ptr,C.c_int,C.c_uint64]
        lib.run.restype=None
        co=np.empty(nw,dtype="<u8"); me=np.empty(nr,dtype="<u8")
        iv=np.array(inv,dtype="<u8")
        njob=lib.build(roots.ctypes.data,iv.ctypes.data,co.ctypes.data,me.ctypes.data,nw,nr)
        cap=800*2**20
        for path in ("/sys/fs/cgroup/memory.max","/sys/fs/cgroup/memory/memory.limit_in_bytes"):
            if Path(path).is_file():
                raw=Path(path).read_text().strip()
                if raw.isdigit(): cap=min(cap,max(16*2**20,int(raw)//3))
        if "SC_AVPHYS_PAGES" in os.sysconf_names:
            cap=min(cap,max(16*2**20,os.sysconf("SC_AVPHYS_PAGES")*os.sysconf("SC_PAGE_SIZE")//4))
        print("setup: profiles",len(joins),"join groups",njob,"direct MiB",cap//2**20,
              "seconds",round(clock()-t0,1),flush=True)

        old={2:796804589668179561,3:1988263083951879782,4:1740338012028429474,
             24:2059150042970148471,25:1754081697493917762,26:1363962363848890341,
             27:469805455118830075,28:1414153784058462433}
        sums=Counter(); small_counts=Counter()
        done=ties=xor=0
        stop=START
        last=clock()
        for z in range(START,len(batch)):
            k=batch[z]; n=cnt[k]
            if 8*n<=cap:
                a=np.empty(n,dtype="<u8")
                lib.run(k,n,a.ctypes.data,0,0)
                if k%32 in old:
                    sums[k%32]=(sums[k%32]+sum(map(int,a)))%p
                    small_counts[k%32]+=n
                hits,x=check_array(a); xor^=x
                del a
            else:
                assert shutil.disk_usage(".").free>8*n+16*2**20
                lib.run(k,n,None,1,0)
                hits=set(); nn=0
                for j in range(16):
                    path=Path(f"bucket-{j}")
                    a=np.fromfile(path,dtype="<u8")
                    nn+=len(a); h,x=check_array(a); hits.update(h);xor^=x
                    del a
                    path.unlink()
                assert nn==n
            for v in sorted(hits):
                lib.run(k,n,None,2,v)
                matches=[]
                for line in Path("hits").read_text().splitlines():
                    t,i,u,j=map(int,line.split())
                    f=unrank(tabs[t][0],i)+unrank(tabs[u][0],j)
                    assert tuple(sorted(f,reverse=True))==f
                    assert sum(sz[x] for x in f)==28 and sum(tag[x] for x in f)==k
                    a=[1]
                    for x in f: a=mul(a,list(map(int,roots[x,2:3+sz[x]])),p)
                    assert sum(x*inv[j] for j,x in enumerate(a,1))%p==v
                    matches.append((treecode(f),exact(f)))
                assert len(matches)>=2 and len({c for c,a in matches})==len(matches)
                for i,(c,a) in enumerate(matches):
                    for e,b in matches[:i]:
                        ties+=1
                        if a==b: print("COUNTEREXAMPLE",k,v,c,e,a,flush=True)
                        else:
                            j=next(j for j in range(407) if a[j]!=b[j])
                            print("rejected tie",k,v,c,e,j,a[j],b[j],flush=True)
            done+=n; stop=z+1
            if clock()-last>12 or stop==len(batch):
                last=clock()
                print("completed half-open interval",START,stop,"trees",done,
                      "ties",ties,"xor",xor,"seconds",round(last-t0,1),flush=True)
            if clock()-t0>255: break
        for l,n in small_counts.items():
            if n==sum(v for k,v in cnt.items() if k%32==l): assert sums[l]==old[l]
        assert done==sum(cnt[k] for k in batch[START:stop])
        print("FINAL SHARD",START,stop,"of",len(batch),"trees",done,"ties",ties,
              "xor",xor,"elapsed",round(clock()-t0,1),flush=True)
    finally:
        os.chdir(prev)
```
