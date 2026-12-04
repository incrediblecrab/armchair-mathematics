```python
from pathlib import Path
from tempfile import mkdtemp
from subprocess import run
from itertools import combinations
from math import comb
from random import Random

work = Path(mkdtemp(prefix="sparse67_", dir=".")).resolve()
src = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using U = uint64_t;
constexpr U ONE = 0x0001000100010001ULL, HI = ONE << 15;
struct Mod {
    int p;
    U reduce(U x) const { return x - ((((x + ONE*(32768-p)) & HI)>>15)*p); }
    U add(U x,U y) const { return reduce(x+y); }
    U sub(U x,U y) const { return reduce(x+ONE*p-y); }
    U col(int k,int a) const {
        U x=0;
        for(int j=0;j<4;++j){x |= U(a)<<(16*j); a=int(int64_t(a)*k%p);}
        return x;
    }
};
template<class F> void tuples(int t,int lo,int hi,const std::vector<U>& v,
                              Mod mod,bool alt,F visit) {
    if(t==0){visit(0,0,hi);return;}
    for(int a=lo;a<=hi-t;++a) {
        if(t==1){visit(v[a],U(a),a);continue;}
        for(int b=a+1;b<=hi-t+1;++b) {
            U s=alt?mod.sub(v[a],v[b]):mod.add(v[a],v[b]);
            U code=(U(a)<<10)|b;
            if(t==2){visit(s,code,a);continue;}
            for(int c=b+1;c<hi;++c)visit(mod.add(s,v[c]),(code<<10)|c,a);
        }
    }
}
struct Entry {U key,code; int next;};
extern "C" const U* layer(int p,int N,int K,const int* ks,const int* ws,
                          int cuts,int oldLeft,int holes,int t,U target,int* count) {
    static std::vector<U> v,out;
    static std::vector<int> head;
    static std::vector<Entry> rows;
    out.clear(); *count=0;
    if(t>K)return nullptr;
    Mod mod{p};
    v.resize(K);
    for(int h=0;h<K;++h){
        int w=ws[h];
        if(cuts && ((oldLeft+int(2*ks[h]>N)*holes)&1)) w=w?p-w:0;
        v[h]=mod.col(ks[h],w);
    }
    int i=t/2,j=t-i,M=K-j,num=1;
    for(int a=1;a<=i;++a)num=num*(M-a+1)/a;
    int lg=1;
    while((1<<lg)<num)++lg;
    head.assign(1<<lg,-1); rows.clear();rows.reserve(num);
    auto hash=[&](U x){return ((x^(x>>25)^(x>>46))*11400714819323198485ULL)>>(64-lg);};
    tuples(i,0,K-j,v,mod,cuts,[&](U key,U code,int){
        int h=int(hash(key));
        rows.push_back({key,code,head[h]});head[h]=int(rows.size())-1;
    });
    tuples(j,i,K,v,mod,cuts,[&](U s,U code,int first){
        U key=(cuts && (i&1))?mod.add(target,s):mod.sub(target,s);
        for(int h=head[hash(key)];h>=0;h=rows[h].next){
            const auto &e=rows[h];
            if(e.key==key && (!i || int(e.code&1023)<first))
                out.push_back((e.code<<(10*j))|code);
        }
    });
    *count=int(out.size());return out.data();
}
'''
(work/"layer.cc").write_text(src)
run(["c++","-std=c++17","-O3","-shared","-fPIC",str(work/"layer.cc"),"-o",str(work/"layer.so")],check=True)
wrapper = '''
import ctypes as C
from pathlib import Path
lib=C.CDLL(str(Path(__file__).with_name("layer.so").resolve()))
I=C.c_int
U=C.c_uint64
PI=C.POINTER(I)
lib.layer.argtypes=[I,I,I,PI,PI,I,I,I,I,U,PI]
lib.layer.restype=C.POINTER(U)
def arrays(ks,ws):
    return (I*len(ks))(*ks),(I*len(ks))(*ws)
def query(p,N,ks,arr,cuts,left,holes,t,target):
    assert 2<=p<16384 and len(ks)<=1024 and 0<=t<=6
    count=I()
    ptr=lib.layer(p,N,len(ks),*arr,cuts,left,holes,t,
                  sum((a%p)<<(16*j) for j,a in enumerate(target)),C.byref(count))
    for h in range(count.value):
        z=ptr[h]
        yield tuple(ks[(z>>(10*j))&1023] for j in reversed(range(t)))
'''
(work/"kernel.py").write_text(wrapper)
import sys
sys.path.insert(0,str(work))
from kernel import arrays, query

rng=Random(678193)
checks=returns=0
for N in range(5,16):
    for p in (5,11,101):
        ks=sorted(rng.sample(range(N+1),min(10,N+1)))
        ws=[(-1)**k*comb(N,k)%p for k in ks]
        arr=arrays(ks,ws)
        for t in range(7):
            for cuts in (0,1):
                for holes in (0,1):
                    left=rng.randrange(2)
                    bucket={}
                    for ix in combinations(range(len(ks)),t):
                        ss=tuple(sum(ws[h]*ks[h]**j*(-1)**(cuts*(left+i+holes*(2*ks[h]>N)))
                                     for i,h in enumerate(ix))%p for j in range(4))
                        bucket.setdefault(ss,set()).add(tuple(ks[h] for h in ix))
                    targets={(0,0,0,0),rng.choice(list(bucket))}
                    for target in targets:
                        got=list(query(p,N,ks,arr,cuts,left,holes,t,target))
                        assert len(got)==len(set(got)) and set(got)==bucket.get(target,set())
                        checks+=1
                        returns+=len(got)
print("work directory:",work.name)
print("ordered modular join vs brute force: queries, returned subsets =",checks,returns)
```
