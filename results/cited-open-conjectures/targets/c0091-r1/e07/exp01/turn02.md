```python
from pathlib import Path
import subprocess, sys
d = Path("/tmp/homogeneous_frontier_dfez6pvx")
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using P=array<int,10>;
using B=uint64_t;
struct Shape {
    string s;
    int w=0,n4=0;
    vector<int> owner;
    vector<P> p;
    unordered_map<B,int> index;
    B key(const P &a) const {
        B k=0;
        for(int i=0;i<2*w;i++) k=(k<<4)|a[i];
        return k;
    }
    void gen(P &a,int i,int h) {
        if(i==w) {p.push_back(a);return;}
        for(int x=0;x<=h;x++) {
            if(i && owner[i]==owner[i-1] && x!=a[2*i-2]) continue;
            int m=max(h,x+1);
            for(int y=0;y<=m;y++) if(x!=y) {
                a[2*i]=x;a[2*i+1]=y;
                gen(a,i+1,max(m,y+1));
            }
        }
    }
    Shape(string t):s(t) {
        for(int i=0;i<(int)s.size();i++) for(int j=0;j<s[i]-'0';j++) owner.push_back(i);
        w=owner.size();assert(w<=5);
        P a{};gen(a,0,0);
        auto h=[&](const P &v){return w?*max_element(v.begin(),v.begin()+2*w):-1;};
        sort(p.begin(),p.end(),[&](const P&a,const P&b){
            return h(a)!=h(b)?h(a)<h(b):a<b;
        });
        for(int i=0;i<(int)p.size();i++) {index[key(p[i])]=i;n4+=h(p[i])<4;}
    }
    int id(P a) const {
        int c[16]={},h=0;
        for(int i=0;i<2*w;i++) {
            int x=a[i];if(!c[x])c[x]=++h;a[i]=c[x]-1;
        }
        return index.at(key(a));
    }
};
map<string,Shape> shapes;
Shape& shape(string s) {return shapes.try_emplace(s,s).first->second;}
struct Op {
    vector<int> offset{0},target;int ndest=0;
    Op(string s,string t,vector<int> order,vector<int> in,int mode,int q) {
        auto &a=shape(s),&b=shape(t);
        int n=q?a.n4:a.p.size();
        ndest=q?b.n4:b.p.size();
        for(int id=0;id<n;id++) {
            const P &p=a.p[id];
            P pp{};
            int vals[2][2]={};
            auto emit=[&]() {
                for(int l=0;l<b.w;l++) {
                    int j=order[l];
                    for(int e=0;e<2;e++) pp[2*l+e]=j>=0?p[2*j+e]:vals[-1-j][e];
                }
                int z=b.id(pp);
                assert(z<ndest);
                for(int k=offset.back();k<(int)target.size();k++) if(target[k]==z)return;
                target.push_back(z);
            };
            int h=a.w?1+*max_element(p.begin(),p.begin()+2*a.w):0;
            auto lim=[&](int h){return q?min(q,h+1):h+1;};
            if(mode==2) emit();
            else if(mode==1) {
                int i=in[0],j=in[1],x=p[2*i+1],y=p[2*j+1];
                int u=p[2*i],v=p[2*j];
                if(x!=y) {
                    vals[0][0]=x;vals[1][0]=y;
                    for(int e=0;e<lim(h);e++) {
                        if(e==x || (u==y?e==u:(e!=u && e!=y)))continue;
                        vals[0][1]=e;
                        for(int f=0;f<lim(max(h,e+1));f++) {
                            if(f==y || (v==x?f==v:(f!=v && f!=x)))continue;
                            vals[1][1]=f;emit();
                        }
                    }
                }
            } else {
                int k=in.size(),x=p[2*in[0]+1];
                bool ok=true;for(int j:in)ok &= p[2*j+1]==x;
                if(ok) {
                    int u=p[2*in[0]];
                    vals[0][0]=vals[1][0]=x;
                    if(k==1) {
                        for(int v=0;v<lim(h);v++) if(v!=u && v!=x) {
                            vals[0][1]=u;vals[1][1]=v;emit();
                            vals[0][1]=v;vals[1][1]=u;emit();
                            vals[0][1]=v;vals[1][1]=v;emit();
                        }
                    } else if(k==2) {
                        int v=p[2*in[1]];
                        for(int e=0;e<lim(h);e++)
                            if(e!=x && (u==v?e!=u:(e==u || e==v))) {
                                vals[0][1]=e;emit();
                            }
                    } else {
                        int v=p[2*in[1]],z=p[2*in[2]];
                        if((u==v)+(u==z)+(v==z)==1) emit();
                    }
                }
            }
            offset.push_back(target.size());
        }
    }
};
extern "C" int countp(const char *s,int q){
    auto &a=shape(s);return q?a.n4:a.p.size();
}
extern "C" void* newop(const char*s,const char*t,int *ord,int w,int *in,int k,int mode,int q) {
    return new Op(s,t,vector<int>(ord,ord+w),vector<int>(in,in+k),mode,q);
}
extern "C" void applyop(Op *a, const B*bits,int words,B*out,int destwords) {
    memset(out,0,8*destwords);
    for(int i=0;i<words;i++){
        B v=bits[i];while(v) {
            int j=i*64+__builtin_ctzll(v);v&=v-1;
            for(int k=a->offset[j];k<a->offset[j+1];k++) {
                int t=a->target[k];out[t/64]|=B(1)<<(t%64);
            }
        }
    }
}
'''
(d/"small.cpp").write_text(cpp)
subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",str(d/"small.cpp"),"-o",str(d/"small.so")],check=True)
py = r'''
from frontier import layout,choices,owners,graph,direct
from functools import cache,lru_cache
from itertools import combinations,permutations
from pathlib import Path
import ctypes as C
L=C.CDLL(str(Path(__file__).with_name("small.so")))
ip=C.POINTER(C.c_int)
L.countp.argtypes=(C.c_char_p,C.c_int)
L.newop.argtypes=(C.c_char_p,C.c_char_p,ip,C.c_int,ip,C.c_int,C.c_int,C.c_int)
L.newop.restype=C.c_void_p
L.applyop.argtypes=(C.c_void_p,C.c_char_p,C.c_int,C.c_char_p,C.c_int)
L.applyop.restype=None
def name(s):return ''.join(map(str,s)).encode()
@cache
def count(s,q):return L.countp(name(s),q)
@cache
def op(s,t,order,I,mode,q):
    ints=lambda x:(C.c_int*len(x))(*x)
    ptr=L.newop(name(s),name(t),ints(order),len(order),ints(I),len(I),mode,q)
    m,n=(count(s,q)+63)//64,(count(t,q)+63)//64
    buf=C.create_string_buffer(8*n)
    def image(a):
        if not a:return 0
        L.applyop(ptr,a.to_bytes(8*m,"little"),m,buf,n)
        return int.from_bytes(buf.raw,"little")
    return image

@cache
def steps(s,W):
    out=[]
    for I in choices(s,min(5,W)):
        t,order=layout(s,I)
        out.append((t,order,I,0,(I,)))
    # Eliminate a width-six peak with two nonadjacent steps by commuting them.
    # An adjacent k=1,k=3 peak also commutes: both steps then have k=2.
    # Remaining peaks consist of a rung on an unordered pair of old ports.
    if W==6 and sum(s)==5:
        for i,j in combinations(range(5),2):
            t1,o1=layout(s,(i,))
            J=tuple(sorted((o1.index(j),o1.index(-1))))
            t,o2=layout(t1,J)
            order=tuple(-2 if k<0 else (-1 if o1[k]<0 else o1[k]) for k in o2)
            out.append((t,order,(i,j),1,((i,),J)))
    return tuple(out)

@cache
def syms(s):
    o=owners(s)
    return tuple(p for p in permutations(range(len(o)))
                 if all((o[i]==o[j])==(o[p[i]]==o[p[j]])
                        for i in range(len(o)) for j in range(i)))

def children(s,F,U,W):
    for t,order,I,mode,extension in steps(s,W):
        f=op(s,t,order,I,mode,4)(F)
        u=op(s,t,order,I,mode,0)(U)
        if u:yield t,f,u,extension
'''
(d/"small.py").write_text(py)
sys.path.insert(0,str(d))
import small as m, frontier as f
import random
rng=random.Random(1641)
shapes=[(3,),(1,),(2,),(1,1),(1,2),(1,1,1),(2,2),(1,1,2),(1,1,1,1),
        (1,2,2),(1,1,1,2),(1,1,1,1,1)]
for s in shapes:
    print("shape",s,"patterns",m.count(s,4),m.count(s,0),"steps",len(m.steps(s,6)),flush=True)
checked=0
for s in shapes:
    for t,order,I,mode,extension in m.steps(s,6):
        for q in (4,0):
            if mode==0 and max(sum(s),sum(t))<=4:
                old=f.masks(s,I,q)
                native=m.op(s,t,order,I,mode,q)
                for j in range(len(old)):
                    assert old[j]==native(1<<j),(s,I,q,j)
                    checked+=1
            if mode==1:
                P,_,n=f.universe(s)
                native=m.op(s,t,order,I,mode,q)
                ids=rng.sample(range(n if q else len(P)),18)
                _,idx,_=f.universe(t)
                for j in ids:
                    p=P[j]
                    x,y=(p[2*i+1] for i in I)
                    u,v=(p[2*i] for i in I)
                    z=set()
                    if x!=y:
                        for e in range(q or max(p)+3):
                            for g in range(q or max(p)+3):
                                if e==x or g==y or len({u,y,e})!=2 or len({v,x,g})!=2:continue
                                a=tuple(vv for k in order for vv in
                                        ((p[2*k],p[2*k+1]) if k>=0 else ((x,e) if k==-1 else (y,g))))
                                z.add(idx[f.norm(a)])
                    assert native(1<<j)==sum(1<<l for l in z),(s,I,q,p)
                    checked+=1
print("independent single-row checks passed:",checked,flush=True)
```
