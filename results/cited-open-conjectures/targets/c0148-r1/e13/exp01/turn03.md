```python
from pathlib import Path
import subprocess, sys

w = Path("/tmp/wilson16-4r31jhpe")
assert (w / "sweep.py").is_file()
(w / "cert.cpp").write_text(r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using U = unsigned __int128;
using I = int64_t;
using V = uint64_t;

template<class L, class H> struct Word {
    L lo;
    H hi;
    static Word integer(I v) { return {L(v), H(-(v<0))}; }
    friend Word operator+(Word a,Word b) {
        L v=a.lo+b.lo;
        return {v,H(a.hi+b.hi+(v<a.lo))};
    }
    friend Word operator-(Word a,Word b) {
        return {L(a.lo-b.lo),H(a.hi-b.hi-(a.lo<b.lo))};
    }
    bool zero() const { return !lo && !hi; }
    bool neg() const { return (hi>>(8*sizeof(H)-1))!=0; }
    bool operator==(Word b) const { return lo==b.lo && hi==b.hi; }
};

template<class Z> int scan(const I* c,int nt,int D,int B,I* count,int* detail) {
    constexpr int n=16;
    int maxraw=(D+n)*B+D;
    std::vector<Z> g(maxraw+1), fixed((B+1)*D*n), mix((B+1)*n*n);
    auto note=[&](int kind,int l,int h,int s,int p,int j) {
        if(!detail[4]) {
            detail[4]=kind; detail[5]=l; detail[6]=h;
            detail[7]=s; detail[8]=p; detail[9]=j;
        }
    };
    for(int l=0;l<nt;l++,c+=(B+1)*(D+1)) {
        struct Entry {int a,b; Z value;};
        std::vector<Entry> terms;
        for(int b=0;b<=B;b++) for(int a=0;a<=D;a++)
            if(I v=c[b*(D+1)+a]) terms.push_back({a,B-b,Z::integer(v)});
        for(int m=1;m<=D+n;m++) {
            int raw=B*m+D, top=raw-n;
            std::fill_n(g.begin(),raw+1,Z{});
            for(const auto& e:terms) {
                int d=e.a+e.b*m;
                g[d]=g[d]+e.value;
            }
            // Sixteen prefix sums divide the formal series by (1-q)^16.
            for(int j=0;j<n;j+=2) {
                Z x{},y{};
                for(int d=0;d<=raw;d++) {
                    x=x+g[d]; y=y+x; g[d]=y;
                }
            }
            auto fail=[&](int code,int d) {
                detail[0]=l; detail[1]=m; detail[2]=d; return code;
            };
            for(int d=top+1;d<=raw;d++) if(!g[d].zero()) return fail(1,d);
            for(int d=0;d<=top/2;d++) if(!(g[d]==g[top-d])) return fail(2,d);
            for(int d=0;d<=top;d++) {
                if(g[d].neg()) return fail(3,d);
                if(m<=D) ++count[g[d].zero()?1:0];
            }
            if(m>D) {
                int t=m-D-1;
                auto get=[&](int d) {return d<=top?g[d]:Z{};};
                for(int h=0;h<=B;h++) {
                    for(int s=0;s<D;s++) fixed[(h*D+s)*n+t]=get(h*m+s);
                    // m=D+i+j+1 and s=D+i, hence i+j=t.
                    for(int i=0;i<=t;i++) mix[(h*n+i)*n+t-i]=get(h*m+D+i);
                }
            }
        }
        for(int h=0;h<=B;h++) {
            for(int s=0;s<D;s++) {
                Z* f=&fixed[(h*D+s)*n];
                for(int p=0;p<n;p++) {
                    ++count[f[0].neg()?4:f[0].zero()?3:2];
                    if(f[0].neg()) note(1,l,h,s,p,0);
                    for(int x=0;x<n-p-1;x++) f[x]=f[x+1]-f[x];
                }
            }
            Z* t=&mix[h*n*n];
            for(int p=0;p<n;p++) {
                Z row[n];
                std::copy_n(t,n-p,row);
                for(int j=0;j<n-p;j++) {
                    ++count[row[0].neg()?7:row[0].zero()?6:5];
                    if(row[0].neg()) note(2,l,h,D,p,j);
                    for(int x=0;x<n-p-j-1;x++) row[x]=row[x+1]-row[x];
                }
                for(int i=0;i<n-p-1;i++)
                    for(int j=0;j<n-p-i-1;j++)
                        t[i*n+j]=t[(i+1)*n+j]-t[i*n+j];
            }
        }
    }
    return 0;
}
extern "C" int cert(const I* c,int nt,int D,int B,int bits,I* count,int* detail) {
    if(bits<=128) return scan<Word<V,V>>(c,nt,D,B,count,detail);
    if(bits<=192) return scan<Word<U,V>>(c,nt,D,B,count,detail);
    if(bits<=256) return scan<Word<U,U>>(c,nt,D,B,count,detail);
    return 4;
}
''')
subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(w/"cert.cpp"),
                "-o",str(w/"cert.so")],check=True)
(w/"certify.py").write_text(r'''
from sweep import W,src,db,targets,load
from math import comb
import ctypes as ct, numpy as np, json, time, sys

lib=ct.CDLL(str(W/"cert.so"))
P=ct.c_void_p
K=ct.c_int
lib.cert.argtypes=[P,K,K,K,K,P,P]
lib.cert.restype=K
results=W/"certificates"
results.mkdir(exist_ok=True)
start=time.monotonic()
budget=float(sys.argv[1])
total=[0]*8
pairs=params=done=maxbits=0
first_bad_difference=None
for u in reversed(src):
    path=results/("_".join(map(str,u))+".json")
    D,B=db(u)
    ts=targets(u)
    if path.exists():
        rec=json.loads(path.read_text())
    else:
        c=load(u)
        assert c.shape==(len(ts),B+1,D+1) and c.dtype==np.int64 and c.flags.c_contiguous
        # Absolute bound for every quotient coefficient through m=D+16,
        # multiplied by 2^15 for all intermediate forward differences.
        M=B*(D+16)+D
        bound=(D+1)*(B+1)*max(-int(c.min()),int(c.max()))*comb(M+15,15)*2**15
        bits=bound.bit_length()+1
        assert bits<=256
        count=np.zeros(8,np.int64)
        detail=np.zeros(10,np.int32)
        rc=lib.cert(c.ctypes.data,len(ts),D,B,bits,count.ctypes.data,detail.ctypes.data)
        if rc:
            l,m,d=map(int,detail[:3])
            if rc in (1,2,3):
                f=c[l]
                exact=sum(int(f[b,a])*comb(d-a-(B-b)*m+15,15)
                          for b in range(B+1) for a in range(D+1) if a+(B-b)*m<=d)
                print("STOP",("remainder","reciprocity","negative scalar")[rc-1],
                      "mu,lambda,m,d,value",u,ts[l],m,d,exact,flush=True)
            raise RuntimeError(rc)
        rec=dict(count=count.tolist(),bits=bits,
                 first=detail[4:].tolist() if detail[4] else None)
        path.write_text(json.dumps(rec))
    v=rec["count"]
    assert sum(v[:2])==len(ts)*sum(B*m+D-15 for m in range(1,D+1))
    assert sum(v[2:5])==len(ts)*(B+1)*D*16
    assert sum(v[5:])==len(ts)*(B+1)*136
    if rec["first"] and first_bad_difference is None:
        kind,l,h,s,p,j=rec["first"]
        first_bad_difference=(u,ts[l],kind,h,s,p,j)
    total=[a+b for a,b in zip(total,v)]
    done+=1; pairs+=len(ts); params+=D; maxbits=max(maxbits,rec["bits"])
    if done%25==0: print("sources",done,"elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>budget: break
print("sources, dominated pairs, finite parameters, maximum signed bits:",
      done,pairs,params,maxbits)
print("finite (+,0), fixed (+,0,-), mixed (+,0,-):",total)
print("first negative Newton difference (not a witness):",first_bad_difference)
print("complete" if done==len(src) else "checkpoint")
''')
subprocess.run([sys.executable,str(w/"certify.py"),"240"],check=True)
```
