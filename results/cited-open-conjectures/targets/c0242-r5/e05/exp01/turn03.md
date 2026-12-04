```python
from math import comb
from pathlib import Path
from shutil import which
from subprocess import run, TimeoutExpired
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import primerange

N = 8201
hard = [
    209,210,211,413,414,415,919,920,921,1255,1256,1257,
    1681,1682,1683,2221,2423,2424,2425,2563,2579,2580,2581,2582,2583,
    2821,2822,2823,3055,3341,3342,3343,3875,3876,3877
]
B = [1]
for k in range(N//2):
    B.append(-B[-1]*(N-k)//(k+1))
C = [v*(N-2*k)**2 for k,v in enumerate(B)]
primes = list(reversed(list(primerange(4101,8192))))

# Stream matches into the next prime instead of retaining millions of prefixes.
# The hash is only a bucket selector: both residues are compared exactly.
src = r'''
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
struct Stage {
    int p,h,w,r,cut,shift;
    vector<int> b,c,head,link,key;
    uint64_t count=0;
};
vector<Stage> st;
vector<int8_t> a;
size_t allocated=0;
int mod(int x,int p){int z=x%p;return z<0?z+p:z;}
uint32_t bucket(int key,int shift){
    return (uint32_t(key)*uint32_t(2654435761u))>>shift;
}
void build_node(Stage &s,int j,int x,int y,int id){
    if(j==s.w){
        int k=mod(x,s.p)*s.p+mod(y,s.p);
        auto u=bucket(k,s.shift);
        s.key[id]=k;s.link[id]=s.head[u];s.head[u]=id;return;
    }
    for(int v=-1;v<=1;v++)
        build_node(s,j+1,x+v*s.b[j],y+v*s.c[j],3*id+v+1);
}
void prepare(Stage &s){
    int R=1;
    for(int j=0;j<s.r;j++) R*=3;
    int bits=1;
    while((1u<<bits)<unsigned(R+R/2)) ++bits;
    int buckets=1<<bits;s.shift=32-bits;
    allocated+=size_t(4)*(size_t(buckets)+2ull*R);
    if(allocated>225ull*1024*1024) throw runtime_error("table-budget");
    s.head.assign(buckets,-1);s.key.resize(R);s.link.resize(R);
    build_node(s,s.cut,0,0,0);
}
void walk(int i);
void probe(int i,int j,int x,int y){
    Stage &s=st[i];
    if(j<s.cut){
        for(int v=-1;v<=1;v++){
            a[j]=v;probe(i,j+1,x+v*s.b[j],y+v*s.c[j]);
        }
        return;
    }
    int k=mod(-x,s.p)*s.p+mod(-y,s.p);
    for(int id=s.head[bucket(k,s.shift)];id>=0;id=s.link[id]){
        if(s.key[id]!=k) continue;
        int code=id;
        for(int l=s.w-1;l>=s.cut;l--){a[l]=code%3-1;code/=3;}
        ++s.count;walk(i+1);
    }
}
void walk(int i){
    if(i==int(st.size())) throw runtime_error("six-prime-survivor");
    Stage &s=st[i];
    if(s.head.empty())prepare(s);
    int x=0,y=0;
    for(int j=0;j<s.h;j++){x+=a[j]*s.b[j];y+=a[j]*s.c[j];}
    probe(i,s.h,x,y);
}
int main(){
    int S;cin>>S;st.resize(S);
    int h=1;double logm=0;
    for(auto &s:st){
        cin>>s.p>>s.w;s.h=h;
        int d=s.w-h;
        s.r=min({14,d,max(0,int(round((d+logm)/2)))});
        s.cut=s.w-s.r;
        logm=max(0.0,logm+d-2*log(double(s.p))/log(3.0));
        s.b.resize(s.w);s.c.resize(s.w);
        for(auto &v:s.b)cin>>v;
        for(auto &v:s.c)cin>>v;
        h=s.w;
    }
    a.resize(h);a[0]=1;
    try{walk(0);}
    catch(const runtime_error &e){cout<<"DEFER "<<e.what()<<" "; }
    for(auto &s:st)cout<<s.count<<" ";
    cout<<"\n";
}
'''

def rows(t):
    use = [p for p in primes if N-p >= t][:6]
    fields = [str(len(use))]
    for p in use:
        e = N-p
        assert t <= e <= 4098
        fields.extend((f"{p} {e-t+1}",
                       " ".join(str(x%p) for x in B[t:e+1]),
                       " ".join(str(x%p) for x in C[t:e+1])))
    return use, "\n".join(fields)+"\n"

cc = which("g++") or which("clang++") or which("c++")
if not cc:
    print("No C++ compiler; deferred indices unchanged.")
else:
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"join")
        compiled = run([cc,"-O3","-std=c++17","-x","c++","-","-o",exe],
                       input=src,text=True,capture_output=True)
        if compiled.returncode:
            raise RuntimeError(compiled.stderr)
        def trial(t, seconds):
            ps, data = rows(t)
            q = run([exe],input=data,text=True,capture_output=True,timeout=seconds)
            if q.returncode:
                raise RuntimeError((q.returncode,q.stderr))
            s = q.stdout.split()
            if s[0]=="DEFER":
                return None,q.stdout.strip()
            counts = list(map(int,s))
            assert len(counts)==len(ps) and 0 in counts
            z = counts.index(0)+1
            return z,list(zip(ps[:z],counts[:z]))

        # Small controls can be checked directly, independently of the hash join.
        from itertools import product
        checked = 0
        for t in range(11,60):
            ps,_ = rows(t)
            p=ps[0]; e=N-p
            if e-t>8:
                continue
            tally=0
            for tail in product((-1,0,1),repeat=e-t):
                a=(1,)+tail
                tally+=int(sum(v*b for v,b in zip(a,B[t:]))%p==0 and
                           sum(v*c for v,c in zip(a,C[t:]))%p==0)
            z,path=trial(t,8)
            assert path[0]==(p,tally)
            checked+=1
        print("Brute-force control branches:",checked,flush=True)

        start=monotonic()
        solved={}
        order=[t for t in hard if t not in (2563,2579,2580)]+[2580,2579,2563]
        for t in order:
            remaining=262-(monotonic()-start)
            if remaining<2:
                break
            before=monotonic()
            try:
                z,path=trial(t,min(remaining,36 if t in (2563,2579,2580) else 18))
            except TimeoutExpired:
                print(t,"DEFER timeout",flush=True)
                continue
            if z is not None:
                solved[t]=z
            print(t,path,"seconds",round(monotonic()-before,2),flush=True)
        print("Excluded:",len(solved),"of",len(hard))
        print("Still deferred:",sorted(set(hard)-solved.keys()))
```
