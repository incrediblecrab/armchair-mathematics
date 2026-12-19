```python
from math import comb
from functools import cache
from hashlib import sha256
from random import Random
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import subprocess
import numpy as np

start=monotonic()
J=range(16)
pm=[(1<<j)-1 for j in J]
pc=np.array([i.bit_count() for i in range(32768)],dtype=np.int8)
ab=[(a,b) for a in range(7) for b in range(7-a)]
@cache
def C(n,k): return comb(n,k) if 0<=k<=n else 0
@cache
def L(n,k): return sum(C(n,i) for i in range(k+1))
def splits(p,q): return [2*L(p+2*r,r)*L(q+14-2*r,7-r) for r in range(8)]
def pack(a): return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def bits(x):
    while x:
        t=x&-x; yield t.bit_length()-1; x^=t
def planted(u,r):
    a,s,b=u
    return (s&pm[2*r]).bit_count()>=a+r and (s>>(2*r+1)).bit_count()+b<=7-r

V=[]
for s in range(32768):
    h=max(2*(s&m).bit_count()-j for j,m in enumerate(pm))
    for a,b in ab:
        if h>=max(2*a,2*(s.bit_count()+b)-15): V.append((a,s,b))

class Graph:
    def __init__(self,V):
        a,s,b=np.asarray(V,dtype=np.int32).T;k=pc[s]
        f=[];g=[]
        for j,m in enumerate(pm):
            c=pc[s&m]
            f.append([pack(c-a>=h) for h in range(23)])
            g.append([pack(15-j-k+c-b>=h) for h in range(23)])
        self.data=[]
        for a,s,b in V:
            z=[(j,(s&m).bit_count()) for j,m in enumerate(pm)
               if j in (0,15) or ((s>>(j-1))&3)==1]
            self.data.append(([f[j][j-c+a] for j,c in z],
                              [g[j][s.bit_count()-c+b] for j,c in z]))
    def row(self,i):
        u,v=self.data[i];x=y=0
        for z in u:x|=z
        for z in v:y|=z
        return x&y

G=Graph(V)
bucket={};reps=[];counts=[];members=[];group=[]
for i,u in enumerate(V):
    n=G.row(i);key=hash(n)
    for g in bucket.get(key,()):
        if G.row(reps[g])==n: break
    else:
        g=len(reps);reps.append(i);bucket.setdefault(key,[]).append(g)
        counts.append([0]*28); members.append(0)
    counts[g][ab.index((u[0],u[2]))]+=1
    members[g]|=sum(1<<r for r in range(8) if planted(u,r))
    group.append(g)
del G,bucket
U=[V[i] for i in reps];counts=np.asarray(counts,dtype=np.int32)
N=len(U);full=(1<<N)-1
G=Graph(U)
anchors=[pack([(m>>r)&1 for m in members]) for r in range(8)]
aa,ss,bb=np.asarray(U,dtype=np.int32).T
dom=[]
for j,m in enumerate(pm):
    c=pc[ss&m]
    x,y=c-aa,c-pc[ss]-bb
    dom.append(({h:pack(x<=h) for h in range(int(x.min()),int(x.max())+1)},
                {h:pack(y<=h) for h in range(int(y.min()),int(y.max())+1)}))
def dominated(i):
    a,s,b=U[i];k=s.bit_count();out=full
    for j,(f,g) in enumerate(dom):
        c=(s&pm[j]).bit_count()
        out &= f[c-a]&g[c-k-b]
    return out
def wt(p,q):
    return counts@np.array([C(p,a)*C(q,b) for a,b in ab],dtype=np.int64)
def weigh(w):
    planes=[pack((w>>j)&1) for j in range(int(w.max()).bit_length())]
    return lambda x:sum((x&z).bit_count()<<j for j,z in enumerate(planes))
def check_hit(p,q,Q):
    raw=[u for u,g in zip(V,group) if (Q>>g)&1 and u[0]<=p and u[2]<=q]
    M=len(raw);T=Graph(raw);selected=(1<<M)-1
    assert all(T.row(i)==selected for i in range(M))
    # Independent all-prefix certificate. Each row is checked simultaneously
    # against every selected trace, including itself.
    a,s,b=np.asarray(raw,dtype=np.int32).T;k=pc[s]
    fs=[];gs=[]
    for j,m in enumerate(pm):
        c=pc[s&m]
        fs.append([pack(c-a>=h) for h in range(23)])
        gs.append([pack(15-j-k+c-b>=h) for h in range(23)])
    for a,s,b in raw:
        x=y=0
        for j,m in enumerate(pm):
            c=(s&m).bit_count()
            x|=fs[j][j-c+a];y|=gs[j][s.bit_count()-c+b]
        assert x&y==selected
    v=sum(C(p,a)*C(q,b) for a,s,b in raw)
    assert v>max(splits(p,q))
    print("HIT",p,q,"weight",v,"splits",splits(p,q),"types",raw,flush=True)
    raise SystemExit

native=r'''
#include <algorithm>
#include <vector>
#include <cassert>
#include <cstdio>
#include <cstdint>
using Q=uint64_t;
struct Vertex { int a,kb,id; Q cnt[2]={},miss[2]={}; };
struct Graph {
 int n,k,c; std::vector<int> ofs{0};std::vector<uint16_t> lo,hi;
 std::vector<Q> val;std::vector<Vertex> V;
 Graph(int n,int c):n(n),k((n+63)/64),c(c){}
 void add(const Q*x,int a,int s,int b,int id){
   for(int j=0;j<k;){int l=j++;Q t=x[l];while(j<k&&x[j]==t)++j;
     if(t){lo.push_back(l);hi.push_back(j);val.push_back(t);}}
   ofs.push_back(val.size());
   Vertex u{};u.a=a;u.kb=b+__builtin_popcount((unsigned)s);u.id=id;
   for(int j=0;j<16;j++){int t=__builtin_popcount((unsigned)s&((1u<<j)-1));
     u.cnt[j/8]|=Q(t)<<(8*(j%8));u.miss[j/8]|=Q(j-t)<<(8*(j%8));}
   V.push_back(u);
 }
 bool pass(int i,int j)const{
   const auto &s=V[i],&t=V[j];constexpr Q H=0x8080808080808080ULL;
   Q h=0x0101010101010101ULL*std::max(s.a+t.a,s.kb+t.kb-15);
   for(int z=0;z<2;z++)if((H+t.cnt[z]-s.miss[z]-h)&H)return true;
   return false;
 }
 void filter(int i,std::vector<int>&pos,Q*x)const{
   int w=0,t=ofs[i],end=ofs[i+1];
   for(int z:pos){while(t<end&&hi[t]<=z)++t;if(t==end)break;
     if(lo[t]<=z&&(x[z]&=val[t]))pos[w++]=z;}pos.resize(w);
 }
 Q run(const Q*W,Q*st,const char*path)const{
   FILE*out=path?fopen(path,"wb"):nullptr;if(path)assert(out);
   std::vector<Q>w(W,W+n),A(k),x(k);std::vector<int> C,pos;
   for(int i=0;i<n;i++)if(w[i])A[i/64]|=Q(1)<<(i%64);
   Q ub=0,nb=0,checks=0,H=1469598103934665603ULL;
   auto token=[&](Q z){H=(H^z)*1099511628211ULL;};
   auto record=[&](Q m){
     assert(m);token(m);token(C.size());if(out)fprintf(out,"%llu",(unsigned long long)m);
     for(unsigned u=0;u<C.size();u++){int i=C[u];token(V[i].id);if(out)fprintf(out," %d",V[i].id);
       for(unsigned t=0;t<u;t++){assert(!pass(i,C[t]));++checks;}}
     if(out)fputc('\n',out);ub+=m;++nb;
   };
   int l=0;
   while(l<c){
     while(l<c&&!w[l])++l;if(l==c)break;C.assign(1,l);int a=-1;
     for(int t=ofs[l];t<ofs[l+1]&&a<0;t++)for(int z=std::max(c/64,(int)lo[t]);z<hi[t];z++){
       Q v=A[z]&val[t];if(z==c/64)v&=~Q(0)<<(c%64);
       if(v){a=z*64+__builtin_ctzll(v);break;}}
     if(a>=0)C.push_back(a);int seed=a<0?l:a,last=(c+63)/64;pos.clear();
     for(int t=ofs[seed];t<ofs[seed+1];t++)
       for(int z=std::max(l/64,(int)lo[t]);z<std::min(last,(int)hi[t]);z++){
         Q v=val[t]&A[z];if(z==last-1&&(c%64))v&=(Q(1)<<(c%64))-1;
         if(v){x[z]=v;pos.push_back(z);}}
     if(a>=0)filter(l,pos,x.data());
     while(!pos.empty()){int j=pos[0]*64+__builtin_ctzll(x[pos[0]]);
       C.push_back(j);filter(j,pos,x.data());}
     Q m=w[l];for(int i:C)m=std::min(m,w[i]);record(m);
     for(int i:C)if(!(w[i]-=m))A[i/64]^=Q(1)<<(i%64);
   }
   for(int i=c;i<n;i++)if(w[i]){C.assign(1,i);record(w[i]);w[i]=0;}
   for(Q v:w)assert(!v);if(out)assert(fclose(out)==0);
   st[0]=nb;st[1]=checks;st[2]=H;return ub;
 }
};
extern "C"{
void* mk(int n,int c){return new Graph(n,c);}
void add(void*g,const Q*x,int a,int s,int b,int id){((Graph*)g)->add(x,a,s,b,id);}
Q run(void*g,const Q*w,Q*t,const char*p){return ((Graph*)g)->run(w,t,p);}
void release(void*g){delete (Graph*)g;}
}
'''
def batch(lib,D,r,P,tag,rival=None):
    A=D&anchors[r];O=D&~A;ax=set(bits(A));rv=set(bits(anchors[rival]&D)) if rival is not None else set()
    def key(i):
        inside=i in ax
        return inside,((O if inside else A)&~G.row(i)).bit_count(),i not in rv,-members[i].bit_count(),U[i],i
    order=sorted(bits(D),key=key)
    ix=np.asarray(order,dtype=np.int32)
    T=[U[i] for i in order];local=Graph(T);n=len(T);univ=(1<<n)-1;cut=n-len(ax);width=((n+63)//64)*8
    handle=lib.mk(n,cut)
    for i,(a,s,b) in enumerate(T):
        inc=univ^local.row(i)
        assert not (inc>>i)&1
        if i>=cut:assert inc>>cut==0
        lib.add(handle,inc.to_bytes(width,"little"),a,s,b,order[i])
    del local
    fail=[];audit=[];classes=checks=0
    for p,q in P:
        w=np.ascontiguousarray(wt(p,q)[ix],dtype=np.uint64)
        assert sum(map(int,w))<2**63
        B=max(splits(p,q));lb=sum(map(int,w[cut:]))
        if lb>B:check_hit(p,q,A)
        st=np.zeros(3,dtype=np.uint64)
        # Supply a filename instead of None to emit every certificate bin:
        # each line contains its multiplicity and original quotient indices.
        ub=lib.run(handle,w.ctypes.data,st.ctypes.data,None)
        assert ub>=lb
        if ub>B:fail.append((p,q,ub-B))
        audit.append((p,q,r,lb,ub,B,*map(int,st)))
        classes+=int(st[0]);checks+=int(st[1])
    lib.release(handle)
    text="".join(",".join(map(str,v))+"\n" for v in audit)
    print("BATCH",tag,"anchor",r,"pairs",len(P),"vertices",n,"bins",classes,"direct pair checks",checks,
          "auditSHA",sha256(text.encode()).hexdigest(),"failed",fail,
          "elapsed",round(monotonic()-start,1),flush=True)
    return {(p,q) for p,q,_ in fail}

def fork(r,t,P):
    # Choose one fixed pivot for the whole split transition. Its score affects
    # speed only; exhaustiveness follows from closed-neighborhood dominance.
    rng=Random(17015+8*r+t)
    examples=sorted(P)
    weight=weigh(wt(*examples[len(examples)//2]))
    best=(-1,-1,-1)
    for X,Y in ((anchors[r],anchors[t]),(anchors[t],anchors[r])):
        eligible=list(bits(X&~Y))
        for i in rng.sample(eligible,min(len(eligible),1500)):
            v=weight(dominated(i)&X);h=weight(Y&~G.row(i))
            best=max(best,(min(v,h),v*h,i))
    i=best[-1];plus=G.row(i);removed=dominated(i)
    for j in bits(removed):
        assert not G.row(j)&~plus
    print("FORK",r,t,"pivot index,type",i,U[i],"dominated",removed.bit_count(),
          "checked neighborhood containments",removed.bit_count(),flush=True)
    return plus,full^removed

# Turn 5 found contiguous failed rows for p=2,...,8, and Turn 6's
# sorted r=0 group ended at (8,58). Reconstruct that entire missing group.
P0=[]
for p,hi in enumerate([29,33,36,42,48,53,58],2):
    for q in range(p,hi+1):
        sp=splits(p,q)
        if sp.index(max(sp))==0:P0.append((p,q))
assert len(P0)==68
hard={(i,i) for i in range(2,10)}|{
    (2,3),(3,5),(3,8),(4,7),(5,9),(6,10),(7,12),
    (2,5),(2,6),(2,11),(3,9),(4,12),(5,15)}
assert len(hard)==21

with TemporaryDirectory() as tmp:
    cpp=Path(tmp)/"bins.cpp";so=Path(tmp)/"bins.so";cpp.write_text(native)
    subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(cpp),"-o",str(so)],check=True)
    lib=ct.CDLL(str(so));ptr=ct.c_void_p;integer=ct.c_int
    for name,args,ret in [("mk",[integer,integer],ptr),("add",[ptr,ptr]+[integer]*4,None),
                          ("run",[ptr,ptr,ptr,ct.c_char_p],ct.c_uint64),("release",[ptr],None)]:
        f=getattr(lib,name);f.argtypes=args;f.restype=ret
    hard |= batch(lib,full,0,P0,"missing-root-r0")
    clusters={}
    for p,q in sorted(hard):
        sp=splits(p,q)
        rs=sorted(range(8),key=lambda r:(-sp[r],r))[:2]
        clusters.setdefault(tuple(sorted(rs)),[]).append((p,q))
    print("ROOT FAILURES BY LEADING SPLITS",clusters,flush=True)
    left=set()
    for (r,t),P in sorted(clusters.items()):
        plus,minus=fork(r,t,P)
        incomplete=set()
        for sign,D in (("+",plus),("-",minus)):
            by={}
            for p,q in P:
                weight=weigh(wt(p,q))
                best=max(range(8),key=lambda j:(weight(D&anchors[j]),-j))
                by.setdefault(best,[]).append((p,q))
            for best,Z in sorted(by.items()):
                rival=r if best!=r else t
                incomplete |= batch(lib,D,best,Z,f"{r},{t}{sign}",rival)
        left|=incomplete
        print("TRANSITION",r,t,"closed",sorted(set(P)-incomplete),"unresolved",sorted(incomplete),flush=True)
    print("ALL REMAINING ZERO-TOP PAIRS",sorted(left),"seconds",round(monotonic()-start,1),flush=True)
```
