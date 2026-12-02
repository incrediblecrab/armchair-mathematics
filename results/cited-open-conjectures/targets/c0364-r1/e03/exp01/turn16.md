```python
import ctypes as C, ctypes.util as U, subprocess, tempfile, shutil, time
from pathlib import Path
from itertools import combinations as ch, combinations_with_replacement as cwr, permutations
from functools import reduce, lru_cache
from collections import Counter
from math import gcd
import numpy as np

start=time.monotonic()
n=7
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using K=array<int,33>;
struct Hash{size_t operator()(const K&x)const{uint64_t t=47;for(int a:x)t=(t^unsigned(a))*1099511628211ULL;return t;}};
struct V{K x{};vector<int> h;int deg=0;uint64_t mask=0;};
vector<V>B;
int dot(const K&a,const K&b){long long z=0;for(int j=0;j<33;j++)z+=1LL*a[j]*b[j];assert(abs(z)<100000000);return int(z);}
void mask(V&v){v.mask=0;for(size_t j=0;j<v.h.size()&&j<64;j++)if(v.h[j])v.mask|=1ULL<<j;}
bool le(const V&a,const V&b,int s){
    if(a.deg>b.deg||(a.mask&~b.mask)||s*a.h.back()>s*b.h.back())return false;
    for(size_t j=0;j+1<a.h.size();j++)if(a.h[j]>b.h[j])return false;
    return true;
}
void cut(const K&r){
    vector<int> p,m,e;
    auto reg=[&](int i){int z=B[i].h.back();(z>0?p:z<0?m:e).push_back(i);};
    for(size_t i=0;i<B.size();i++){B[i].h.push_back(dot(B[i].x,r));mask(B[i]);reg(i);}
    unordered_set<K,Hash> seen;
    auto reduc=[&](const V&v,const vector<int>&ids,int s){for(int i:ids)if(le(B[i],v,s))return true;return false;};
    for(size_t i=0;i<B.size();i++){
        int a=B[i].h.back();if(!a)continue;
        size_t lim=a>0?m.size():p.size();
        for(size_t k=0;k<lim;k++){
            int j=a>0?m[k]:p[k];if(size_t(j)>=i)break;
            V z;z.deg=B[i].deg+B[j].deg;assert(z.deg<100000);
            for(int t=0;t<33;t++)z.x[t]=B[i].x[t]+B[j].x[t];
            if(seen.size()>150000)seen.clear();if(!seen.insert(z.x).second)continue;
            z.h.resize(B[i].h.size());
            for(size_t t=0;t<z.h.size();t++)z.h[t]=B[i].h[t]+B[j].h[t];
            int b=z.h.back(),s=b<0?-1:1;mask(z);
            if(reduc(z,e,s)||(b&&reduc(z,b>0?p:m,s)))continue;
            B.push_back(std::move(z));reg(B.size()-1);
        }
    }
    vector<int> ids=e;ids.insert(ids.end(),p.begin(),p.end());
    sort(ids.begin(),ids.end(),[](int a,int b){return B[a].deg<B[b].deg;});
    vector<V> out;
    for(int i:ids){bool found=false;for(auto&u:out)if(le(u,B[i],1)){found=true;break;}
        if(!found)out.push_back(std::move(B[i]));}
    B.swap(out);
}
int main(){
    int m;cin>>m;vector<K>A(m);for(auto&r:A)for(int&i:r)cin>>i;
    for(int i=0;i<33;i++){V u;u.x[i]=1;u.deg=1;u.h.assign(u.x.begin(),u.x.end());mask(u);B.push_back(std::move(u));}
    while(!A.empty()){
        long long lo=LLONG_MAX;size_t q=0;
        for(size_t j=0;j<A.size();j++){long long p=0,m=0;for(auto&u:B){int v=dot(u.x,A[j]);p+=v>0;m+=v<0;}
            if(p*m<lo){q=j;lo=p*m;}}
        cut(A[q]);A.erase(A.begin()+q);
    }
    for(auto&u:B){for(int i:u.x)cout<<i<<' ';cout<<'\n';}
}
'''
N=33
eye=np.eye(N,dtype=np.int64); zero=np.zeros(N,dtype=np.int64)
L=list(eye[:6])
inds=[(i,j) for i in range(n) for j in range(i+1) if (i,j)!=(6,6)]
index={ij:k for k,ij in enumerate(inds,6)}
def v(i,j): return eye[index[i,j]] if (i,j) in index else zero
def sm(a): return sum(a,zero)
la=[sm(L[i:]) for i in range(n)]
mu=[sm(v(i,j) for i in range(n)) for j in range(n)]
nu=[la[i]+sm(v(i,j) for j in range(n)) for i in range(n)]
G=np.array(L+[mu[i]-mu[i+1] for i in range(6)]+[nu[i]-nu[i+1] for i in reversed(range(6))])
q=[]
for i in range(1,n):
    for j in range(i+1): q.append(L[i-1]+sm(v(i-1,a) for a in range(j))-sm(v(i,a) for a in range(j+1)))
    for j in range(1,i+1): q.append(sm(v(a,j-1) for a in range(i))-sm(v(a,j) for a in range(i+1)))
cuts=list(dict.fromkeys(tuple(map(int,r)) for r in q if r.min()<0))
Q=np.array(list(eye)+cuts)
with tempfile.TemporaryDirectory() as tmp:
    src=Path(tmp)/"h.cpp"; exe=Path(tmp)/"h"; src.write_text(cpp)
    cc=shutil.which("g++") or shutil.which("clang++"); assert cc
    subprocess.run([cc,"-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    data=str(len(cuts))+'\n'+'\n'.join(' '.join(map(str,row)) for row in cuts)+'\n'
    run=subprocess.run([str(exe)],input=data,text=True,capture_output=True,timeout=80,check=True)
H=np.array([list(map(int,l.split())) for l in run.stdout.splitlines()],dtype=np.int64)
Y=H@G.T
R=Q@H.T
assert R.min()==0 and Y.min()==0 and all(H.sum(axis=1)>0)
def bits(row): return int.from_bytes(np.packbits(row,bitorder='little').tobytes(),'little')
def which(b):
    while b:
        j=b&-b; yield j.bit_length()-1; b-=j
@lru_cache(None)
def LR(la,mu,nu):
    m=len(la)
    if sum(la)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(la,nu)): return 0
    @lru_cache(None)
    def row(i,u,prev):
        if i==m: return int(u==mu)
        w=nu[i]-la[i]; gap=la[i-1]-la[i] if i else w; cnt=[0]*m
        def letters(j,left,upper):
            if j>i:
                return 0 if left else row(i+1,tuple(a+b for a,b in zip(u,cnt)),tuple(cnt))
            hi=min(left,mu[j]-u[j],upper-(w-left))
            if j: hi=min(hi,u[j-1]-u[j])
            lo=left if j==i else 0
            if i==m-1: lo=max(lo,mu[j]-u[j])
            ans=0
            for cnt[j] in range(lo,hi+1):
                ans+=letters(j+1,left-cnt[j],upper+prev[j])
            cnt[j]=0
            return ans
        return letters(0,w,gap)
    return row(0,(0,)*m,(0,)*m)

def rebuild(x):
    a,b,c=[tuple(sum(x[6*j+i:6*j+6]) for i in range(n)) for j in range(3)]
    t,r=divmod(sum(a+b+c),n); assert not r
    return a,b,tuple(t-z for z in reversed(c))
B=[]
for x in sorted(set(map(tuple,Y.tolist())),key=lambda x:(sum(x),x)):
    for b in B:
        y=tuple(z-v for z,v in zip(x,b))
        if min(y)>=0 and LR(*rebuild(y))>0: break
    else: B.append(x)
bs=set(B); codes=[]
for x in B:
    a=[x[j*6:(j+1)*6] for j in range(3)]
    orb={sum(z,()) for v in (a,[s[::-1] for s in a]) for z in permutations(v)}
    assert orb<=bs
    if x==min(orb):
        assert max(x)<10
        codes.append('/'.join(''.join(map(str,s)) for s in a))
print("rank 7 hive atoms",len(H),"distinct projections",len(set(map(tuple,Y.tolist()))),
      "boundary atoms",len(B),"orbit codes",codes,flush=True)

horn=[]
for r in range(1,n):
    ss=list(ch(range(n),r))
    ps={t:tuple(a-i for i,a in reversed(list(enumerate(t)))) for t in ss}
    for a in ss:
        for b in ss:
            for c in ss:
                if LR(ps[a],ps[b],ps[c])==1:
                    horn.append(tuple(n*sum(i<h for i in s)-r*h
                                      for s in (a,b,tuple(n-1-i for i in c)) for h in range(1,n)))
hv=np.array(horn,dtype=np.int64)@Y.T
assert hv.min()==0
hz=list({bits(row>0) for row in hv})
del hv
rz=[bits(row>0) for row in R]
gz=[bits(row>0) for row in Y.T]
def prim(v):
    g=reduce(gcd,v,0) or 1
    return tuple(a//g for a in v)
def rank(rr):
    piv={}
    for v in rr:
        for i in range(len(v)):
            if not v[i]: continue
            if i not in piv:
                piv[i]=v; break
            u=piv[i]; g=gcd(u[i],v[i]); s,t=u[i]//g,v[i]//g
            v=prim(tuple(s*a-t*b for a,b in zip(v,u)))
    return len(piv)
kernelrows=[tuple(int(r[index[i,j]]-r[index[i,0]]-r[index[6,j]]+r[index[6,0]])
                  for i in range(1,6) for j in range(1,i+1)) for r in Q]

P=C.c_void_p; I=C.c_int; lib=C.CDLL(U.find_library("isl"))
def bind(n,r,*args):
    f=getattr(lib,"isl_"+n); f.restype=r; f.argtypes=list(args); return f
ctx=bind("ctx_alloc",P)()
br=bind("basic_set_read_from_str",P,P,C.c_char_p); sample=bind("basic_set_sample_point",P,P)
void=bind("point_is_void",I,P); pc=bind("point_get_coordinate_val",P,P,I,I)
vn=bind("val_get_num_si",C.c_long,P); vf=bind("val_free",P,P); pf=bind("point_free",P,P)
names=','.join('x%d'%i for i in range(N))
forms=['('+'+'.join('%d*x%d'%(a,i) for i,a in enumerate(r) if a)+')' for r in Q]
def solve(E,fac,am):
    # Because the face atoms generate all integral hives there, their facet
    # height gcd is the positive lattice step. A common height-one point
    # therefore generates the entire relative-interior module.
    ix=list(which(am)); cs=[forms[j]+'=0' for j in E]; eq=[]
    for j in fac:
        g=int(np.gcd.reduce(R[j,ix])); assert g>0
        cs.append(forms[j]+'='+str(g)); eq.append(g)
    b=br(ctx,('{ ['+names+'] : '+' and '.join(cs)+' }').encode()); assert b
    p=sample(b); assert p
    if void(p):
        pf(p); return None
    x=[]
    for j in range(N):
        a=pc(p,3,j); x.append(vn(a)); vf(a)
    pf(p)
    x=np.array(x,dtype=np.int64); w=Q@x
    assert w.min()>=0 and all(w[j]==0 for j in E) and all(w[j]==g for j,g in zip(fac,eq))
    return tuple(tuple(map(int,np.array(z)@x)) for z in (la,mu,nu))

masks=[s for k in range(1,n) for s in ch(range(1,n),k)]
full=(1<<len(H))-1
arm={}
for a in range(3):
    for s in masks:
        b=full
        for h in range(1,n):
            if h not in s: b&=~gz[a*6+h-1]
        arm[a,s]=b
stats=Counter(); h2=Counter(); misses=[]; best=None; nrep=0
for T in cwr(masks,3):
    dual=tuple(sorted((tuple(sorted(n-h for h in s)) for s in T),key=lambda s:(len(s),s)))
    if T>dual: continue
    mult=1+(T!=dual)
    am=arm[0,T[0]]&arm[1,T[1]]&arm[2,T[2]]
    if not am or any(not(am&g) for g in hz): continue
    if any(not(am&gz[j*6+h-1]) for j,s in enumerate(T) for h in s): continue
    E=[j for j,z in enumerate(rz) if not am&z]
    d=15-rank(kernelrows[j] for j in E)
    stats[d]+=mult; nrep+=1
    if d!=2: continue
    # Maximal proper zero supports, equivalently minimal nonempty positive supports.
    pos={am&z:j for j,z in enumerate(rz) if am&z}
    keep=[]
    for z in sorted(pos,key=int.bit_count):
        if not any((w&z)==w for w in keep): keep.append(z)
    abc=solve(E,[pos[z] for z in keep],am)
    if abc is None:
        misses.append(T); continue
    f=LR(*abc); h2[f]+=mult
    if best is None or f<best[0]: best=f,T,abc
    if f<=3:
        print("CANDIDATE interior generator",T,abc,f,
              "F(2)",LR(*(tuple(2*i for i in a) for a in abc)),flush=True)
print("strict Horn face counts, up to permutations",sorted(stats.items()),"representatives",nrep)
print("d=2 completed minimal interior-hive coefficients",sorted(h2.items()),
      "unfinished reps",len(misses),misses[:4],"minimum",best,
      "seconds",round(time.monotonic()-start,1))
```
