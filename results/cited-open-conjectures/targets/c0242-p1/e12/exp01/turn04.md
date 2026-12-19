```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb
import subprocess, time
import numpy as np
from sympy import primerange

# The previous run's temporary files did not persist. This run starts from
# the two verified seeds and includes both join implementations.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;
using V=uint64_t;
struct E {int a,b,c,d; U m,z;};
struct H {int c,d,next; U m,z;};
int g,p,h,q;
int add(int a,int b,int m){int x=a+b;return x<m?x:x-m;}
int sub(int a,int b,int m){int x=a-b;return x<0?x+m:x;}
vector<E> part(const vector<E>&w,int lo,int hi){
    vector<E> v(1,E{});
    for(int k=lo;k<hi;k++){
        size_t n=v.size();v.resize(3*n);U bit=U(1)<<k;
        auto f=w[k];
        for(size_t i=0;i<n;i++){
            auto e=v[i];
            v[n+i]={add(e.a,f.a,p),add(e.b,f.b,p),add(e.c,f.c,q),add(e.d,f.d,q),e.m|bit,e.z|bit};
            v[2*n+i]={sub(e.a,f.a,p),sub(e.b,f.b,p),sub(e.c,f.c,q),sub(e.d,f.d,q),e.m|bit,e.z};
        }
    }
    return v;
}
vector<int> index_by_a(vector<E>&v){
    sort(v.begin(),v.end(),[](auto&x,auto&y){return x.a<y.a;});
    vector<int> off(p+1);
    for(auto&e:v)++off[e.a+1];
    for(int i=1;i<=p;i++)off[i]+=off[i-1];
    return off;
}
vector<V> component(bool X){
    int ta,tb,tc,td;cin>>ta>>tb>>tc>>td;
    vector<E>w(g),f(h);
    for(auto&e:w)cin>>e.a>>e.b>>e.c>>e.d;
    for(auto&e:f)cin>>e.c>>e.d;
    vector<V> reach;
    if(h){
        reach.resize((q*q+63)/64);
        auto u=part(f,0,h/2),v=part(f,h/2,h);
        for(auto&i:u)for(auto&j:v){
            U z=add(i.c,j.c,q)*q+add(i.d,j.d,q);
            reach[z>>6]|=V(1)<<(z&63);
        }
    }
    int t=g/2;
    auto A=part(w,0,t/2),B=part(w,t/2,t),C=part(w,t,t+(g-t)/2),D=part(w,t+(g-t)/2,g);
    auto ob=index_by_a(B),od=index_by_a(D);
    index_by_a(A);index_by_a(C);
    vector<int> head(p);
    vector<H> left;
    vector<V> hits;
    U full=g==32?~U(0):((U(1)<<g)-1);
    // Match the first residue one bucket at a time. Only one bucket's
    // left half and its second-residue chains are resident.
    for(int u=0;u<p;u++){
        fill(head.begin(),head.end(),-1);left.clear();
        for(auto&i:A){
            int a=sub(u,i.a,p);
            for(int j=ob[a];j<ob[a+1];j++){
                auto&e=B[j];int b=add(i.b,e.b,p);
                int ix=left.size();
                left.push_back({add(i.c,e.c,q),add(i.d,e.d,q),head[b],i.m|e.m,i.z|e.z});
                head[b]=ix;
            }
        }
        int v=sub(ta,u,p);
        for(auto&i:C){
            int a=sub(v,i.a,p),b=sub(tb,i.b,p);
            for(int j=od[a];j<od[a+1];j++){
                auto&e=D[j];
                for(int at=head[sub(b,e.b,p)];at>=0;at=left[at].next){
                    auto&l=left[at];
                    if(h){
                        U c=sub(sub(tc,l.c,q),add(i.c,e.c,q),q);
                        U d=sub(sub(td,l.d,q),add(i.d,e.d,q),q);
                        U z=c*q+d;
                        if(!((reach[z>>6]>>(z&63))&1))continue;
                    }
                    U m=l.m|i.m|e.m,z=l.z|i.z|e.z;
                    hits.push_back((V(X?(full^m):m)<<32)|z);
                }
            }
        }
    }
    sort(hits.begin(),hits.end());
    return hits;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    if(!(cin>>g>>p>>h>>q)||g<1||g>32||h<0||h>15)return 2;
    auto Y=component(false),X=component(true);
    if(!cin)return 3;
    size_t i=0,j=0;
    while(i<Y.size()&&j<X.size()){
        U m=Y[i]>>32,v=X[j]>>32;
        if(m<v){++i;continue;}if(v<m){++j;continue;}
        size_t a=i+1,b=j+1;
        while(a<Y.size()&&(Y[a]>>32)==m)++a;
        while(b<X.size()&&(X[b]>>32)==m)++b;
        for(size_t k=i;k<a;k++)for(size_t z=j;z<b;z++)
            cout<<(U(X[z])|U(Y[k]))<<' '<<(U(X[z])|(m^U(Y[k])))<<'\n';
        i=a;j=b;
    }
}
'''

n, N = 8197, 8194
P = list(reversed(list(primerange(4099,8198))))
def stride(m,p):
    return [s for s in range(1<<(m+1))
            if sum((-1)**i*comb(m,i) for i in range(m+1) if s>>i&1)%p==0]
A,B = stride(12,683),stride(7,1171)
assert len(A)==46 and len(B)==16
assert all(f"{m:08b}"==f"{m:08b}"[::-1] for m in B)
pal = sum(1<<k for k in (0,1171,2342,3513))
def feasible(L,R,d):
    if (L^R)&pal: return False
    for a,b in product(range(2),repeat=2):
        def at(k):
            if k<=d: return L>>k&1
            if n-k<=d: return R>>(n-k)&1
            if 4096<=k<=4101: return (a,b)[k&1]
            return None
        if any(at(k)!=(a,b)[k&1] for k in range(4096,4102)): continue
        for h in (0,1):
            v=[at(h+683*i) for i in range(13)]
            mask=sum(1<<i for i,x in enumerate(v) if x is not None)
            want=sum(1<<i for i,x in enumerate(v) if x==1)
            if not any(s&mask==want for s in A): break
        else: return True
    return False

@lru_cache(maxsize=3)
def rows(p):
    d=n-p
    w=[1]
    for k in range(d):
        w.append((-w[-1]*(d-k)*pow(k+1,-1,p))%p)
    return [[v*pow(d-2*k,j,p)%p for k,v in enumerate(w)] for j in range(4)]

landmarks={min(k,n-k) for h in (0,1) for k in range(h,n+1,683)}
landmarks.update((0,1171,2342,3513,4096,4097,4098))
def dot(v,w):
    s=0
    while v:
        b=v&-v
        s+=w[b.bit_length()-1]
        v-=b
    return s
def targets(L,R,W,start,p):
    y=tuple((dot(R,w)-dot(L,w))%p for w in W[0::2])
    x=tuple((-dot(L,w)-dot(R,w)-sum(w[start:]))%p for w in W[1::2])
    return y,x

def half(u,v,p):
    x=np.array([0],np.int32)
    y=x.copy();m=x.copy();z=x.copy()
    for i,(a,b) in enumerate(zip(u,v)):
        x=np.concatenate((x,(x+a)%p,(x-a)%p))
        y=np.concatenate((y,(y+b)%p,(y-b)%p))
        m=np.concatenate((m,m|(1<<i),m|(1<<i)))
        z=np.concatenate((z,z|(1<<i),z))
    return x,y,m,z
def matcher(u,v,p):
    k=len(u)//2
    x,y,m,z=half(u[:k],v[:k],p)
    key=x*p+y
    order=np.argsort(key,kind="stable")
    key,m,z=key[order],m[order],z[order]
    x,y,M,Z=half(u[k:],v[k:],p)
    def lookup(a,b):
        tar=((a-x)%p)*p+((b-y)%p)
        ix=np.searchsorted(key,tar)
        ok=np.flatnonzero(key[np.minimum(ix,len(key)-1)]==tar)
        for j in ok:
            i=ix[j]
            while i<len(key) and key[i]==tar[j]:
                yield int(m[i])|(int(M[j])<<k), int(z[i])|(int(Z[j])<<k)
                i+=1
    return lookup

def small(states,prev,p):
    W=rows(p);d=n-p;start=prev+1;full=(1<<(d-prev))-1
    u=[w[start:] for w in W]
    Y=matcher(u[0],u[2],p);X=matcher(u[1],u[3],p)
    yc={};xc={};out=[]
    check=any(start<=k<=d for k in landmarks)
    for L,R in states:
        sy,sx=targets(L,R,W,start,p)
        if sy not in yc:
            D=defaultdict(list)
            for m,z in Y(*sy): D[full^m].append((z,m^z))
            yc[sy]=D
        if sx not in xc: xc[sx]=list(X(*sx))
        D=yc[sy]
        for m,z in xc[sx]:
            for yl,yr in D.get(m,()):
                l=L|((z|yl)<<start);r=R|((z|yr)<<start)
                if not check or feasible(l,r,d): out.append((l,r))
    return out

def large(exe,states,prev,p,nextp=None):
    W=rows(p); d=n-p;start=prev+1
    h=p-nextp if nextp and p-nextp<=15 else 0
    q=nextp if h else 2
    T=rows(q) if h else None
    out=[]
    for L,R in states:
        cur=targets(L,R,W,start,p)
        fut=targets(L,R,T,start,q) if h else [(0,0)]*2
        lines=[f"{d-prev} {p} {h} {q}"]
        for a,b in ((0,2),(1,3)):
            lines.append(" ".join(map(str,cur[a]+fut[a])))
            for k in range(start,d+1):
                c,e=(T[a][k],T[b][k]) if h else (0,0)
                lines.append(f"{W[a][k]} {W[b][k]} {c} {e}")
            lines.extend(f"{T[a][k]} {T[b][k]}" for k in range(d+1,d+h+1))
        ans=subprocess.run([exe],input="\n".join(lines)+"\n",text=True,
                           capture_output=True,check=True)
        for line in ans.stdout.splitlines():
            x,y=map(int,line.split())
            l=L|(x<<start);r=R|(y<<start)
            if feasible(l,r,d):out.append((l,r))
    return out

def windows(L,R):
    F=[(L>>k)&1 if k<=4098 else (R>>(n-k))&1 for k in range(n+1)]
    def diffs(order,count):
        w=1;v=[0]*count
        for j in range(order+1):
            for h in range(count):
                if F[j+h]:v[h]+=w
            if j<order:w=-w*(order-j)//(j+1)
        return v
    S=diffs(N,4)
    if any(F) and not any(S):
        degree=next(j for j in range(N-1,-1,-1) if diffs(j,1)[0])
        print("COUNTEREXAMPLE support", [i for i,b in enumerate(F) if b],
              "S",S,"degree",degree,flush=True)
    return S

with TemporaryDirectory(prefix="degree8197-") as tmp:
    path=Path(tmp);(path/"join.cpp").write_text(cpp);exe=str(path/"join")
    subprocess.run(["g++","-std=c++17","-O3",str(path/"join.cpp"),"-o",exe],check=True)
    states=[(0,0),(42,42)]
    assert sorted(large(exe,states,6,8179))==sorted(small(states,6,8179))
    # Also check that looking one prime ahead cannot lose a two-prime extension.
    ahead=large(exe,states,6,8179,8171)
    assert sorted(small(ahead,18,8171))==sorted(small(small(states,6,8179),18,8171))
    mark=time.monotonic();peak=0;peakp=None;oldtypes={0,1}
    for i,p in enumerate(P[1:],1):
        p0=P[i-1];g=p0-p;old=len(states)
        if g>=26:
            states=large(exe,states,n-p0,p,P[i+1] if i+1<len(P) else None)
        else:
            states=small(states,n-p0,p)
        assert (0,0) in states
        counts=Counter(L>>1&1 for L,R in states)
        if len(states)>peak:peak,peakp=len(states),p
        if g>=26 or set(counts)!=oldtypes or len(states)>100 or old>100 or p<=4111:
            print("p,depth,gap,in,out-by-t,elapsed",p,n-p,g,old,dict(counts),
                  round(time.monotonic()-mark,1),flush=True)
        oldtypes=set(counts)
        if g>=26 or i%50==0:
            alt=((1<<((n-p+2)//2*2))-1)//3*2 & ((1<<(n-p+1))-1)
            if all(l==r and l in (0,alt) for l,r in states):
                print("restartable checkpoint",p,"canonical t values",sorted(counts),flush=True)
    print("primes",len(P),"peak frontier",peak,"at",peakp,flush=True)
    hist=Counter(L.bit_count()-R.bit_count() for L,R in states)
    print("exact sum(Y) histogram at 4099",dict(hist),flush=True)
    states=[(L,R) for L,R in states if L.bit_count()==R.bit_count()]
    assert len(set(states))==len(states)
    good=0
    for L,R in states:
        S=windows(L,R)
        if not any(S):good+=1
        print("final", "nonconstant" if L or R else "zero",
              "support size",L.bit_count()+R.bit_count(),"exact S",S,flush=True)
    print("normalized survivors with four exact zeros:",good,flush=True)
```
