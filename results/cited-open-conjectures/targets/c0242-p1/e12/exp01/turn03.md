```python
from pathlib import Path
import sys, subprocess, time
work = Path("/tmp/deg8197-x8ovyx3m")
sys.path.insert(0,str(work))
import sieve as s

cpp = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint32_t;
using V=uint64_t;
struct W {int a,b,c,d;};
struct E {int a,b,c,d; U mask,pos;};
int p,q,g,h;
int add(int a,int b,int m){int x=a+b; return x>=m?x-m:x;}
int sub(int a,int b,int m){int x=a-b; return x<0?x+m:x;}
vector<E> part(const vector<W>& w,int lo,int hi){
    vector<E> a(1,E{0,0,0,0,0,0});
    for(int k=lo;k<hi;k++){
        size_t n=a.size(); a.resize(3*n); U bit=U(1)<<k;
        W z=w[k];
        for(size_t i=0;i<n;i++){
            E e=a[i];
            a[n+i]={add(e.a,z.a,p),add(e.b,z.b,p),add(e.c,z.c,q),add(e.d,z.d,q),e.mask|bit,e.pos|bit};
            a[2*n+i]={sub(e.a,z.a,p),sub(e.b,z.b,p),sub(e.c,z.c,q),sub(e.d,z.d,q),e.mask|bit,e.pos};
        }
    }
    return a;
}
vector<V> component(bool isX){
    int ta,tb,tc,td; cin>>ta>>tb>>tc>>td;
    vector<W> w(g),f(h);
    for(auto &z:w) cin>>z.a>>z.b>>z.c>>z.d;
    for(auto &z:f) {z.a=z.b=0;cin>>z.c>>z.d;}
    vector<V> reachable;
    if(h){
        reachable.resize((q*q+63)/64);
        auto l=part(f,0,h/2),r=part(f,h/2,h);
        for(const auto &i:l)for(const auto &j:r){
            U k=add(i.c,j.c,q)*q+add(i.d,j.d,q);
            reachable[k>>6]|=V(1)<<(k&63);
        }
    }
    int t=min(15,g/2);
    auto A=part(w,0,t/2),B=part(w,t/2,t),C=part(w,t,(t+g)/2),D=part(w,(t+g)/2,g);
    vector<U> off((p*p+15)/16+1,0),table(A.size()*B.size());
    auto key=[&](const E&i,const E&j)->U{
        return add(i.a,j.a,p)*p+add(i.b,j.b,p);
    };
    for(const auto&i:A)for(const auto&j:B) ++off[(key(i,j)>>4)+1];
    partial_sum(off.begin(),off.end(),off.begin());
    {
        auto cursor=off; U serial=0;
        for(const auto&i:A)for(const auto&j:B){
            U k=key(i,j);
            table[cursor[k>>4]++]=(serial++<<4)|(k&15);
        }
    }
    vector<V> hits;
    U full=g==32?~U(0):((U(1)<<g)-1);
    for(const auto&i:C){
        int x=sub(ta,i.a,p),y=sub(tb,i.b,p),xx=sub(tc,i.c,q),yy=sub(td,i.d,q);
        for(const auto&j:D){
            U k=sub(x,j.a,p)*p+sub(y,j.b,p), group=k>>4;
            for(U at=off[group],end=off[group+1];at<end;at++){
                U e=table[at]; if((e&15)!=(k&15))continue;
                U id=e>>4;
                const auto&l=A[id/B.size()];const auto&r=B[id%B.size()];
                if(h){
                    U a=sub(sub(xx,j.c,q),add(l.c,r.c,q),q);
                    U b=sub(sub(yy,j.d,q),add(l.d,r.d,q),q);
                    U z=a*q+b;
                    if(!((reachable[z>>6]>>(z&63))&1))continue;
                }
                U m=i.mask|j.mask|l.mask|r.mask;
                U z=i.pos|j.pos|l.pos|r.pos;
                hits.push_back((V(isX?(full^m):m)<<32)|z);
            }
        }
    }
    sort(hits.begin(),hits.end());
    return hits;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    if(!(cin>>g>>p>>h>>q)||g>32||g<1||h>15)return 2;
    auto Y=component(false), X=component(true);
    if(!cin)return 3;
    size_t i=0,j=0;
    while(i<Y.size()&&j<X.size()){
        U m=Y[i]>>32, v=X[j]>>32;
        if(m<v){++i;continue;} if(v<m){++j;continue;}
        size_t a=i+1,b=j+1;
        while(a<Y.size()&&(Y[a]>>32)==m)++a;
        while(b<X.size()&&(X[b]>>32)==m)++b;
        for(size_t k=i;k<a;k++)for(size_t z=j;z<b;z++){
            U yp=U(Y[k]),xp=U(X[z]);
            cout<<(xp|yp)<<' '<<(xp|(m^yp))<<'\n';
        }
        i=a;j=b;
    }
}
'''
(work/"join.cpp").write_text(cpp)
subprocess.run(["g++","-std=c++17","-O3",str(work/"join.cpp"),"-o",str(work/"join")],check=True)
driver = r'''
from pathlib import Path
import subprocess,time
import sieve as s
work=Path(__file__).parent
def large(states,prev,p,q=None):
    start=prev+1
    d=s.n-p
    g=d-prev
    W=s.rows(p)
    h=p-q if q is not None and 1<=p-q<=15 else 0
    q=q if h else 2
    T=s.rows(q) if h else [[0]*(d+1) for _ in range(4)]
    def target(L,R,w,j,mod):
        a,b=s.dot(L,w),s.dot(R,w)
        return ((b-a) if j%2==0 else (-a-b-sum(w[start:])))%mod
    out=[]
    for L,R in states:
        inp=[f"{g} {p} {h} {q}"]
        for a,b in [(0,2),(1,3)]:
            inp.append(" ".join(str(target(L,R,w[j],j,mod))
                           for w,mod in ((W,p),(T,q)) for j in (a,b)))
            inp.extend(f"{W[a][k]} {W[b][k]} {T[a][k]} {T[b][k]}" for k in range(start,d+1))
            inp.extend(f"{T[a][k]} {T[b][k]}" for k in range(d+1,d+h+1))
        ans=subprocess.run([str(work/"join")],input="\n".join(inp)+"\n",
                           text=True,capture_output=True,check=True)
        for line in ans.stdout.splitlines():
            x,y=map(int,line.split())
            l,r=L|(x<<start),R|(y<<start)
            if s.feasible(l,r,d): out.append((l,r))
    return out

def advance(stop,seconds=210):
    p0,states=s.load(work/"frontier.pkl")
    mark=time.monotonic()
    P=s.primes
    for i in range(P.index(p0)+1,len(P)):
        p=P[i];g=p0-p
        if p<stop or time.monotonic()-mark>seconds:break
        q=P[i+1] if i+1<len(P) else None
        tic=time.monotonic()
        if g>=26: new=large(states,s.n-p0,p,q)
        else: new=s.extend(states,s.n-p0,p)
        if g>=24 or (len(new)!=len(states) and (len(new)>2 or len(states)>2)) or p==stop:
            print("prime,gap,old,new,t counts,sec",p,g,len(states),len(new),
                  dict(s.Counter(l>>1&1 for l,r in new)),round(time.monotonic()-tic,2),flush=True)
        states=new;p0=p
        s.save(work/"frontier.pkl",states,p0)
    print("checkpoint",p0,"depth",s.n-p0,"states",len(states),
          "elapsed",round(time.monotonic()-mark,2),flush=True)
'''
(work/"driver.py").write_text(driver)
import driver
seed=[s.tail(t) for t in (0,1)]
assert sorted(driver.large(seed,6,8179))==sorted(s.extend(seed,6,8179))
p0,old=s.load(work/"frontier.pkl")
print("independent join matches all 64 first extensions; resuming at",p0,flush=True)
driver.advance(6800)
```
