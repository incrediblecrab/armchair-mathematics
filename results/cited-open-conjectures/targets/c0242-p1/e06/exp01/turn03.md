```python
import itertools
import math
import shutil
import subprocess
import tempfile
from pathlib import Path
from sympy import primerange

n = 8200
# Resume the completed all-zero H frontier, not the unfinished group at 5591.
start = 2562
ps = [int(p) for p in reversed(list(primerange(4101, n))) if n-p+1 > start]
print("Resume:", start, "forced zero pairs; next primes", ps[:5], flush=True)

src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <memory>
#include <vector>
using namespace std;
using U=uint32_t;
using N=uint64_t;
struct Seg {int k; U code;};
using Path=vector<Seg>;
constexpr int n=8200;
auto begin_time=chrono::steady_clock::now();
double secs(){return chrono::duration<double>(chrono::steady_clock::now()-begin_time).count();}
inline U add(U a,U b,int p){
    int x=int(a&65535)+int(b&65535), y=int(a>>16)+int(b>>16);
    return U(x-(x>=p?p:0))|(U(y-(y>=p?p:0))<<16);
}
inline U sub(U a,U b,int p){
    int x=int(a&65535)-int(b&65535), y=int(a>>16)-int(b>>16);
    return U(x+(x<0?p:0))|(U(y+(y<0?p:0))<<16);
}
struct Plan{int p,old,L; double q;};
struct Stage{
    int p,old,L,R,base,shift; bool direct;
    vector<U> w,key,rl,rh;
    vector<int> head,link;
    vector<array<U,243>> tab;
    N hits=0,queries=0;
    vector<U> sums(int first,int len){
        int sz=1; for(int j=0;j<len;j++)sz*=3;
        vector<U> a(sz);
        for(int j=0,m=1;j<len;j++,m*=3){
            U x=w[first+j],y=add(x,x,p);
            for(int i=0;i<m;i++){
                a[i+m]=add(a[i],x,p); a[i+2*m]=add(a[i],y,p);
            }
        }
        return a;
    }
    inline U bucket(U a)const{
        return direct?(a>>16)*p+(a&65535):(a*U(2654435761u))>>shift;
    }
    Stage(Plan s,int first):p(s.p),old(s.old),L(s.L),R(n-p+1-old-L),base(first),
        direct(L==15 || (L>=13 && s.q>12000000)){
        int t=n-p,b=1; w.resize(t+1);
        vector<int> inv(t+1); inv[1]=1;
        for(int i=2;i<=t;i++)inv[i]=p-int(int64_t(p/i)*inv[p%i]%p);
        for(int k=0;k<=t;k++){
            int d=t-2*k;
            w[k]=U(b)|(U(int64_t(b)*(d*d%p)%p)<<16);
            if(k<t)b=p-int(int64_t(b)*(t-k)%p*inv[k+1]%p);
        }
        tab.resize(old-base);
        for(int k=base;k<old;k++){
            auto &a=tab[k-base]; a[0]=0;
            for(int j=0,m=1;j<5;j++,m*=3){
                U x=k+j<old?w[k+j]:0;
                for(int i=0;i<m;i++){
                    a[i+m]=add(a[i],x,p); a[i+2*m]=add(a[i+m],x,p);
                }
            }
        }
        int sz=1; for(int j=0;j<L;j++)sz*=3;
        int bits=1; while((1u<<bits)<U(sz))bits++;
        shift=32-bits;
        head.assign(direct?p*p:int(1u<<bits),-1); link.resize(sz);
        if(direct){
            auto a=sums(old,L/2), b=sums(old+L/2,L-L/2);
            int i=0;
            for(U y:b)for(U x:a){
                U h=bucket(add(x,y,p)); link[i]=head[h];head[h]=i++;
            }
        }else{
            key=sums(old,L);
            for(int i=0;i<sz;i++){U h=bucket(key[i]);link[i]=head[h];head[h]=i;}
        }
        int lo=min(8,R);
        rl=sums(old+L,lo);rh=sums(old+L+lo,R-lo);
    }
    U target(const Path& path)const{
        U v=0;
        for(auto s:path){
            int k=s.k-base;
            for(U c=s.code;c;c/=243,k+=5)v=add(v,tab[k][c%243],p);
        }
        return sub(0,v,p);
    }
};
vector<unique_ptr<Stage>> stages;
vector<Path> out;
bool over=false;
void walk(size_t depth,Path& path){
    if(depth==stages.size()){
        if(out.size()==50000){over=true;return;}
        out.push_back(path);return;
    }
    auto &s=*stages[depth];
    size_t orig=path.size(); U z=s.target(path);
    s.queries+=s.rh.size()*s.rl.size();
    for(U h=0;h<s.rh.size();h++){
        U partial=sub(z,s.rh[h],s.p);
        for(U j=0;j<s.rl.size();j++){
            U need=sub(partial,s.rl[j],s.p);
            for(int i=s.head[s.bucket(need)];i!=-1;i=s.link[i]){
                if(!s.direct && s.key[i]!=need)continue;
                ++s.hits;
                U r=U(h*s.rl.size()+j);
                if(i)path.push_back({s.old,U(i)});
                if(r)path.push_back({s.old+s.L,r});
                walk(depth+1,path);path.resize(orig);
                if(over)return;
            }
        }
    }
}
int main(){
    int base;cin>>base;int old=base,x;
    vector<int> ps;while(cin>>x)ps.push_back(x);
    vector<Path> paths(1);
    N peak=1;int peakp=0;
    for(size_t at=0;at<ps.size();){
        vector<Plan> group;
        int len=old;double parents=paths.size();
        do{
            int p=ps[at+group.size()],g=n-p+1-len;
            int cap=g>=32?15:14;
            int L=min({cap,g,max(0,int(lround((g+log(parents)/log(3.))/2)))});
            double q=parents*pow(3.,g-L);
            double randhits=parents*pow(3.,g)/(double(p)*p);
            group.push_back({p,len,L,q});len=n-p+1;parents=1+randhits;
            if(randhits<8)break;
        }while(at+group.size()<ps.size());
        stages.clear();
        for(auto s:group)stages.emplace_back(new Stage(s,base));
        out.clear();
        for(auto &path:paths){walk(0,path);if(over)break;}
        if(over){cout<<"INCOMPLETE storage at "<<ps[at]<<" forced zero length "<<base<<endl;return 0;}
        paths.swap(out);old=len;at+=group.size();
        if(paths.empty()){cerr<<"lost zero word"<<endl;return 2;}
        if(paths.size()==1 && paths[0].empty())base=old;
        bool loggroup=group[0].p>=5591 || group.back().p<4160;
        for(auto &s:stages){
            loggroup|=s->hits>=500 || s->queries>=2000000;
            if(s->hits>peak){peak=s->hits;peakp=s->p;}
        }
        if(loggroup){
            cout<<"prime:hits/queries";
            for(auto &s:stages)cout<<" "<<s->p<<":"<<s->hits<<"/"<<s->queries;
            cout<<" forced-zero-length="<<base<<" sec="<<int(secs())<<endl;
        }
        if(secs()>235 && at<ps.size()){
            cout<<"INCOMPLETE time; next prime "<<ps[at]<<" forced zero length "<<base<<endl;return 0;
        }
    }
    cout<<"FINAL "<<old<<" "<<paths.size()<<" peak "<<peak<<" at "<<peakp<<endl;
    for(auto &path:paths){
        cout<<"H";
        for(auto s:path)cout<<" "<<s.k<<":"<<s.code;
        cout<<endl;
    }
}
"""
with tempfile.TemporaryDirectory() as d:
    cpp, exe = Path(d)/"h.cpp", Path(d)/"h"
    cpp.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(cpp), "-o", str(exe)], check=True)
    try:
        log = subprocess.run([str(exe)], input=" ".join(map(str,[start]+ps)),
                             text=True, capture_output=True, timeout=274, check=True).stdout
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b"").decode(), "INCOMPLETE timeout")
        raise SystemExit
lines = log.splitlines()
for line in lines:
    if line.split()[:1] != ["H"]:
        print(line)
finals = [x for x in lines if x.startswith("FINAL ")]
if not finals:
    raise SystemExit
_, length, count, *_ = finals[0].split()
length, count = int(length), int(count)
rows = [x.split()[1:] for x in lines if x.split()[:1]==["H"]]
assert len(rows)==count

def signed_binomials(m):
    a = [1]
    for k in range(m):
        a.append(-a[-1]*(m-k)//(k+1))
    return a

c = signed_binomials(n)
a = [(c[k], c[k]*(n-2*k)**2) for k in range(4100)]
win = signed_binomials(n-3)
free = list(range(length,4099))
# H[4099]=H[0]=0. Store every exact center extension with its two even moments.
center = {}
for tail in itertools.product(range(3), repeat=len(free)):
    key = tuple(sum(h*a[k][i] for k,h in zip(free,tail)) for i in (0,1))
    center.setdefault(key, []).append(tail)
print("Free pairs:", free, "center trit words per prefix:", 3**len(free),
      "distinct exact even-moment pairs:", len(center))

def odd_survivors(single):
    words = [()]
    j = 0
    for p in ps:
        t = n-p
        end = j
        while end<len(single) and single[end]<=t:
            end += 1
        if not end:
            continue
        def weight(k):
            b = c[k] % p
            x = (n-2*k) % p
            return b*x%p, b*pow(x,3,p)%p
        w = [weight(k) for k in single[:end]]
        mid = j+(end-j)//2
        def signed_options(W):
            for signs in itertools.product((-1,1), repeat=len(W)):
                yield signs, tuple(sum(v*u[i] for v,u in zip(signs,W))%p for i in (0,1))
        left = {}
        for s, key in signed_options(w[j:mid]):
            left.setdefault(key,[]).append(s)
        right = list(signed_options(w[mid:end]))
        new = []
        for word in words:
            z = tuple(-sum(v*u[i] for v,u in zip(word,w[:j]))%p for i in (0,1))
            for s, (u,v) in right:
                for l in left.get(((z[0]-u)%p,(z[1]-v)%p), ()):
                    new.append(word+l+s)
        words, j = new, end
        if not words:
            return
    for word in words:
        for rest in itertools.product((-1,1), repeat=len(single)-j):
            yield word+rest

even_count = odd_count = exact_count = 0
for row in rows:
    H = [0]*4100
    for seg in row:
        k,v = map(int,seg.split(":"))
        while v:
            H[k] = v%3
            k,v = k+1,v//3
    assert H[:3]==[0,0,0] and H[4099]==0
    target = tuple(-sum(H[k]*a[k][i] for k in range(length)) for i in (0,1))
    for tail in center.get(target, ()):
        for k,h in zip(free,tail):
            H[k]=h
        even_count += 1
        single = [k for k,h in enumerate(H) if h==1]
        both = [i for k,h in enumerate(H) if h==2 for i in (k,n-k)]
        for D in odd_survivors(single):
            odd_count += 1
            support = sorted(both+[k if d==1 else n-k for k,d in zip(single,D)])
            S = tuple(sum(win[k-h] for k in support if 0<=k-h<=n-3) for h in range(4))
            if S==(0,0,0,0):
                exact_count += 1
                print("Verified support:", support, "integer windows:", S)
                if support:
                    for m in range(n-4,-1,-1):
                        coef = signed_binomials(m)
                        lead = (-1)**m*sum(coef[k] for k in support if k<=m)
                        if lead:
                            print("COUNTEREXAMPLE degree", m, "deficit", n-m,
                                  "forward difference at zero", lead)
                            break
print("COMPLETE: exact even H, modular odd orientations with center, four-window passes:",
      even_count, odd_count, exact_count)
```
