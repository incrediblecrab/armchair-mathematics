```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, subprocess

seeds = {
    4: ((0,2),(0,3),(0,4),(4,7),(5,7)),
    8: ((0,2),(0,3),(3,5),(3,7),(5,7)),
}
bd = {(i,i+1) for i in range(7)} | {(0,7)}
diags = sorted(set(combinations(range(8),2))-bd)
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b
def mul(A,B):
    C=Counter()
    for a,c in A.items():
        for b,d in B.items(): C[tuple(x+y for x,y in zip(a,b))]+=c*d
    return C
def seedinput(T):
    Z=(0,)*6
    E=[tuple(int(i==j) for i in range(6)) for j in range(6)]
    @lru_cache(None)
    def p(e):
        if e in T: return Counter({E[T.index(e)]:1})
        if e in bd: return Counter({E[5] if e==(0,7) else Z:1})
        f=next(d for d in T if cross(e,d)); j=T.index(f)
        a,b,c,d=sorted(e+f)
        S=mul(p((a,b)),p((c,d)))+mul(p((a,d)),p((b,c)))
        return Counter({u[:j]+(u[j]-1,)+u[j+1:]:v for u,v in S.items()})
    for a,b,c,d in combinations(range(8),4):
        assert mul(p((a,c)),p((b,d)))==mul(p((a,b)),p((c,d)))+mul(p((a,d)),p((b,c)))
    lines=[list(sum((tuple(e) for e in T),()))]
    for e in diags:
        if e not in T:
            A=p(e); lines.append([*e,len(A)])
            lines.extend([*u,c] for u,c in A.items())
    return "\n".join(" ".join(map(str,row)) for row in lines)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using I=long long; using W=__int128_t; using A=array<I,9>;
struct N{int k,lo=9,hi=-1; A c{};};
struct P{vector<N> a;unordered_map<int,int> idx;};
struct F{int dx,s; I c;};
int T[5][2],f[15][2],w[5],ds[8],cm[15];
vector<F> vars[15]; map<vector<I>,int> uniq;
I nprod=0, nt=0, nr=0;
bool cross(int a,int b,int c,int d){return(a<c&&c<b&&b<d)||(c<a&&a<d&&d<b);}
P mul(const P& p,int v){
    P r; r.idx.reserve(2*p.a.size()+8);r.a.reserve(2*p.a.size()+8);
    for(const N& n:p.a)for(auto t:vars[v]){
        int k=n.k+t.dx;auto e=r.idx.emplace(k,(int)r.a.size());
        if(e.second)r.a.push_back(N{k});
        N& z=r.a[e.first->second];
        z.lo=min(z.lo,n.lo+t.s);z.hi=max(z.hi,n.hi+t.s);assert(z.hi<=8);
        for(int i=n.lo;i<=n.hi;i++)z.c[i+t.s]+=n.c[i]*t.c;
    }
    return r;
}
void check(const P& p,int dep){
    ++nprod;
    for(int j=0;j<5;j++)if((T[j][0]+T[j][1])%2){
        for(const N& c:p.a){
            auto a=p.idx.find(c.k-w[j]),z=p.idx.find(c.k+w[j]);
            if(a==p.idx.end()||z==p.idx.end())continue;
            const N& l=p.a[a->second];const N& r=p.a[z->second];
            for(int b:{0,(T[j][1]%2?1:-1)}){
                ++nt;
                int lo=min({l.lo-b,c.lo,r.lo+b}),hi=max({l.hi-b,c.hi,r.hi+b}),m=hi-lo;
                assert(m<=8);A L{},C{},R{};
                for(int i=l.lo;i<=l.hi;i++)L[i-b-lo]=l.c[i];
                for(int i=c.lo;i<=c.hi;i++)C[i-lo]=c.c[i];
                for(int i=r.lo;i<=r.hi;i++)R[i+b-lo]=r.c[i];
                bool ok=true;
                for(int t=0;t<=2*m&&ok;t++){
                    W s=0;
                    for(int i=t/2,h=t-i;i>=0&&h<=m;i--,h++){
                        s+=(W)C[i]*C[h]-(W)L[i]*R[h];
                        if(i!=h)s+=(W)C[i]*C[h]-(W)L[h]*R[i];
                        if(s<0){ok=false;break;}
                    }
                }
                if(ok)continue;
                ++nr; vector<I> key;
                for(const A* row:{&L,&C,&R})key.insert(key.end(),row->begin(),row->begin()+m+1);
                I g=0;for(I x:key)g=gcd(g,x);for(I& x:key)x/=g;
                if(!uniq.emplace(key,1).second)continue;
                for(I x:key)cout<<x<<" ";cout<<"|";
                cout<<" "<<j<<" "<<b<<" "<<lo<<" "<<g;
                for(int i=0;i<5;i++)cout<<" "<<((c.k>>(6*i)&63)-24);
                for(int i=0;i<dep;i++)cout<<" "<<10*f[ds[i]][0]+f[ds[i]][1];
                cout<<"\n";
            }
        }
    }
}
void rec(const P& p,int mask,int dep){
    for(int v=0;v<15;v++)if(mask&(1<<v)){
        ds[dep]=v;P r=mul(p,v);check(r,dep+1);
        if(dep<7)rec(r,mask&cm[v]&~((1<<v)-1),dep+1);
    }
}
int main(){
    for(int j=0;j<5;j++){cin>>T[j][0]>>T[j][1];w[j]=1<<(6*j);}
    for(int v=0;v<15;v++){
        int n;cin>>f[v][0]>>f[v][1]>>n;I mass=0;
        while(n--){int dx=0,x,s;I c;
            for(int j=0;j<5;j++){cin>>x;assert(-2<=x&&x<=2);dx+=x*w[j];}
            cin>>s>>c;assert(cin&&0<=s&&s<=1&&c>0);mass+=c;vars[v].push_back({dx,s,c});
        }
        assert(mass<=32);
    }
    for(int v=0;v<15;v++)for(int u=0;u<15;u++)
        if(!cross(f[v][0],f[v][1],f[u][0],f[u][1]))cm[v]|=1<<u;
    int o=0;for(int x:w)o+=24*x; P p;
    p.a.push_back(N{o,0,0});p.a[0].c[0]=1;p.idx[o]=0;rec(p,(1<<15)-1,0);
    cerr<<nprod<<" "<<nt<<" "<<nr<<" "<<uniq.size()<<endl;
}
'''

profiles={}
with TemporaryDirectory(prefix="glue_cert_") as tmp:
    path=Path(tmp);(path/"r.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(path/"r.cpp"),"-o",str(path/"r")],check=True)
    for sid,T in seeds.items():
        run=subprocess.run([str(path/"r")],input=seedinput(T),capture_output=True,text=True,check=True)
        counts=tuple(map(int,run.stderr.split()))
        assert counts=={4:(21092,18168744,286,272),8:(18320,5571884,42,42)}[sid]
        print("regenerated",sid,counts,flush=True)
        for line in run.stdout.splitlines():
            key,info=line.split("|")
            profiles.setdefault(tuple(map(int,key.split())),(sid,*map(int,info.split())))
print("distinct primitive triples across seeds",len(profiles),"digest",hashlib.sha256(repr(sorted(profiles)).encode()).hexdigest())

@lru_cache(None)
def ff(a,m):
    r=[1]
    for i in range(m):r.append(r[-1]*(a-i))
    return r
def diffs(data):
    v=list(data); out=[]
    while v:
        out.append(v[0]);v=[y-x for x,y in zip(v,v[1:])]
    return out

class Failure(Exception): pass
stats=Counter()
forms=Counter()
unresolved=[]
examples={}
def certify(key,info):
    h=len(key)//3; m=h-1; n=2*m
    L,C,R=[key[i*h:(i+1)*h] for i in range(3)]
    def raw(D,K):
        B=[comb(D,K-i) if 0<=K-i<=D else 0 for i in range(h)]
        return tuple(sum(a*b for a,b in zip(row,B)) for row in (L,C,R))
    @lru_cache(None)
    def val(u,v):
        assert min(u,v)>=0 and u+v>=m
        w=[a*b for a,b in zip(ff(u,m),reversed(ff(v,m)))]
        l,c,r=(sum(a*b for a,b in zip(row,w)) for row in (L,C,R))
        z=c*c-l*r
        if z<0:
            D=u+v-m;K=u;l,c,r=raw(D,K);assert c*c<l*r
            raise Failure((info,D,K,l,c,r,key))
        return z
    def ray(u,v,dx,dy):
        # Certify a univariate lattice ray by finite differences after an exact finite prefix.
        shift=0
        for jump in (0,1,3,8,24,64,200):
            for i in range(shift,jump): val(u+i*dx,v+i*dy)
            shift=jump
            a=diffs(val(u+(shift+i)*dx,v+(shift+i)*dy) for i in range(n+1))
            if min(a)>=0:
                stats["certified rays"]+=1
                stats["max ray shift"]=max(stats["max ray shift"],shift)
                return True
        return False
    def cone(u,v,a,b):
        # Newton coefficients for Q(u+i*a_x+j*b_x, v+i*a_y+j*b_y).
        aa=[diffs(val(u+i*a[0]+j*b[0],v+i*a[1]+j*b[1]) for j in range(n+1)) for i in range(n+1)]
        return all(min(diffs(col))>=0 for col in zip(*aa))
    for u in range(m):
        for v in range(m-u,m):val(u,v);stats["finite corner points"]+=1
        if not ray(u,m,0,1) or not ray(m,u,1,0): return "unresolved basic strip"
    A=(1,0); B=(0,1)
    if cone(m,m,A,B):return "one quadrant"
    def cover(a,b,depth):
        assert a[0]*b[1]-a[1]*b[0]==1
        if cone(m,m,a,b):return [(a,b,0)]
        # Peel off finite-width strips in lattice coordinates of this cone.
        for shift in (1,4,12):
            u=m+shift*(a[0]+b[0]);v=m+shift*(a[1]+b[1])
            if not cone(u,v,a,b):continue
            for k in range(shift):
                if not ray(m+k*a[0],m+k*a[1],*b):break
                if not ray(m+k*b[0],m+k*b[1],*a):break
            else:return [(a,b,shift)]
        if depth==5:return None
        c=(a[0]+b[0],a[1]+b[1])
        left=cover(a,c,depth+1)
        if left is None:return None
        right=cover(c,b,depth+1)
        return None if right is None else left+right
    leaves=cover(A,B,0)
    if leaves is None:return "unresolved cone"
    stats["max cone leaves"]=max(stats["max cone leaves"],len(leaves))
    stats["max cone shift"]=max(stats["max cone shift"],max(s for a,b,s in leaves))
    return "cones " + str(tuple(leaves))

try:
    for key,info in sorted(profiles.items()):
        form=certify(key,info)
        forms[form]+=1
        if form.startswith("unresolved"):unresolved.append((info,key,form))
        examples.setdefault(form,(info,key))
except Failure as e:
    print("NEGATIVE: (witness,D,Krelative,L,C,R,primitive profile triple)",e.args[0],flush=True)
else:
    print("certificate forms",dict(forms),"statistics",dict(stats))
    print("unresolved",len(unresolved))
    for x in unresolved[:4]:print("UNRESOLVED",x)
    for f,x in list(examples.items())[:8]:print("EXAMPLE",f,x)
    old=[
        (8352871,1482057,8149148),(4919760,151550,6036092),(4945456,53338,7287584),
        (6766440,424491,7718366),(4605787,103100,3122920),(8396746,342921,10342124),
        (9334760,713777,10342124),(3996013,133981,5340980),(4557354,198800,5688536),
        (5655660,386482,3122920),(10272774,1750959,10342124),(3257572,50179,0)]
    print("all seeds: sepRows, sepTriples, shearedRows",tuple(map(sum,zip(*old))))
```
