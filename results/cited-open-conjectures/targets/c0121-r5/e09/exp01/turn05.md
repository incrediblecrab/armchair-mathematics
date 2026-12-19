```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import comb, gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

def edge(a,b): return tuple(sorted((a,b)))
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b
def boundary(n): return {edge(i,(i+1)%n) for i in range(n)}
def mul(A,B):
    C=Counter()
    for a,c in A.items():
        for b,d in B.items(): C[tuple(x+y for x,y in zip(a,b))]+=c*d
    return C
def chords(n,T,mark=None,last=True):
    dim=len(T)+(mark is not None)
    E=[tuple(int(i==j) for i in range(dim)) for j in range(dim)]
    Z=(0,)*dim; bd=boundary(n)
    @lru_cache(None)
    def p(e):
        if e in T:return Counter({E[T.index(e)]:1})
        if e in bd:return Counter({E[-1] if e==mark else Z:1})
        f=next(d for d in (reversed(T) if last else T) if cross(e,d))
        j=T.index(f);a,b,c,d=sorted(e+f)
        S=mul(p((a,b)),p((c,d)))+mul(p((a,d)),p((b,c)))
        return Counter({u[:j]+(u[j]-1,)+u[j+1:]:v for u,v in S.items()})
    return p

bd=boundary(8); dg=sorted(set(combinations(range(8),2))-bd)
def image(T,k,h):return tuple(sorted(edge((k+h*a)%8,(k+h*b)%8) for a,b in T))
seeds=[T for T in combinations(dg,5) if not any(cross(e,f) for e,f in combinations(T,2))]
reps=sorted({min(image(T,k,h) for k in range(8) for h in (-1,1)) for T in seeds})
assert (len(seeds),len(reps))==(132,12)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using I=long long; using W=__int128_t;
struct N{int k,lo=9,hi=-1;array<I,9> a{};};
struct P{vector<N> n;unordered_map<int,int> id;};
struct Term{int dx,s;I c;};
int T[5][2],f[15][2],mask[15],ds[8],w[5];vector<Term> vs[15];
I cases=0,sep=0,sep3=0,rows=0,nt=0,exceptions=0;
set<array<I,6>> seen;
bool cross(int a,int b,int c,int d){return a<c&&c<b&&b<d||c<a&&a<d&&d<b;}
P prod(const P& p,int v){
    P r;r.id.reserve(p.n.size()*2+8);r.n.reserve(p.n.size()*2+8);
    for(const N& n:p.n)for(auto t:vs[v]){
        int k=n.k+t.dx;auto e=r.id.emplace(k,(int)r.n.size());
        if(e.second)r.n.push_back(N{k});
        N& z=r.n[e.first->second];
        z.lo=min(z.lo,n.lo+t.s);z.hi=max(z.hi,n.hi+t.s);assert(z.hi<=8);
        for(int i=n.lo;i<=n.hi;i++)z.a[i+t.s]+=n.a[i]*t.c;
    }
    return r;
}
void triple(const N& l,const N& c,const N& r,int dep,int j){
    ++nt;int lo=min({l.lo,c.lo,r.lo}),hi=max({l.hi,c.hi,r.hi});
    for(int t=2*lo;t<=2*hi;t++){
        W s=0;
        for(int i=t/2,h=t-i; i>=lo&&h<=hi;--i,++h){
            s+=(W)c.a[i]*c.a[h]-(W)l.a[i]*r.a[h];
            if(i!=h)s+=(W)c.a[i]*c.a[h]-(W)l.a[h]*r.a[i];
            if(s>=0)continue;
            ++exceptions;
            assert(hi==lo+1);
            array<I,6> k{l.a[lo],l.a[hi],c.a[lo],c.a[hi],r.a[lo],r.a[hi]};
            assert((k[0]==0&&k[5]==0)||(k[1]==0&&k[4]==0));
            assert(k[2]>0&&k[3]>0);
            I g=0;for(I a:k)g=gcd(g,a);for(I& a:k)a/=g;
            assert((W)k[0]*k[5]+(W)k[1]*k[4]<4*(W)k[2]*k[3]);
            if(seen.insert(k).second){
                cout<<"E ";for(I a:k)cout<<a<<" ";cout<<g<<" "<<lo<<" "<<j;
                for(int z=0;z<5;z++)cout<<" "<<((c.k>>(6*z)&63)-24);
                for(int z=0;z<dep;z++)cout<<" "<<10*f[ds[z]][0]+f[ds[z]][1];
                cout<<"\n";
            }
            return;
        }
    }
}
void check(const P& p,int dep){
    ++cases;
    for(const auto& n:p.n){
        ++sep;
        for(int i=n.lo;i<=n.hi;i++){
            assert(n.a[i]>0);
            if(i>n.lo&&i<n.hi){
                ++sep3;assert((W)n.a[i]*n.a[i]>=(W)n.a[i-1]*n.a[i+1]);
            }
        }
    }
    for(int j=0;j<5;j++)if((T[j][0]+T[j][1])%2){
        int step=w[j],maxq=-1;
        for(const N& n:p.n)maxq=max(maxq,(n.k>>(6*j))&63);
        for(const N& n:p.n){
            if(p.id.count(n.k-step))continue;
            ++rows;int q=(n.k>>(6*j))&63;
            const N* pp=nullptr;const N* prev=&n;
            bool lr=false,hf=false;int d=1;
            for(;q+d<=maxq;d++){
                auto it=p.id.find(n.k+d*step);if(it==p.id.end())break;
                const N* cur=&p.n[it->second];
                assert(!(lr&&cur->lo<prev->lo)&&!(hf&&cur->hi>prev->hi));
                lr|=cur->lo>prev->lo;hf|=cur->hi<prev->hi;
                if(pp)triple(*pp,*prev,*cur,dep,j);
                pp=prev;prev=cur;
            }
            for(int i=d+1;q+i<=maxq;i++)assert(!p.id.count(n.k+i*step));
        }
    }
}
void rec(const P& p,int m,int d){
    for(int v=0;v<15;v++)if(m&(1<<v)){
        ds[d]=v;P r=prod(p,v);check(r,d+1);
        if(d<7)rec(r,m&mask[v]&~((1<<v)-1),d+1);
    }
}
int main(){
    for(int j=0;j<5;j++){cin>>T[j][0]>>T[j][1];w[j]=1<<(6*j);}
    for(int v=0;v<15;v++){
        int n;cin>>f[v][0]>>f[v][1]>>n;I mass=0;
        while(n--){int dx=0,x,s;I c;
            for(int j=0;j<5;j++){cin>>x;assert(-2<=x&&x<=2);dx+=x*w[j];}
            cin>>s>>c;assert(cin&&0<=s&&s<=1&&c>0);mass+=c;vs[v].push_back({dx,s,c});
        }assert(mass<=32);
    }
    for(int v=0;v<15;v++)for(int u=0;u<15;u++)
        if(!cross(f[v][0],f[v][1],f[u][0],f[u][1]))mask[v]|=1<<u;
    int o=0;for(int a:w)o+=24*a;P p;
    p.n.push_back(N{o,0,0});p.n[0].a[0]=1;p.id[o]=0;rec(p,(1<<15)-1,0);
    cout<<"S "<<cases<<" "<<sep<<" "<<sep3<<" "<<rows<<" "<<nt<<" "<<exceptions<<"\n";
}
'''

tot=[0]*6;profiles=set();best=None;info=None
with TemporaryDirectory(prefix="physical_marks_") as tmp:
    path=Path(tmp);(path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-o",str(path/"s"),str(path/"s.cpp")],check=True)
    for sid,T in enumerate(reps):
        subtotal=[0]*6
        for mk in range(8):
            p=chords(8,T,edge(mk,(mk+1)%8))
            for a,b,c,d in combinations(range(8),4):
                assert mul(p((a,c)),p((b,d)))==mul(p((a,b)),p((c,d)))+mul(p((a,d)),p((b,c)))
            data=[sum(T,())]
            for e in dg:
                if e in T:continue
                F=p(e);data.append((*e,len(F)));data.extend((*u,v) for u,v in F.items())
            text="\n".join(" ".join(map(str,row)) for row in data)
            run=subprocess.run([str(path/"s")],input=text,text=True,capture_output=True)
            assert run.returncode==0,(sid,mk,run.stderr,run.stdout[-600:])
            for row in run.stdout.splitlines():
                tag,*nums=row.split();ns=tuple(map(int,nums))
                if tag=="S":
                    subtotal=[a+b for a,b in zip(subtotal,ns)];continue
                assert tag=="E";L0,L1,C0,C1,R0,R1=key=ns[:6];profiles.add(key)
                g,lo,j=ns[6:9];alpha=ns[9:14];factors=tuple(divmod(e,10) for e in ns[14:])
                ratio=Fraction(L0*R1+L1*R0,4*C0*C1)
                uv=Fraction(C0,C1);u,v=uv.numerator,uv.denominator;D=u+v-1
                score=(ratio,-D)
                if best is None or score>best:
                    best=score;info=(sid,mk,T,alpha,j,factors,g,lo,key,u,v)
        tot=[a+b for a,b in zip(tot,subtotal)]
        print("direct marks",sid,subtotal,flush=True)
print("totals (cases,separator rows,separator interiors,original rows,triples,exceptions)",tot,
      "unique ordered primitive exceptional profiles",len(profiles),flush=True)

sid,mk,T,alpha,j,factors,g,lo,key,u,v=info
D=u+v-1;K=lo+u
# Independent decagon Ptolemy reconstruction of the tightest exceptional profile.
verts=list(range(8));verts[mk+1:mk+1]=[8,9]
def pos(e):return edge(*(verts.index(a) for a in e))
s=pos((mk,(mk+1)%8));y=pos((mk,9));yp=pos((8,(mk+1)%8))
decT=tuple(map(pos,T))+(s,y)
p=chords(10,decT,last=False)
for a,b,c,d in combinations(range(10),4):
    assert mul(p((a,c)),p((b,d)))==mul(p((a,b)),p((c,d)))+mul(p((a,d)),p((b,c)))
F=Counter({(0,)*7:1})
for e in factors:F=mul(F,p(pos(e)))
assert p(yp)==Counter({(0,0,0,0,0,0,-1):1,(0,0,0,0,0,1,-1):1})
entries=[]
for i in (-1,0,1):
    a=list(alpha);a[j]+=i;a=tuple(a)
    entries.append(sum(c*comb(D,K-e[5]) for e,c in F.items() if e[:5]==a and 0<=K-e[5]<=D))
L,C,R=entries
assert Fraction(L*R,C*C)==best[0]<1
print("highest LR/C^2 among exceptional triples over all D,K",best[0],
      "\nold seed,marked edge,old factors",T,edge(mk,(mk+1)%8),factors,
      "\ncyclic vertices,decagon seed (cyclic-position indices)",verts,decT,
      "\nold center,j (zero-based),D,K",alpha,j,D,K,
      "\nprimitive profiles,g,lo,u,v",key,g,lo,u,v,
      "\ndirect L,C,R",entries,"determinant",C*C-L*R)
```
