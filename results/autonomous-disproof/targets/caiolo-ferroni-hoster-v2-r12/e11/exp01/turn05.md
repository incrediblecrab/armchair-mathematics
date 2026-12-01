```python
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from itertools import product
import subprocess
import sympy as sp

# Rank-nine truncations on ten vertices. The input columns are also checked
# against an independent enumeration of the original projective colorings.
def check_columns(u,v):
    mul=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
    got=set()
    for c in product((1,2,3), repeat=9):
        L=c[:4]+(1,)
        R=c[4:]
        if any(L[i]==R[j] for i in range(5) for j in range(5)
               if i>=u or j>=v):
            continue
        t=R[-1]
        l=sum((L[i]!=1)<<i for i in range(4))
        s=sum((R[j]!=t)<<j for j in range(4))
        assert all((L[i]^1)==mul[t][(l>>i)&1] for i in range(4))
        assert all((R[j]^t)==((s>>j)&1) for j in range(4))
        got.add((t,l,s))
    expected={(t,l,s) for t in (2,3) for l in range(16) for s in range(16)
              if not l or not s or (l<(1<<u) and s<(1<<v))}
    assert got==expected
    return len(got)

cpp=r'''
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using P=array<uint8_t,16>;
using RowPerm=array<uint8_t,32>;
using Mask=array<uint16_t,32>;
using Sig=array<uint64_t,32>;
struct Hash{
    template<class T> size_t operator()(const T& a)const{
        uint64_t z=0xcbf29ce484222325ULL;
        for(auto t:a)z=(z^t)*0x100000001b3ULL;
        return z^(z>>29);
    }
};
vector<P> gl(int s){
    vector<P> a(1);
    for(int i=0;i<4;i++){
        int n=1<<i;
        vector<P> b;
        for(auto p:a)for(int t=1;t<(1<<(i<s?s:4));t++){
            if(find(p.begin(),p.begin()+n,t)!=p.begin()+n)continue;
            for(int j=0;j<n;j++)p[j+n]=p[j]^t;
            b.push_back(p);
        }
        a=move(b);
    }
    return a;
}
struct Op{array<uint16_t,256> lo{},hi{};int inv;};
vector<Op> op;
vector<RowPerm> leftg;
vector<vector<int>> subs;
map<vector<int>,int> subids;
int subgroup(const vector<int>& el){
    auto [it,ok]=subids.emplace(el,subs.size());
    if(ok)subs.push_back(el);
    return it->second;
}
int img(int p,int m){return op[p].lo[m&255]|op[p].hi[m>>8];}
struct Step{int least,trans,h;};
unordered_map<uint64_t,Step> cache;
Step step(int h,int m){
    if(!m||m==65535||subs[h].size()==1)return {m,-1,h};
    uint64_t base=uint64_t(h)<<16;
    auto it=cache.find(base+m);
    if(it!=cache.end())return it->second;
    int least=m;
    for(int q:subs[h])least=min(least,img(q,m));
    vector<int> fix;
    for(int q:subs[h])if(img(q,least)==least)fix.push_back(q);
    int h2=fix.size()==subs[h].size()?h:subgroup(fix);
    for(int q:subs[h]){
        int v=img(q,least);
        cache.emplace(base+v,Step{least,v==least?-1:op[q].inv,h2});
    }
    return cache.at(base+m);
}
array<int,65536> singlemin;
unordered_map<Sig,vector<int>,Hash> shortlist;
pair<Mask,long long> canonical(const Mask& m){
    Sig sig;
    for(int i=0;i<32;i++){
        int x=m[i],z=m[i^1],anchor=m[i&1];
        sig[i]=(uint64_t(singlemin[x])<<48)|(uint64_t(singlemin[x|z])<<32)|
               (uint64_t(singlemin[x&anchor])<<16)|singlemin[x|anchor];
    }
    auto it=shortlist.find(sig);
    if(it==shortlist.end()){
        Sig best{};vector<int> cand;
        for(int j=0;j<(int)leftg.size();j++){
            auto& p=leftg[j];int k=0;
            while(k<32 && sig[p[k]]==best[k])k++;
            if(k<32){
                if(sig[p[k]]<best[k])continue;
                for(int i=k;i<32;i++)best[i]=sig[p[i]];
                cand.clear();
            }
            cand.push_back(j);
        }
        if(shortlist.size()>=20000)shortlist.clear();
        it=shortlist.emplace(sig,move(cand)).first;
    }
    Mask best;best.fill(65535);long long stab=0;
    for(int j:it->second){
        Mask t;
        for(int i=0;i<32;i++)t[i]=m[leftg[j][i]];
        int h=0,cmp=0;
        for(int i=0;i<32;i++){
            Step s=step(h,t[i]);t[i]=s.least;h=s.h;
            if(!cmp){
                if(t[i]>best[i]){cmp=1;break;}
                if(t[i]<best[i])cmp=-1;
            }
            if(s.trans>=0)for(int k=i+1;k<32;k++)t[k]=img(s.trans,t[k]);
        }
        if(cmp>0)continue;
        if(t<best){best=t;stab=0;}
        if(t==best)stab+=subs[h].size();
    }
    long long order=(long long)leftg.size()*op.size();
    assert(stab && order%stab==0);
    return {best,order/stab};
}
unsigned twice(unsigned x){
    unsigned a=x&0x55555555U,b=(x>>1)&0x55555555U;
    return b|((a^b)<<1);
}
int pivot(unsigned x){return (31-countl_zero(x))&~1;}
unsigned norm(unsigned x){
    if(!x)return 0;
    unsigned k=x>>pivot(x);
    return k==1?x:k==2?(twice(x)^x):twice(x);
}
unsigned spread(int x){
    unsigned z=0;
    for(int i=0;x;x>>=1,i++)z|=unsigned(x&1)<<(2*i);
    return z;
}
struct Flat{Mask mask;vector<unsigned> res;};
int main(int argc,char**argv){
    int u=atoi(argv[1]),v=atoi(argv[2]);
    for(auto g:gl(u))for(int swap=0;swap<2;swap++){
        RowPerm p;
        for(int i=0;i<32;i++)p[i]=2*g[i>>1]+((i&1)^swap);
        leftg.push_back(p);
    }
    auto G=gl(v);map<P,int> ids;
    for(int j=0;j<(int)G.size();j++)ids.emplace(G[j],j);
    vector<int> all;
    for(auto g:G){
        P inv;
        for(int i=0;i<16;i++)inv[g[i]]=i;
        Op f;f.inv=ids.at(inv);
        for(unsigned m=1;m<256;m++){
            int i=countr_zero(m);
            f.lo[m]=f.lo[m&(m-1)]|(1<<g[i]);
            f.hi[m]=f.hi[m&(m-1)]|(1<<g[i+8]);
        }
        all.push_back(op.size());op.push_back(f);
    }
    subgroup(all);
    singlemin.fill(-1);
    for(int m=0;m<65536;m++)if(singlemin[m]<0){
        for(int q:all)singlemin[img(q,m)]=m;
    }
    vector<int> row,bit;vector<unsigned> pts;
    for(int h=0;h<2;h++)for(int l=0;l<16;l++)for(int s=0;s<16;s++){
        if(l && s && (l>=1<<u || s>=1<<v))continue;
        unsigned z=spread(l),lz=h?(twice(z)^z):twice(z);
        pts.push_back(norm((1U<<(2*(8+h)))|lz|(spread(s)<<8)));
        row.push_back(2*l+h);bit.push_back(1<<s);
    }
    int N=pts.size();
    assert(N==62+2*((1<<u)-1)*((1<<v)-1));
    ofstream out(argv[3]);out<<N<<"\n";
    vector<Flat> states{{Mask{},pts}};
    for(int k=1;k<9;k++){
        vector<Flat> next;vector<int> sizes;
        unordered_map<Mask,int,Hash> raw,canon;
        vector<vector<pair<int,int>>> links;long long actual=0;
        for(auto& f:states){
            unordered_map<unsigned,Mask> cls;
            for(int i=0;i<N;i++)if(f.res[i])cls[f.res[i]][row[i]]|=bit[i];
            map<int,int> link;
            for(auto& [z,m]:cls){
                Mask t;int sz=0;
                for(int j=0;j<32;j++){t[j]=f.mask[j]|m[j];sz+=popcount(t[j]);}
                auto [it,fresh]=raw.emplace(t,-1);
                if(fresh){
                    auto [key,orb]=canonical(t);
                    auto [ic,novel]=canon.emplace(key,next.size());
                    it->second=ic->second;
                    if(novel){
                        actual+=orb;sizes.push_back(sz);
                        vector<unsigned> rem;
                        if(k<8){
                            unsigned mult[]={0,z,twice(z),z^twice(z)};
                            int sh=pivot(z);rem.reserve(N);
                            for(unsigned w:f.res)rem.push_back(norm(w^mult[(w>>sh)&3]));
                        }
                        next.push_back({t,move(rem)});
                    }
                }
                ++link[it->second];
            }
            links.emplace_back(link.begin(),link.end());
        }
        out<<sizes.size();for(int n:sizes)out<<" "<<n;out<<"\n";
        for(auto& link:links){
            out<<link.size();for(auto [c,m]:link)out<<" "<<c<<" "<<m;
            out<<"\n";
        }
        cerr<<"rank "<<k<<" flats "<<actual<<" orbits "<<next.size()<<endl;
        states=move(next);shortlist.clear();
    }
}
'''

def solve(path,N):
    sizes,covers=[[0]],[]
    with path.open() as f:
        assert int(next(f))==N
        for k in range(1,9):
            cnt,*s=map(int,next(f).split())
            assert cnt==len(s)
            rows=[]
            for _ in sizes[-1]:
                cnt,*p=map(int,next(f).split())
                assert len(p)==2*cnt
                rows.append(tuple(zip(p[::2],p[1::2])))
            sizes.append(s);covers.append(rows)
    def H(x):
        C=[(-1)**j*sum(x**i for i in range(j+1)) for j in range(10)]
        above=[]
        for k in reversed(range(9)):
            new=[]
            for i,s in enumerate(sizes[k]):
                sums={}
                if k<8:
                    for ci,m in covers[k][i]:
                        z=m*(sizes[k+1][ci]-s)
                        for key,val in above[ci].items():
                            sums[key]=sums.get(key,0)+z*val
                val=(-x)**(9-k)-C[9-k]
                for (j,t),tot in sums.items():
                    q,rem=divmod(tot,t-s)
                    assert not rem
                    sums[j,t]=q
                    val-=C[j-k]*q
                sums[k,s]=val
                new.append(sums)
            above=new
        return above[0][0,0]
    def row(x):return [x**k*(1+x)**(8-2*k) for k in range(5)]
    sample=[0,-1,1,2,3]
    gamma=sp.Matrix([row(x) for x in sample]).inv()*sp.Matrix([H(x) for x in sample])
    assert all(c.is_Integer for c in gamma) and H(-2)==sum(z*c for z,c in zip(row(-2),gamma))
    y=sp.Symbol("y")
    q=sp.Poly.from_list(list(gamma),y,domain=sp.ZZ)
    def var(values):
        s=[sp.sign(t) for t in values if t]
        return sum(a!=b for a,b in zip(s,s[1:]))
    factors=[]
    for f,m in q.sqf_list()[1]:
        zero=int(f.eval(0)==0)
        deg=f.degree()
        if zero:f=f.exquo(sp.Poly(y,y,domain=f.domain))
        S=f.sturm() if f.degree()>0 else []
        vs=(var([p.LC()*(-1)**p.degree() for p in S]),
            var([p.eval(0) for p in S]),var([p.LC() for p in S]))
        factors.append((deg,m,(vs[0]-vs[1],zero,vs[1]-vs[2]),vs))
    cuts=[-20,-3,-sp.Rational(1,2)]
    print("r9 Q descending",list(gamma),"sqf(deg,exp,counts,variations)",factors,
          "cut signs",[(c,sp.sign(q.eval(c))) for c in cuts],flush=True)

start=monotonic()
with TemporaryDirectory(dir=".") as name:
    wd=Path(name).resolve()
    (wd/"e.cpp").write_text(cpp)
    subprocess.run(["c++","-std=c++20","-O3",str(wd/"e.cpp"),"-o",str(wd/"e")],check=True)
    for u,v,limit in [(2,2,70),(4,4,80),(3,4,65),(3,3,65),(2,4,55),(2,3,55)]:
        remaining=280-(monotonic()-start)
        if remaining<8:break
        N=check_columns(u,v)
        print("case (5,5,%d,%d), points %d"%(u,v,N),flush=True)
        try:
            subprocess.run([str(wd/"e"),str(u),str(v),str(wd/"dat")],
                           check=True,timeout=min(remaining-5,limit))
        except subprocess.TimeoutExpired:
            print("case incomplete: time cap",flush=True)
            continue
        solve(wd/"dat",N)
        print("total seconds",round(monotonic()-start,2),flush=True)
```
