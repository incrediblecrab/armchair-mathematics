```python
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from math import comb
import subprocess
import sympy as sp

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using P=array<unsigned char,16>;
using M=array<uint16_t,16>;
struct Hash {
    size_t operator()(const M& a)const {
        uint64_t x=0x9e3779b97f4a7c15ULL;
        for(auto v:a)x=(x^v)*0x100000001b3ULL;
        return x^(x>>31);
    }
};
vector<P> gl(int d,int s){
    vector<P> G;
    function<void(int,P)> gen=[&](int i,P p){
        if(i==d){G.push_back(p);return;}
        int n=1<<i;
        for(int x=1;x<(1<<(i<s?s:d));x++){
            if(find(p.begin(),p.begin()+n,x)!=p.begin()+n)continue;
            for(int j=0;j<n;j++)p[n+j]=x^p[j];
            gen(i+1,p);
        }
    };
    gen(0,P{});return G;
}
struct Op{array<uint16_t,256> lo{},hi{};int inv;};
vector<Op> op;
vector<P> leftg;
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
int fullmask;
Step step(int h,int m){
    if(!m||m==fullmask||subs[h].size()==1)return {m,-1,h};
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
unordered_map<M,vector<int>,Hash> shortlist;
array<int,65536> singlemin;
pair<M,long long> canonical(const M& m){
    M sig;
    for(int i=0;i<16;i++){
        int w=m[i];
        if(singlemin[w]<0)singlemin[w]=step(0,w).least;
        sig[i]=singlemin[w];
    }
    auto it=shortlist.find(sig);
    if(it==shortlist.end()){
        M best;best.fill(65535);
        vector<int> cand;
        for(int j=0;j<(int)leftg.size();j++){
            M t;
            for(int i=0;i<16;i++)t[i]=sig[leftg[j][i]];
            if(t<best){best=t;cand.clear();}
            if(t==best)cand.push_back(j);
        }
        it=shortlist.emplace(sig,move(cand)).first;
    }
    M best;best.fill(65535);long long stab=0;
    for(int j:it->second){
        M t;
        for(int i=0;i<16;i++)t[i]=m[leftg[j][i]];
        int h=0,cmp=0;
        for(int i=0;i<16;i++){
            Step s=step(h,t[i]);h=s.h;t[i]=s.least;
            if(!cmp){
                if(t[i]>best[i]){cmp=1;break;}
                if(t[i]<best[i])cmp=-1;
            }
            if(s.trans>=0)for(int k=i+1;k<16;k++)t[k]=img(s.trans,t[k]);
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
int pivot(unsigned x){return (31-__builtin_clz(x))&~1;}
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
struct Flat{M mask;vector<unsigned> res;};
int main(int argc,char**argv){
    int u=atoi(argv[1]),v=atoi(argv[2]),A=3,B=4,top=9;
    singlemin.fill(-1);fullmask=65535;
    for(auto g:gl(A,u))for(int swap=0;swap<2;swap++){
        P p;
        for(int i=0;i<16;i++)p[i]=g[i&7]+8*((i>>3)^swap);
        leftg.push_back(p);
    }
    auto G=gl(B,v);
    map<P,int> ids;
    for(int j=0;j<(int)G.size();j++)ids.emplace(G[j],j);
    vector<int> all;
    for(auto g:G){
        P inv;
        for(int i=0;i<16;i++)inv[g[i]]=i;
        Op f;f.inv=ids.at(inv);
        for(int m=1;m<256;m++){
            int i=__builtin_ctz(m);
            f.lo[m]=f.lo[m&(m-1)]|(1<<g[i]);
            f.hi[m]=f.hi[m&(m-1)]|(1<<g[i+8]);
        }
        all.push_back(op.size());op.push_back(f);
    }
    subgroup(all);
    vector<int> row,bit;vector<unsigned> pts;
    for(int h=0;h<2;h++)for(int l=0;l<8;l++)for(int t=0;t<16;t++){
        if(l && t && (l>=1<<u || t>=1<<v))continue;
        unsigned z=spread(l),lz=h?(twice(z)^z):twice(z);
        pts.push_back(norm((1U<<(2*(A+B+h)))|lz|(spread(t)<<(2*A))));
        row.push_back(l+8*h);bit.push_back(1<<t);
    }
    int N=pts.size();
    assert(N==46+2*((1<<u)-1)*((1<<v)-1));
    FILE* dat=fopen(argv[3],"w");assert(dat);
    fprintf(dat,"%d\n",N);
    vector<Flat> states{{M{},pts}};
    for(int k=1;k<top;k++){
        vector<Flat> next;vector<int> sizes;
        unordered_map<M,int,Hash> raw,canon;
        vector<vector<pair<int,int>>> links;long long actual=0;
        for(auto& f:states){
            unordered_map<unsigned,M> cls;
            for(int i=0;i<N;i++)if(f.res[i])cls[f.res[i]][row[i]]|=bit[i];
            map<int,int> link;
            for(auto& [z,m]:cls){
                M t;int sz=0;
                for(int j=0;j<16;j++){t[j]=f.mask[j]|m[j];sz+=__builtin_popcount(t[j]);}
                auto [it,fresh]=raw.emplace(t,-1);
                if(fresh){
                    auto [key,orb]=canonical(t);
                    auto [ic,novel]=canon.emplace(key,next.size());
                    it->second=ic->second;
                    if(novel){
                        actual+=orb;sizes.push_back(sz);
                        vector<unsigned> rem;
                        if(k+1<top){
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
        fprintf(dat,"%zu",sizes.size());
        for(int s:sizes)fprintf(dat," %d",s);
        fputc('\n',dat);
        for(auto& link:links){
            fprintf(dat,"%zu",link.size());
            for(auto [c,m]:link)fprintf(dat," %d %d",c,m);
            fputc('\n',dat);
        }
        cerr<<"rank "<<k<<" flats "<<actual<<" orbits "<<next.size()<<endl;
        states=move(next);shortlist.clear();
    }
    fclose(dat);
}
'''

def roots(g):
    y=sp.Symbol("y")
    q=sp.Poly.from_list(g,y,domain=sp.ZZ)
    def var(seq):
        s=[sp.sign(t) for t in seq if t]
        return sum(a!=b for a,b in zip(s,s[1:]))
    factors=[]
    for f,m in q.sqf_list()[1]:
        deg=f.degree()
        z=int(f.eval(0)==0)
        if z:
            f=f.exquo(sp.Poly(y,y,domain=f.domain))
        S=f.sturm() if f.degree()>0 else []
        vm=var([p.LC()*(-1)**p.degree() for p in S])
        vo=var([p.eval(0) for p in S])
        vp=var([p.LC() for p in S])
        factors.append((deg,m,(vm-vo,z,vo-vp),(vm,vo,vp)))
    return q,factors

def solve(path):
    sizes,covers=[[0]],[]
    with path.open() as f:
        N=int(next(f))
        for k in range(1,9):
            cnt,*s=map(int,next(f).split())
            assert cnt==len(s)
            rows=[]
            for _ in sizes[-1]:
                cnt,*p=map(int,next(f).split())
                assert len(p)==2*cnt
                rows.append(tuple(zip(p[::2],p[1::2])))
            sizes.append(s);covers.append(rows)
    for r in (7,8,9):
        w=r*(N.bit_length()+3)+5
        X=1<<w
        C=[(-1)**j*((X**(j+1)-1)//(X-1)) for j in range(r+1)]
        above=[]
        for k in reversed(range(r)):
            new=[]
            for i,s in enumerate(sizes[k]):
                sums={}
                if k+1<r:
                    for ci,m in covers[k][i]:
                        z=m*(sizes[k+1][ci]-s)
                        for key,val in above[ci].items():
                            sums[key]=sums.get(key,0)+z*val
                val=(-X)**(r-k)-C[r-k]
                for (j,t),tot in sums.items():
                    q,rem=divmod(tot,t-s)
                    assert not rem
                    sums[j,t]=q
                    val-=C[j-k]*q
                sums[k,s]=val
                new.append(sums)
            above=new
        enc=above[0][0,0]
        h=[(enc>>(i*w))&(X-1) for i in range(r)]
        assert enc>>(r*w)==0 and h==h[::-1] and h[0]>0
        g=[]
        for i in range((r-1)//2+1):
            g.append(h[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
        q,fac=roots(g)
        cuts={7:[-5,-1],8:[-9,-2],9:[-20,-3,-sp.Rational(1,2)]}[r]
        print("r",r,"Q descending",g,"(deg,m,(neg,zero,pos),Sturm)",fac,
              "internal cuts",cuts,"signs",[sp.sign(q.eval(t)) for t in cuts],flush=True)

with TemporaryDirectory(dir=".") as name:
    wd=Path(name).resolve()
    (wd/"r.cpp").write_text(cpp)
    subprocess.run(["c++","-O3","-std=c++17",str(wd/"r.cpp"),"-o",str(wd/"r")],check=True)
    for u,v in [(2,3),(3,2),(3,3),(3,4),(2,4)]:
        t=monotonic()
        print("case (4,5,%d,%d)"%(u,v),flush=True)
        subprocess.run([str(wd/"r"),str(u),str(v),str(wd/"dat")],check=True)
        solve(wd/"dat")
        print("case seconds",round(monotonic()-t,2),flush=True)
```
