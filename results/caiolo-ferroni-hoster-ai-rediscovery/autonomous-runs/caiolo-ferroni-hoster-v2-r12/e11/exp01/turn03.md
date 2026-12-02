```python
import os, shutil, subprocess, tempfile
from pathlib import Path
from math import comb
import sympy as sp

cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
#include <cassert>
using namespace std;
using P=array<int,16>;
using M=array<uint16_t,16>;
struct Hash {
    size_t operator()(const M& m) const {
        uint64_t z=0xcbf29ce484222325ULL;
        for(auto t:m) z=(z^t)*0x100000001b3ULL;
        return z^(z>>29);
    }
};
vector<P> group(int d,int s){
    vector<P> out;
    function<void(int,P)> rec=[&](int i,P p){
        if(i==d){out.push_back(p);return;}
        int n=1<<i;
        for(int t=1;t<(1<<(i<s?s:d));t++){
            if(find(p.begin(),p.begin()+n,t)!=p.begin()+n)continue;
            for(int j=0;j<n;j++)p[j+n]=p[j]^t;
            rec(i+1,p);
        }
    };
    rec(0,P{});return out;
}
struct Op {array<uint16_t,256> lo{},hi{};};
vector<Op> op;
vector<P> leftg;
vector<vector<int>> subs;
map<vector<int>,int> subid;
struct Step{int m,p,h;};
unordered_map<uint64_t,Step> steps;
vector<int> singlemin(65536,-1);
unordered_map<M,vector<int>,Hash> shortlist;
int fullmask;
int image(int p,int m){return op[p].lo[m&255]|op[p].hi[m>>8];}
int subgroup(const vector<int>& el){
    auto [it,ok]=subid.emplace(el,subs.size());
    if(ok)subs.push_back(el);
    return it->second;
}
Step step(int h,int m){
    if(!m||m==fullmask||subs[h].size()==1)return {m,-1,h};
    uint64_t key=((uint64_t)h<<16)|m;
    auto it=steps.find(key);
    if(it!=steps.end())return it->second;
    int least=m, p=-1;
    for(int q:subs[h]){
        int t=image(q,m);
        if(t<least){least=t;p=q;}
    }
    vector<int> stabilizer;
    for(int q:subs[h])if(image(q,least)==least)stabilizer.push_back(q);
    int h2=stabilizer.size()==subs[h].size()?h:subgroup(stabilizer);
    Step ans{least,p,h2};steps.emplace(key,ans);return ans;
}
pair<M,long long> canonical(const M& m){
    M sig;
    for(int i=0;i<16;i++){
        int w=m[i];
        if(singlemin[w]<0)singlemin[w]=step(0,w).m;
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
            Step s=step(h,t[i]);h=s.h;t[i]=s.m;
            if(!cmp){if(t[i]>best[i]){cmp=1;break;}if(t[i]<best[i])cmp=-1;}
            if(s.p>=0)for(int k=i+1;k<16;k++)t[k]=image(s.p,t[k]);
        }
        if(cmp>0)continue;
        if(t<best){best=t;stab=0;}
        if(t==best)stab+=subs[h].size();
    }
    long long G=(long long)leftg.size()*op.size();
    assert(stab && G%stab==0);
    return {best,G/stab};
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
    unsigned z=0;for(int i=0;x;x>>=1,i++)z|=unsigned(x&1)<<(2*i);
    return z;
}
struct Flat{M mask;vector<unsigned> res;};
int main(int argc,char**argv){
    int a=atoi(argv[1]),b=atoi(argv[2]),u=atoi(argv[3]),v=atoi(argv[4]),
        maxr=atoi(argv[5]), A=a-1,B=b-1;
    assert(A==3 && B<=4 && v<=B);
    ofstream out(argv[6]);
    for(auto g:group(A,u))for(int swap=0;swap<2;swap++){
        P p;for(int i=0;i<16;i++)p[i]=g[i&7]+8*((i>>3)^swap);
        leftg.push_back(p);
    }
    fullmask=(1<<(1<<B))-1;
    vector<int> whole;
    for(auto g:group(B,v)){
        Op f;
        for(int m=1;m<256;m++){
            int i=__builtin_ctz(m);
            f.lo[m]=f.lo[m&(m-1)]|(1<<g[i]);
            f.hi[m]=f.hi[m&(m-1)]|(B==4?(1<<g[i+8]):0);
        }
        whole.push_back(op.size());op.push_back(f);
    }
    subgroup(whole);
    vector<int> row,bit;vector<unsigned> pts;
    for(int h=0;h<2;h++)for(int l=0;l<8;l++)for(int t=0;t<(1<<B);t++){
        if(l && t && (l>=1<<u || t>=1<<v))continue;
        unsigned z=spread(l),lz=h?(twice(z)^z):twice(z);
        pts.push_back(norm((1U<<(2*(A+B+h)))|lz|(spread(t)<<(2*A))));
        row.push_back(l+8*h);bit.push_back(1<<t);
    }
    int N=pts.size();
    assert(N==(1<<a)+(1<<b)-2+2*((1<<u)-1)*((1<<v)-1));
    out<<N<<"\n";
    vector<Flat> states{{M{},pts}};
    for(int k=1;k<maxr;k++){
        vector<Flat> next;vector<int> sizes;
        unordered_map<M,int,Hash> raw,canon;
        vector<vector<pair<int,int>>> links;
        long long actual=0;
        for(auto& f:states){
            unordered_map<unsigned,M> classes;
            for(int i=0;i<N;i++)if(f.res[i])
                classes[f.res[i]][row[i]]|=bit[i];
            map<int,int> link;
            for(auto& [z,m]:classes){
                M t;int sz=0;
                for(int j=0;j<16;j++){
                    t[j]=f.mask[j]|m[j];sz+=__builtin_popcount(t[j]);
                }
                auto [it,fresh]=raw.emplace(t,-1);
                if(fresh){
                    auto [key,orb]=canonical(t);
                    auto [ic,novel]=canon.emplace(key,next.size());
                    it->second=ic->second;
                    if(novel){
                        actual+=orb;sizes.push_back(sz);
                        vector<unsigned> rem;
                        if(k+1<maxr){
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
        out<<sizes.size();for(int x:sizes)out<<" "<<x;out<<"\n";
        for(auto& link:links){
            out<<link.size();for(auto [c,m]:link)out<<" "<<c<<" "<<m;
            out<<"\n";
        }
        cerr<<"rank "<<k<<" flats "<<actual<<" orbits "<<next.size()<<endl;
        states=move(next);shortlist.clear();
    }
}
'''

def certificates(path, top):
    with open(path) as f:
        N = int(next(f))
        sizes, covers = [[0]], []
        for k in range(1, top):
            n, *s = map(int, next(f).split())
            assert len(s) == n
            rows = []
            for _ in sizes[-1]:
                cnt, *p = map(int, next(f).split())
                assert len(p) == 2*cnt
                rows.append(list(zip(p[::2], p[1::2])))
            sizes.append(s)
            covers.append(rows)
    for r in range(7, top+1):
        w = r*(N.bit_length()+3)+5
        X = 1 << w
        C = [(-1)**j*((X**(j+1)-1)//(X-1)) for j in range(r+1)]
        above = []
        for k in reversed(range(r)):
            new = []
            for i, s in enumerate(sizes[k]):
                sums = {}
                if k+1<r:
                    for ci,m in covers[k][i]:
                        z=m*(sizes[k+1][ci]-s)
                        for key, val in above[ci].items():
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
        h0=above[0][0,0]
        h=[(h0>>(i*w))&(X-1) for i in range(r)]
        assert h0>>(r*w)==0 and h==h[::-1] and h[0]>0
        g=[]
        for i in range((r-1)//2+1):
            g.append(h[i]-sum(z*comb(r-1-2*j,i-j) for j,z in enumerate(g)))
        y=sp.Symbol("y")
        Q=sp.Poly.from_list(g,y,domain=sp.ZZ)
        fac=[]
        def var(vals):
            signs=[int(sp.sign(t)) for t in vals if t]
            return sum(a!=b for a,b in zip(signs,signs[1:]))
        for F,m in Q.sqf_list()[1]:
            deg=F.degree()
            zero=int(F.eval(0)==0)
            if zero:
                F=F.exquo(sp.Poly(y,y,domain=F.domain))
            S=F.sturm() if F.degree()>0 else []
            vs=(var([p.LC()*(-1)**p.degree() for p in S]),
                var([p.eval(0) for p in S]),var([p.LC() for p in S]))
            fac.append((deg,m,(vs[0]-vs[1],zero,vs[1]-vs[2]),vs))
        print("r",r,"Q descending",g,"(sqf degree,multiplicity,(neg,zero,pos),variations)",fac,flush=True)

with tempfile.TemporaryDirectory(dir=".") as t:
    wd=Path(t).resolve()
    cc=shutil.which("g++") or shutil.which("clang++")
    assert cc, "No C++ compiler for the orbit canonicalizer"
    (wd/"run.cpp").write_text(cpp)
    subprocess.run([cc,"-O3","-std=c++17",str(wd/"run.cpp"),"-o",str(wd/"run")],check=True)
    for a,b,u,v in [(4,4,2,2),(4,4,2,3),(4,4,3,3),(4,5,2,2)]:
        print("case",a,b,u,v,flush=True)
        args=[a,b,u,v,a+b]
        subprocess.run([str(wd/"run"),*map(str,args),str(wd/"data")],check=True)
        certificates(wd/"data",a+b)
```
