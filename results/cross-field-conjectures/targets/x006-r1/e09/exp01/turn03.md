```python
import hashlib, itertools, shutil, subprocess, tempfile, time
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#ifdef __SSE2__
#include <emmintrin.h>
#endif
using namespace std;
using V=array<signed char,16>;
using S=pair<V,V>;                 // actual D and Q, without offsets
using F=vector<S>;
using C=array<int,3>;
using W=vector<unsigned char>;
using Sig=array<signed char,64>;
using Clock=chrono::steady_clock;
bool le(const V&a,const V&b){
#ifdef __SSE2__
    auto x=_mm_loadu_si128((const __m128i*)a.data());
    auto y=_mm_loadu_si128((const __m128i*)b.data());
    return !_mm_movemask_epi8(_mm_cmpgt_epi8(x,y));
#else
    for(int h=0;h<16;h++) if(a[h]>b[h]) return false;
    return true;
#endif
}
struct Page { uint64_t tab[64][32]{}; };
struct Engine {
    C B,O; int H,nd=0; bool strict;
    vector<C> cols,dirs,perms; vector<vector<int>> pc;
    vector<W> words; vector<F> refs; vector<int> gens;
    vector<Page> pages;
    FILE *fw,*ft;
    Engine(C b,bool st,const char*name):B(b),strict(st){
        O={0,B[0],B[0]+B[1]}; H=O[2]+B[2];
        for(int a=0;a<=B[0];a++)for(int b=0;b<=B[1];b++)for(int c=0;c<=B[2];c++)
            cols.push_back({a,b,c});
        int l=cols.size();
        for(int j=1;j<l;j++){auto c=cols[j]; for(int&v:c)v=-v;cols.push_back(c);}
        C p={0,1,2};
        do{
            if(C{B[p[0]],B[p[1]],B[p[2]]}!=B)continue;
            perms.push_back(p);pc.push_back({});
            for(auto c:cols){
                C q={c[p[0]],c[p[1]],c[p[2]]};
                pc.back().push_back(find(cols.begin(),cols.end(),q)-cols.begin());
            }
        }while(next_permutation(p.begin(),p.end()));
        for(int a=0;a<=B[0];a++)for(int b=0;b<=B[1];b++)for(int c=0;c<=B[2];c++)
            if(a||b||c)dirs.push_back({a?O[0]+a-1:15,b?O[1]+b-1:15,c?O[2]+c-1:15});
        // Each direction sums at most one deficit per row. Its minimum
        // over a covering frontier cannot exceed that of the covered frontier.
        stable_sort(dirs.begin(),dirs.end(),[](C a,C b){
            return count(a.begin(),a.end(),15)<count(b.begin(),b.end(),15);
        });
        nd=dirs.size();
        fw=fopen((string(name)+".words").c_str(),"wb");
        ft=fopen((string(name)+".targets").c_str(),"wb");
        assert(fw&&ft);
        add({},F(1,S{}));gens.push_back(0);
    }
    ~Engine(){fclose(fw);fclose(ft);}
    bool below(const S&a,const S&b)const{
        return le(a.first,b.first)&&(!strict||le(a.second,b.second));
    }
    Sig signature(const F& f){
        Sig s;s.fill(127);
        for(auto&x:f)for(int j=0;j<nd;j++){
            auto d=dirs[j];
            int z=x.first[d[0]]+x.first[d[1]]+x.first[d[2]];
            assert(z>=-120&&z<=9);
            s[j]=min<int>(s[j],z);
        }
        return s;
    }
    void add(W w,F f){
        int j=refs.size();assert(!f.empty());
        if(!(j%64))pages.emplace_back();
        auto sig=signature(f);
        for(int d=0;d<nd;d++)for(int z=-22;z<=sig[d];z++)
            pages.back().tab[d][z+22]|=uint64_t(1)<<(j%64);
        fputc(w.size(),fw);fwrite(w.data(),1,w.size(),fw);
        words.push_back(move(w));refs.push_back(move(f));
    }
    F advance(const F& f,C c){
        F out;
        for(auto& x:f)for(int r=0;r<3;r++){
            S y=x;bool ok=true;
            for(int i=0;i<3&&ok;i++)for(int k=1;k<=B[i];k++){
                int h=O[i]+k-1, d=x.first[h], q=x.second[h];
                assert(d-q==0||d-q==3);
                int v=(c[i]>=k)-(c[i]<=-k);
                int repair=max((d-q)/3,(r==i?-v:v));
                int dn=d+(r==i?-2:1)*v, qn=dn-3*repair;
                // With no eligible repair, every contribution to D was
                // nonpositive. Thus Q<=0 is exactly D<=3 on real histories.
                assert((qn<=0)==(dn<=3));
                if(qn>0){ok=false;break;}
                y.first[h]=dn;y.second[h]=qn;
            }
            if(ok)out.push_back(y);
        }
        return out;
    }
    bool covers(const F&x,int j){
        for(auto&y:refs[j]){
            bool ok=false;
            for(auto&a:x)if(below(a,y)){ok=true;break;}
            if(!ok)return false;
        }
        return true;
    }
    int target(const F&x){
        if(covers(x,0))return 0;
        auto s=signature(x);
        for(int p=0;p<(int)pages.size();p++){
            int n=min(64,(int)refs.size()-64*p);
            uint64_t mask=n==64?~uint64_t(0):(uint64_t(1)<<n)-1;
            for(int d=0;d<nd&&mask;d++)if(s[d]>=-22)
                mask&=pages[p].tab[d][s[d]+22];
            while(mask){
                int j=64*p+__builtin_ctzll(mask);
                if(covers(x,j))return j;
                mask&=mask-1;
            }
        }
        return -1;
    }
    F pareto(F x){
        sort(x.begin(),x.end());F f;
        for(auto&y:x){
            bool dom=false;for(auto&a:f)if(below(a,y)){dom=true;break;}
            if(!dom)f.push_back(y);
        }
        return f;
    }
    void orbit(W w,F f){
        gens.push_back(refs.size());set<W> seen;
        for(int j=0;j<(int)perms.size();j++){
            auto p=perms[j];W u;for(int a:w)u.push_back(pc[j][a]);
            if(!seen.insert(u).second)continue;
            F t;
            for(auto&x:f){
                S y{};
                for(int i=0;i<3;i++)for(int k=0;k<B[i];k++){
                    y.first[O[i]+k]=x.first[O[p[i]]+k];
                    y.second[O[i]+k]=x.second[O[p[i]]+k];
                }
                t.push_back(y);
            }
            add(move(u),move(t));
        }
    }
    bool run(Clock::time_point end){
        long long edges=0,witnesses=0;string status="closed";int depth=-1;
        for(int g=0;g<(int)gens.size();g++){
            int j=gens[g];
            if((int)words[j].size()!=depth){
                depth=words[j].size();
                cout<<"source depth "<<depth<<" at "<<edges<<" edges, "<<refs.size()<<" refs"<<endl;
            }
            if(depth>=55){status="depth limit";break;}
            for(int k=0;k<(int)cols.size();k++){
                if(Clock::now()>end){status="time limit";goto done;}
                F x=advance(refs[j],cols[k]);W w=words[j];w.push_back(k);
                if(x.empty()){
                    cout<<"EMPTY columns:";
                    for(int id:w){auto c=cols[id];cout<<" ("<<c[0]<<","<<c[1]<<","<<c[2]<<")";}
                    cout<<endl;status="empty";goto done;
                }
                int t=target(x);
                if(t<0){t=refs.size();orbit(w,pareto(x));}
                assert(covers(x,t));
                witnesses+=refs[t].size();edges++;
                for(int b=0;b<(strict?2:4);b++)fputc((t>>(8*b))&255,ft);
            }
        }
        done:
        map<int,int> hist;size_t total=0,mx=0;
        for(int i=0;i<(int)refs.size();i++){hist[words[i].size()]++;total+=refs[i].size();mx=max(mx,refs[i].size());}
        cout<<status<<" edges "<<edges<<" witnesses "<<witnesses<<" gens "<<gens.size()
            <<" refs "<<refs.size()<<" total states "<<total<<" max "<<mx<<" depth histogram";
        for(auto [d,n]:hist)cout<<" "<<d<<":"<<n;
        cout<<endl;
        return status=="closed";
    }
};
int main(int argc,char**argv){
    auto end=Clock::now()+chrono::seconds(atoi(argv[1]));
    cout<<"322: original componentwise (D,Q) order"<<endl;
    {Engine a({3,2,2},true,"322");if(!a.run(end))return 0;}
    // For 333, keep actual pairs and the exact Q guard, but simulate
    // using D alone: D order is preserved for every future assignment,
    // and D<=3 is equivalent to passing the projected guard.
    cout<<"333: exact continuation order on D"<<endl;
    Engine b({3,3,3},false,"333");b.run(end);
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
assert compiler, "no C++ compiler"
with tempfile.TemporaryDirectory(prefix="tier_closure_") as tmp:
    p = Path(tmp)
    (p/"closure.cc").write_text(src)
    subprocess.run([compiler, "-O3", "-std=c++17", "closure.cc", "-o", "closure"],
                   cwd=p, check=True)
    subprocess.run([str(p/"closure"), "259"], cwd=p, check=True)
    for f in sorted([*p.glob("*.words"), *p.glob("*.targets")]):
        print(f.name, "SHA256", hashlib.sha256(f.read_bytes()).hexdigest())
```
