```python
from pathlib import Path
import subprocess, shutil, time

work, = [d for d in Path(".").glob("flag35_*") if (d/"flags.hpp").is_file()]
code = r'''
#include "flags.hpp"
#include <set>
struct Layouts {
    Flags &f;
    vector<T> outer;
    Layouts(Flags &f):f(f) {
        for(int a=1;a<f.m;a++)for(int b=0;b<f.m;b++){
            T perm{};
            for(int j=0;j<f.m;j++)perm[j]=(a*j+b)%f.m;
            outer.push_back(perm);
        }
    }
    // g gives the source position of each output row; a is the inner multiplier.
    using Sym=pair<int,T>;
    template<class Fun>
    void each(T t,Fun fn) const {
        vector<int> autos;
        for(int a=1;a<f.p;a++){
            T s{};
            for(int j=0;j<f.m;j++)s[j]=f.ma[a][t[j]];
            sort(s.begin(),s.begin()+f.m);
            if(s==t)autos.push_back(a);
        }
        vector<Sym> stabilizer;
        do {
            stabilizer.clear();
            bool least=true;
            for(int a:autos){
                T s{};
                for(int j=0;j<f.m;j++)s[j]=f.ma[a][t[j]];
                for(auto &g:outer){
                    int j=0;
                    while(j<f.m && s[g[j]]==t[j])j++;
                    if(j==f.m)stabilizer.emplace_back(a,g);
                    else if(s[g[j]]<t[j]){least=false;break;}
                }
                if(!least)break;
            }
            if(least)fn(t,stabilizer);
        }while(next_permutation(t.begin(),t.begin()+f.m));
    }
};
'''
(work/"layouts.hpp").write_text(code)
bench = r'''
#include "layouts.hpp"
#include <unordered_set>
int main(int argc,char**argv){
    Flags f(atoi(argv[1]));Layouts layouts(f);
    int m=f.m,p=f.p;
    long long nlayout[3]{},nphase[3]{},orbit[3]{};
    long long calls[8]{},entries[8]{},sigs[8]{},bal[8]{};
    vector<int> core;
    f.multiset([&](const T&t){
        if(!f.canonical(t))return;
        int b=0,r=0,P=1;
        for(int j=0;j<m;j++){b+=f.sz[t[j]];r+=f.orb[t[j]]!=1;}
        if(b<4||b>25)return;
        for(int j=1;j<r;j++)P*=p;
        int state=f.sieve(t,core);
        int nl=0;
        layouts.each(t,[&](const T& s,const vector<Layouts::Sym>& stab){
            ++nl;
            nphase[state]+=P;
            // For a fixed normalized layout the stabilizer acts on the
            // quotient of r phase coordinates by the diagonal translations.
            // Count fixed quotient points by averaging the fixed *labeled*
            // phase counts over all p inner translations.
            long long fixsum=0;
            for(auto &ag:stab){
                int a=ag.first;
                auto &g=ag.second;
                int off[7]{};
                for(int j=0;j<m;j++)if(f.orb[s[j]]!=1){
                    int z=0;
                    for(int i=0;i<p;i++)if(f.reps[s[g[j]]]>>i&1)z|=1<<(a*i%p);
                    while(f.rot[f.reps[s[j]]][off[j]]!=z){off[j]++;assert(off[j]<p);}
                }
                for(int h=0;h<p;h++){
                    unsigned seen=0;int fixed=1;
                    for(int j=0;j<m;j++)if(f.orb[s[j]]!=1&&!(seen>>j&1)){
                        int u=j,A=1,B=0;
                        do {
                            seen|=1u<<u;
                            B=(B+A*(off[u]+h))%p;
                            A=A*a%p;u=g[u];
                        }while(u!=j);
                        // x_j = A*x_j+B (mod p).
                        if(A==1)fixed*=B==0?p:0;
                    }
                    fixsum+=fixed;
                }
            }
            int ord=p*int(stab.size());
            assert(fixsum%ord==0);
            orbit[state]+=fixsum/ord;
        });
        nlayout[state]+=nl;
        if(state==1){
            unordered_set<K> unique;
            for(int id:core){
                auto &e=f.edges[id];
                K key=0;int v=0;
                for(int j=0;j<m;j++){
                    int q=e.q[t[j]];key=(key<<p)|q;
                    v+=q!=0&&q!=f.F;
                }
                calls[v]+=(long long)P*nl;
                if(unique.insert(key).second){
                    entries[v]+=(long long)P*nl;
                    sigs[v]+=nl;
                    int factor=1;for(int j=1;j<v;j++)factor*=p;
                    bal[v]+=(long long)factor*nl;
                }
            }
        }
    });
    for(int s=0;s<3;s++)printf("p%d state%d layouts=%lld normalized phase words=%lld affine classes=%lld\n",
         p,s,nlayout[s],nphase[s],orbit[s]);
    assert(orbit[0]+orbit[1]+orbit[2]==40814320);
    assert(orbit[2]==(p==5?87810:1794841));
    puts("variable fibers; potential edge calls; after signature dedup; signatures; normalized variable-only truth-table entries");
    for(int v=0;v<=m;v++)printf("%d %lld %lld %lld %lld\n",v,calls[v],entries[v],sigs[v],bal[v]);
}
'''
(work/"bench.cpp").write_text(bench)
cc = shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3","bench.cpp","-o","bench"],cwd=work,check=True)
for p in (5,7):
    start=time.monotonic()
    subprocess.run(["./bench",str(p)],cwd=work,check=True)
    print("seconds:",round(time.monotonic()-start,2),flush=True)
```
