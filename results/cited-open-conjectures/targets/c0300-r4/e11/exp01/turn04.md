```python
from pathlib import Path
import subprocess
import shutil
import time

work = Path("ht27native_mijxm5ud")
assert (work / "dual15.bin").is_file()
old = (work / "dual.cc").read_text()
header = old[:old.index("int main(")] + r'''
using U = unsigned long long;
inline U bit(int i) { return 1ULL<<i; }
inline U low(U m) { return m&-m; }
inline int ix(U m) { return __builtin_ctzll(m); }
inline int pc(U m) { return __builtin_popcountll(m); }
using Perm = array<B,40>;

struct Kernel {
    int n,m,nv,nt=0;
    int id[16][16]{}, eu[40]{},ev[40]{},pa[40]{},pb[40]{};
    U star[16]{}, touch[40]{}, clash[40]{}, triangles[8]{};
    vector<Perm> aut;
    Kernel(const string &packed) {
        nv=packed.size()/3; n=(nv+4)/2;
        T t=T::unpack(packed,n);
        m=0;
        fill(pa,pa+40,-1);
        for(int a=0;a<n;++a) for(int b=a+1;b<n;++b)
            if(t.adj[a]&(1u<<b)) {
                id[a][b]=id[b][a]=m;
                eu[m]=a; ev[m]=b;
                star[a]|=bit(m); star[b]|=bit(m++);
            }
        for(int v=0;v<nv;++v) for(int j=0;j<3;++j) {
            int e=id[(int)packed[3*v+j]][(int)packed[3*v+(j+1)%3]];
            if(pa[e]<0) pa[e]=v; else pb[e]=v;
        }
        for(int a=0;a<n;++a) if(t.deg[a]==3) {
            for(int j=0;j<nt;++j) if(triangles[j]&star[a]) abort();
            triangles[nt++]=star[a];
        }
        for(int e=0;e<m;++e) {
            int a=eu[e],b=ev[e];
            touch[e]=star[a]|star[b];
            clash[e]=touch[e]&~(bit(e)|bit(id[a][t.f[a][b]])|
                bit(id[a][t.r[a][b]])|bit(id[b][t.f[b][a]])|bit(id[b][t.r[b][a]]));
        }

        int tags[16], rt=1<<30, st=1<<30;
        for(int v=0;v<n;++v) rt=min(rt,tags[v]=t.tag(v));
        for(int v=0;v<n;++v) if(tags[v]==rt)
            for(Mask z=t.adj[v];z;z&=z-1) st=min(st,tags[ix(z)]);
        array<B,128> ref{};
        B reforder[16]{};
        int clen=n+2*m;
        for(int v=0;v<n;++v) if(tags[v]==rt)
            for(Mask z=t.adj[v];z;z&=z-1) {
                int w=ix(z);
                if(tags[w]!=st) continue;
                for(int s=0;s<2;++s) {
                    const auto &next=s?t.r:t.f;
                    B label[16],order[16],base[16];
                    memset(label,255,16); label[v]=0; order[0]=v; base[v]=w;
                    array<B,128> code{};
                    int count=1,h=0;
                    bool match=true;
                    for(int i=0;i<count && match;++i) {
                        int a=order[i],b=base[a], beg=h;
                        code[h++]=t.deg[a];
                        for(int j=0;j<t.deg[a];++j) {
                            if(label[b]==255) {
                                order[count]=b; label[b]=count++; base[b]=a;
                            }
                            code[h++]=label[b]; b=next[a][b];
                        }
                        if(!aut.empty() && memcmp(code.data()+beg,ref.data()+beg,h-beg))
                            match=false;
                    }
                    if(!match) continue;
                    if(h!=clen) abort();
                    if(aut.empty()) { ref=code; memcpy(reforder,order,n); }
                    B g[16]; for(int i=0;i<n;++i) g[reforder[i]]=order[i];
                    Perm p{};
                    for(int e=0;e<m;++e) p[e]=id[g[eu[e]]][g[ev[e]]];
                    aut.push_back(p);
                }
            }
        if(aut.empty()) abort();
    }
    bool representative(U singles,U doubles) const {
        for(size_t j=1;j<aut.size();++j) {
            U a=0,b=0;
            for(U z=singles;z;z&=z-1) a|=bit(aut[j][ix(z)]);
            if(a<singles) return false;
            if(a==singles) {
                for(U z=doubles;z;z&=z-1) b|=bit(aut[j][ix(z)]);
                if(b<doubles) return false;
            }
        }
        return true;
    }
};

struct Orbits {
    int count=0,cost[40]{};
    U block[40]{}, touch[40]{}, clash[40]{}, tri[8]{}, hits[40]{}, twice[40]{};
    U P=0,Q=0,bycost[41]{},faces;
    Orbits(const Kernel &k,const Perm &g) {
        faces=bit(k.nt)-1;
        U left=bit(k.m)-1;
        while(left) {
            int s=ix(left), e=s;
            do { block[count]|=bit(e); left^=bit(e); e=g[e]; } while(e!=s);
            ++count;
        }
        for(int i=0;i<count;++i) {
            U b=block[i], t=0,c=0;
            bool single=true,dbl=true;
            for(U z=b;z;z&=z-1) {
                int e=ix(z);
                t|=k.touch[e]; c|=k.clash[e];
                if(k.clash[e]&b) single=false;
                if((k.touch[e]&~bit(e))&b) dbl=false;
            }
            cost[i]=pc(b); bycost[cost[i]]|=bit(i);
            if(single) P|=bit(i);
            if(dbl) Q|=bit(i);
            for(int j=0;j<count;++j) {
                if(t&block[j]) touch[i]|=bit(j);
                if(c&block[j]) clash[i]|=bit(j);
            }
            for(int j=0;j<k.nt;++j) if(b&k.triangles[j]) {
                hits[i]|=bit(j); tri[j]|=bit(i);
                if(pc(b&k.triangles[j])>=2) twice[i]|=bit(j);
            }
        }
    }

    // need2 and need1 are disjoint masks of triangular faces still needing
    // two or one subdivisions, respectively. If a face is unsatisfied, split
    // on its first additional occupied edge orbit; choices elsewhere remain free.
    template<bool listing,class Fn>
    U visit(int d,U p,U q,U need2,U need1,U S,U D,Fn &fn) const {
        if(2*pc(need2)+pc(need1)>d) return 0;
        if(!d) {
            if constexpr(listing) fn(S,D);
            return 1;
        }
        if(!p) return 0;
        U choices=p;
        if(need2|need1) {
            choices&=tri[ix(need2|need1)];
        } else if constexpr(!listing) {
            U one=p&bycost[1];
            if(d==1) return pc(one);
            if(d==2) {
                U ans=pc(p&bycost[2])+pc(q&bycost[1]);
                while(one) {int i=ix(one); one&=one-1; ans+=pc(one&~clash[i]);}
                return ans;
            }
        }
        U ans=0;
        while(choices) {
            U b=low(choices); int i=ix(b);
            choices^=b; p^=b;
            bool db=q&b; q&=~b;
            if(cost[i]>d) continue;
            U h=hits[i];
            U n2=need2&~h, n1=(need1&~h)|(need2&h&~twice[i]);
            ans+=visit<listing>(d-cost[i],p&~clash[i],q&~touch[i],n2,n1,
                                S|block[i],D,fn);
            if(db && 2*cost[i]<=d)
                ans+=visit<listing>(d-2*cost[i],p&~touch[i],q&~touch[i],
                                    n2,need1&~h,S,D|block[i],fn);
        }
        return ans;
    }
    template<bool listing,class Fn>
    U run(int d,bool noCopy,Fn &fn) const {
        return visit<listing>(d,P,Q,noCopy?faces:0,noCopy?0:faces,0,0,fn);
    }
};
'''
(work / "placements.hpp").write_text(header)
src = r'''
#include "placements.hpp"
int main(int argc,char **argv) {
    if(argc!=4) return 1;
    string dir=argv[1];
    int lo=atoi(argv[2]),hi=atoi(argv[3]);
    auto start=chrono::steady_clock::now();
    for(int n=hi;n>=lo;--n) {
        int d=31-2*n, len=3*(2*n-4);
        ifstream input(dir+"/dual"+to_string(n)+".bin",ios::binary);
        ofstream stats(dir+"/counts"+to_string(n)+".bin",ios::binary);
        if(!input || !stats) return 2;
        string p(len,0);
        U total=0,nocopy=0,labeled=0,nk=0,positive=0,noncopykernels=0;
        U bytri[8][2]{};
        while(input.read(p.data(),len)) {
            Kernel k(p);
            U per[2]{};
            auto none=[](U,U){abort();};
            for(size_t j=0;j<k.aut.size();++j) {
                Orbits o(k,k.aut[j]);
                U a=o.run<false>(d,false,none);
                U b=!k.nt?a:(2*k.nt>d?0:o.run<false>(d,true,none));
                if(b>a) abort();
                per[0]+=a; per[1]+=b;
                if(!j) labeled+=a;
            }
            for(int j=0;j<2;++j) {
                if(per[j]%k.aut.size()) abort();
                per[j]/=k.aut.size();
                bytri[k.nt][j]+=per[j];
            }
            stats.write(reinterpret_cast<char*>(per),sizeof per);
            total+=per[0]; nocopy+=per[1]; positive+=(per[0]!=0);
            noncopykernels+=(per[1]!=0); ++nk;
        }
        if(!input.eof() || input.gcount()!=0 || !stats) return 3;
        cout<<"d="<<d<<" kernels="<<nk<<" with-candidates="<<positive
            <<" with-noncopy="<<noncopykernels<<" labeled-placements="<<labeled
            <<" classes="<<total<<" copy="<<total-nocopy<<" noncopy="<<nocopy
            <<" elapsed="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        cout<<"  triangular faces -> (classes,noncopy):";
        for(int i=0;i<8;++i) if(bytri[i][0])
            cout<<" "<<i<<":("<<bytri[i][0]<<","<<bytri[i][1]<<")";
        cout<<endl;
    }
}
'''
(work / "count.cc").write_text(src)
exe = str((work / "count").resolve())
cc = shutil.which("c++") or shutil.which("g++")
subprocess.run([cc,"-std=c++17","-O3","-march=native",
                str(work/"count.cc"),"-o",exe],check=True)
try:
    subprocess.run([exe,str(work), "9","15"],check=True,timeout=265)
except subprocess.TimeoutExpired:
    print("Census time limit: only completed level totals count.",flush=True)
```
