```python
from itertools import combinations, permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

source = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

template<int P> struct Search {
    static constexpr int B=2*P-1, offset=(B*B*B-1)/2, W=(P*P+P+64)/64;
    using Mask=std::array<std::uint64_t,W>;
    struct Node { int v; Mask mask; };

    std::array<unsigned short,B*B*B> lut{};
    std::array<int,P> chosen{};
    std::array<std::vector<Node>,P> tail;
    std::array<std::uint64_t,P+1> accepted{}, tested{};

    static int pack(int x,int y,int z) { return (x*B+y)*B+z; }
    static void add(Mask& m,int d) { m[d/64] |= std::uint64_t(1)<<(d%64); }
    static int weight(const Mask& m) {
        int n=0;
        for(auto w:m) n+=__builtin_popcountll(w);
        return n;
    }
    void visit(int k) {
        const auto& a=tail[k];
        int n=int(a.size());
        accepted[k+1]+=n;
        if(k+1==P) {
            for(const auto& v:a) {
                std::cout<<"SURVIVOR";
                for(int j=0;j<k;j++) std::cout<<" "<<chosen[j];
                std::cout<<" "<<v.v<<std::endl;
            }
            return;
        }
        tested[k+2]+=std::uint64_t(n)*(n-1)/2;
        for(int i=0;i+1<n;i++) {
            const auto v=a[i];
            auto& out=tail[k+1];
            out.clear();
            for(int j=i+1;j<n;j++) {
                const auto& u=a[j];
                Mask m;
                for(int h=0;h<W;h++) m[h]=v.mask[h]|u.mask[h];
                int s=weight(m);
                if(s>P) continue;
                int d=lut[offset+u.v-v.v];
                auto bit=std::uint64_t(1)<<(d%64);
                if(s==P && !(m[d/64]&bit)) continue;
                m[d/64]|=bit;
                out.push_back({u.v,m});
            }
            if(!out.empty()) {
                chosen[k]=v.v;
                visit(k+1);
            }
            if(P==17 && k==5 && (i+1)%1024==0) {
                std::cout<<"ROOTS "<<i+1<<"/"<<n<<" accepted[size 7..17]";
                for(int j=7;j<=P;j++) std::cout<<" "<<accepted[j];
                std::cout<<std::endl;
            }
        }
    }
    void run(int t) {
        std::array<int,P> inv{};
        for(int i=1;i<P;i++)
            for(int j=1;j<P;j++) if(i*j%P==1) inv[i]=j;
        for(int x=1-P;x<P;x++) for(int y=1-P;y<P;y++) for(int z=1-P;z<P;z++) {
            int a=(x+P)%P,b=(y+P)%P,c=(z+P)%P;
            if(a||b||c)
                lut[offset+pack(x,y,z)]=a ? (b*inv[a]%P)*P+c*inv[a]%P
                                         : b ? P*P+c*inv[b]%P : P*P+P;
        }
        chosen[0]=0; chosen[1]=B*B; chosen[2]=t*B*B; chosen[3]=B; chosen[4]=1;
        Mask base{};
        for(int i=0;i<5;i++) for(int j=0;j<i;j++)
            add(base,lut[offset+chosen[i]-chosen[j]]);
        assert(weight(base)==8);
        accepted[5]=1;
        for(int x=0;x<P;x++) for(int y=0;y<P;y++) for(int z=0;z<P;z++) {
            int v=pack(x,y,z);
            if(std::find(chosen.begin(),chosen.begin()+5,v)!=chosen.begin()+5) continue;
            tested[6]++;
            Mask m=base;
            for(int i=0;i<5;i++) add(m,lut[offset+v-chosen[i]]);
            if(weight(m)<=P) tail[5].push_back({v,m});
        }
        visit(5);
        std::cout<<"ACCEPTED";
        for(int j=5;j<=P;j++) std::cout<<" "<<accepted[j];
        std::cout<<"\nTESTED";
        for(int j=6;j<=P;j++) std::cout<<" "<<tested[j];
        std::cout<<std::endl;
    }
};
int main(int argc,char** argv) {
    if(argc!=3) return 1;
    int p=std::atoi(argv[1]), t=std::atoi(argv[2]);
    if(p==11) Search<11>().run(t);
    else if(p==13) Search<13>().run(t);
    else if(p==17) Search<17>().run(t);
    else return 1;
}
"""

def certify(p, t, packed):
    B = 2*p-1
    A = [(v//(B*B), (v//B)%B, v%B) for v in packed]
    assert len(A) == len(set(A)) == p
    assert all(0 <= u < p for a in A for u in a)
    assert A[:5] == [(0,0,0),(1,0,0),(t,0,0),(0,1,0),(0,0,1)]
    a,b,c = (A[i] for i in (1,3,4))
    det = sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
              for i in range(3)) % p
    dirs = set()
    for a,b in combinations(A,2):
        v = tuple((y-x)%p for x,y in zip(a,b))
        h = pow(next(u for u in v if u), -1, p)
        dirs.add(tuple(u*h%p for u in v))
    assert det == 1 and len(dirs) <= p
    print("CERTIFICATE", p, t, A, "frame det", det, "directions", sorted(dirs), flush=True)

previous = {
    (11,2): [1,100,1], (11,3): [1,110],
    (13,2): [1,2192,1650,248,56],
    (13,3): [1,2192,1551,74,11,1], (13,4): [1,2192,1501,34,11,1],
}

with TemporaryDirectory() as tmp:
    src, exe = Path(tmp)/"search.cpp", Path(tmp)/"search"
    src.write_text(source)
    cxx = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if not cxx:
        print("No C++ compiler available for the accelerated enumeration.", flush=True)
    else:
        subprocess.run([cxx,"-std=c++17","-O3","-march=native",str(src),"-o",str(exe)],check=True)
        for p in (11,13,17):
            orbits = sorted({tuple(sorted({(c-a)*pow((b-a)%p,-1,p)%p
                                          for a,b,c in permutations((0,1,t))}))
                             for t in range(2,p)})
            assert sorted(x for orbit in orbits for x in orbit) == list(range(2,p))
            for orbit in orbits:
                t = orbit[0]
                print("p",p,"t",t,"orbit",orbit,flush=True)
                accepted = None
                with subprocess.Popen([str(exe),str(p),str(t)],text=True,stdout=subprocess.PIPE) as proc:
                    for line in proc.stdout:
                        tag,*values = line.split()
                        if tag == "SURVIVOR":
                            certify(p,t,list(map(int,values)))
                        else:
                            print(line.rstrip(),flush=True)
                            if tag == "ACCEPTED":
                                accepted = list(map(int,values))
                    assert proc.wait() == 0
                assert accepted is not None and len(accepted) == p-4
                if (p,t) in previous:
                    old = previous[p,t]
                    assert accepted == old+[0]*(p-4-len(old))
                print("completions",accepted[-1],flush=True)
```
