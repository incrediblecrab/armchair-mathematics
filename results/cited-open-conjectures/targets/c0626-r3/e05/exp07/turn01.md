```python
import os, shutil, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="egz13_"))
print("work:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U = uint64_t;
using I = long long;

// A 15-selection z over F_3 with 3z <= x contributes to H(0,0)
// for EVERY spanning tree. Enumerate these witnesses once per support.
struct Kernel {
    int a[6][13]{}, piv[6]{}, freecol[13]{}, rank=0, nf=0;
    explicit Kernel(const vector<int>& edges) {
        for(int i=0;i<13;i++) {
            int r=edges[i]/6,c=edges[i]%6;
            a[0][i]=1;
            a[1+r/2][i]=1+r%2;
            a[3+c/2][i]=1+c%2;
        }
        for(int j=0;j<13;j++) {
            int h=rank;
            while(h<6 && !a[h][j]) ++h;
            if(h==6) {freecol[nf++]=j; continue;}
            swap(a[h],a[rank]);
            int inv=a[rank][j];
            for(int &v:a[rank]) v=v*inv%3;
            for(int i=0;i<6;i++) if(i!=rank && a[i][j]) {
                int t=3-a[i][j];
                for(int k=0;k<13;k++) a[i][k]=(a[i][k]+t*a[rank][k])%3;
            }
            piv[rank++]=j;
        }
        assert(rank==6 && nf==7);
    }
    template<class F> void enumerate(F f) const {
        for(int code=0;code<2187;code++) {
            array<int,13> z{};
            int q=code,s=0;
            for(int k=0;k<nf;k++) {
                s+=(z[freecol[k]]=q%3);
                q/=3;
            }
            for(int i=0;i<rank;i++) {
                int t=0;
                for(int k=0;k<nf;k++) t+=a[i][freecol[k]]*z[freecol[k]];
                s+=(z[piv[i]]=(3-t%3)%3);
            }
            f(z,s);
        }
    }
};

bool connected(const vector<int>& e) {
    int p[10]; for(int i=0;i<10;i++) p[i]=i;
    auto root=[&](int i){while(i!=p[i]) i=p[i]; return i;};
    for(int v:e) p[root(v/6)]=root(4+v%6);
    for(int i=1;i<10;i++) if(root(i)!=root(0)) return false;
    return true;
}
vector<vector<int>> perms(int n) {
    vector<int> p(n); for(int i=0;i<n;i++) p[i]=i;
    vector<vector<int>> ans;
    do {
        bool ok=true;
        for(int i=0;i<n;i+=2) if((p[i]^1)!=p[i+1]) ok=false;
        if(ok) ans.push_back(p);
    } while(next_permutation(p.begin(),p.end()));
    return ans;
}

I profiles[7]{}, missing[7]{}, missTables[7]{}, tables[7]{}, orbitsHard[7]{};
I liftCount[7][14]{};
struct Search {
    U allow[13][2][35]{}, layer[7][35]{};
    int nw=0,nwit=0,orbit=0,first=7,best[13]{};
    int b[13];
    explicit Search(const vector<int>& e,int o):orbit(o) {
        fill(b,b+13,2);
        Kernel(e).enumerate([&](const array<int,13>& z,int s){
            if(s!=15) return;
            int k=nwit/64; U bit=U(1)<<(nwit++%64);
            layer[0][k]|=bit;
            for(int j=0;j<13;j++) {
                if(z[j]<=1) allow[j][1][k]|=bit;
                if(z[j]==0) allow[j][0][k]|=bit;
            }
        });
        nw=(nwit+63)/64;
    }
    void visit(int d,int lo,int zeros,bool hit) {
        profiles[d]+=orbit;
        I w=orbit*liftCount[d][zeros];
        tables[d]+=w;
        if(!hit) {
            missing[d]+=orbit; missTables[d]+=w;
            if(d<first) {first=d; copy(b,b+13,best);}
        }
        if(d==6) return;
        for(int i=lo;i<13;i++) if(b[i]) {
            --b[i];
            bool next=false;
            if(hit) {
                for(int k=0;k<nw;k++) {
                    U t=layer[d][k]&allow[i][b[i]][k];
                    layer[d+1][k]=t;
                    next|=(t!=0);
                }
            }
            visit(d+1,i,zeros+(b[i]==0),next);
            ++b[i];
        }
    }
};

int main() {
    // b=floor(x/3), d=26-sum(b). 0<=d<=6 is necessary.
    // Count lifts exactly, with x positive even when b=0.
    for(int d=0;d<=6;d++) for(int zeros=0;zeros<=13;zeros++) {
        I dp[27]{}; dp[0]=1;
        for(int i=0;i<13;i++) {
            I q[27]{};
            for(int s=0;s<=26;s++) for(int r=(i<zeros);r<=2 && s+r<=26;r++)
                q[s+r]+=dp[s];
            copy(q,q+27,dp);
        }
        liftCount[d][zeros]=dp[7+3*d];
    }
    auto R=perms(4),C=perms(6);
    vector<array<int,24>> group;
    for(auto &r:R) for(auto &c:C) {
        array<int,24> p{};
        for(int i=0;i<24;i++) p[i]=6*r[i/6]+c[i%6];
        group.push_back(p);
    }
    assert(group.size()==384);
    vector<unsigned char> seen(1<<24);
    FILE *out=fopen("hard.tsv","w"); assert(out);
    int reps=0,hard=0; I connectedSupports=0;
    for(int m=0;m<(1<<24);m++) {
        if(seen[m] || __builtin_popcount((unsigned)m)!=13) continue;
        vector<int> e;
        for(int j=0;j<24;j++) if(m>>j&1) e.push_back(j);
        int orbit=0;
        for(auto &p:group) {
            int im=0; for(int j:e) im|=1<<p[j];
            if(!seen[im]) {++orbit; seen[im]=1;}
        }
        if(!connected(e)) continue;
        ++reps; connectedSupports+=orbit;
        Search s(e,orbit);
        s.visit(0,0,0,s.nwit!=0);
        if(s.first!=7) {
            ++hard; ++orbitsHard[s.first];
            fprintf(out,"%d\t%d\t%d\t",m,orbit,s.first);
            for(int b:s.best) fprintf(out,"%d",b);
            fprintf(out,"\n");
        }
    }
    fclose(out);
    printf("connected support orbits %d, labelled supports %lld, orbits with misses %d\n",
           reps,connectedSupports,hard);
    puts("sum_b  labelled_floor_profiles  triple_filter_misses  labelled_85_tables  missed_85_tables  support_orbits_with_this_largest_missing_sum_b");
    for(int d=0;d<=6;d++) printf("%d %lld %lld %lld %lld %lld\n",
        26-d,profiles[d],missing[d],tables[d],missTables[d],orbitsHard[d]);
}
'''
(work / "triples.cpp").write_text(src)
cxx = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cxx:
    subprocess.run([cxx, "-O3", "-std=c++17", "triples.cpp", "-o", "triples"],
                   cwd=work, check=True)
    subprocess.run(["./triples"], cwd=work, check=True, timeout=265)
    with (work / "hard.tsv").open() as f:
        print("first misses (support bitmask, orbit size, deficit, b in row-major support order):")
        for _, line in zip(range(5), f):
            print(line.strip())
else:
    print("No C++ compiler; use NumPy kernel enumeration next.")
```
