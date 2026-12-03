```python
from pathlib import Path
from itertools import combinations
from math import gcd, comb
from collections import Counter
import hashlib
import shutil
import subprocess
import tempfile

n = 35
full = (1 << n) - 1
def rot(x, t):
    return ((x << t) & full) | (x >> (n - t))

def direct(B):
    C = full ^ B
    c = C.bit_count()
    a = [C & rot(C, t) for t in range(1, n)]
    N1 = sum(1 << x.bit_count() for x in a)
    if 3*N1 <= 2 << c:
        return N1, None, 0
    N2 = sum(1 << (x & y).bit_count() for x, y in combinations(a, 2))
    rs = [r for r in range(3, c+1)
          if r*N1 >= ((1 << c)+1)*(r-1)
          and r*N2 >= ((1 << c)+1)*comb(r-1, 2)]
    return N1, N2, max(rs, default=0)

def burnside():
    totals = [0]*36
    for u in range(1, 35):
        if gcd(u, 35) != 1:
            continue
        for t in range(35):
            seen = set()
            p = [1]+[0]*35
            for i in range(35):
                if i in seen:
                    continue
                j, d = i, 0
                while j not in seen:
                    seen.add(j)
                    d += 1
                    j = (u*j+t) % 35
                for k in range(35, d-1, -1):
                    p[k] += p[k-d]
            totals = [a+b for a,b in zip(totals,p)]
    assert all(x % 840 == 0 for x in totals)
    return [x//840 for x in totals]

expected = burnside()
print("All affine classes, b=8..25:", expected[8:26], flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <utility>
#include <vector>
using namespace std;
using U = uint64_t;
const U F=(U(1)<<35)-1;
int pc(U x){return __builtin_popcountll(x);}
U rot(U x,int s){return ((x<<s)&F)|(x>>(35-s));}

int P[42][128], typ[128], wt[128], T, target;
vector<int> orb[128], tobase[128];
vector<pair<int,int>> choice[256][128];
vector<array<int,5>> rows, symm;
int ty[5], ords[5], val[5];
U bits[5][128];
vector<pair<int,int>> tri;
U total[36], pass1[36], pass2[36], hist[36][36];
ofstream out;

void setup(){
    int g=0;
    for(int a=1;a<7;a++)for(int h=0;h<7;h++,g++)
        for(int x=0;x<128;x++)for(int k=0;k<7;k++)
            if((x>>k)&1)P[g][x]|=1<<((a*k+h)%7);
    fill(typ,typ+128,-1);
    for(int x=0;x<128;x++)if(typ[x]<0){
        for(g=0;g<42;g++)typ[P[g][x]]=T;
        wt[T++]=pc(x);
    }
    for(int x=0;x<128;x++)orb[typ[x]].push_back(x);
    for(int x=0;x<128;x++)for(g=0;g<42;g++)
        if(P[g][x]==orb[typ[x]][0])tobase[x].push_back(g);
    U all=(U(1)<<42)-1;
    vector<U> sub{all};
    map<U,int> id{{all,0}};
    for(size_t h=0;h<sub.size();h++){
        U G=sub[h];
        for(int t=0;t<T;t++)for(int x:orb[t]){
            U stabilizer=0;
            bool least=true;
            for(U q=G;q;q&=q-1){
                int z=__builtin_ctzll(q);
                if(P[z][x]<x){least=false;break;}
                if(P[z][x]==x)stabilizer|=U(1)<<z;
            }
            if(!least)continue;
            if(!id.count(stabilizer)){
                assert(sub.size()<256);
                id[stabilizer]=int(sub.size());
                sub.push_back(stabilizer);
            }
            choice[h][t].push_back({x,id.at(stabilizer)});
        }
    }
    for(int a=1;a<5;a++)for(int h=0;h<5;h++){
        array<int,5> p;
        for(int j=0;j<5;j++)p[j]=(a*j+h)%5;
        rows.push_back(p);
    }
    for(int j=0;j<5;j++)for(int x=0;x<128;x++)for(int i=j;i<35;i+=5)
        if((x>>(i%7))&1)bits[j][x]|=U(1)<<i;
    for(int u=1;u<35;u++)for(int v=u+1;v<35;v++){
        pair<int,int> p{u,v};
        if(p<=make_pair(v-u,35-u) && p<=make_pair(35-v,35+u-v))
            tri.push_back(p);
    }
    assert(tri.size()==187);
}

void evaluate(U B,int b,int m,U y){
    total[b]++;
    int c=35-b;
    U star=U(1)<<c, N1=y<<(c-m);
    if(3*N1<=2*star)return;
    pass1[b]++;
    U C=F^B,I[35],N2=0;
    for(int u=1;u<35;u++)I[u]=C&rot(C,u);
    for(auto [u,v]:tri)N2+=U(1)<<pc(I[u]&I[v]);
    N2*=3;
    if(3*N2<=star)return;
    pass2[b]++;
    int last=0;
    for(int r=3;r<=c;r++){
        if(r*N1<(star+1)*(r-1) || r*N2<(star+1)*((r-1)*(r-2)/2))break;
        last=r;
    }
    hist[b][last]++;
    if(last)out<<B<<' '<<N1<<' '<<N2<<' '<<last<<'\n';
}

void leaf(U x){
    int p=ords[0];
    for(auto &s:symm)for(int g:tobase[val[s[p]]]){
        for(int h=1;h<5;h++){
            int i=ords[h], z=P[g][val[s[i]]];
            if(z<val[i])return;
            if(z>val[i])break;
        }
    }
    U y=0;
    for(int t=1;t<=17;t++)y+=U(1)<<pc(x&rot(x,t));
    y*=2;
    evaluate(x,target,target,y);
    if(35-target<=25)evaluate(F^x,35-target,target,y);
}

void assignrows(int h,int group,U x){
    int j=ords[h];
    for(auto [v,k]:choice[group][ty[j]]){
        val[j]=v;
        U z=x|bits[j][v];
        if(h==4)leaf(z);else assignrows(h+1,k,z);
    }
}

void patterns(int d,int left){
    if(d<5){
        for(int t=0;t<T;t++)if(wt[t]<=left && left-wt[t]<=7*(4-d)){
            ty[d]=t;patterns(d+1,left-wt[t]);
        }
        return;
    }
    if(left)return;
    symm.clear();
    for(size_t k=1;k<rows.size();k++){
        const auto &s=rows[k];
        int i=0;
        while(i<5 && ty[s[i]]==ty[i])i++;
        if(i==5)symm.push_back(s);
        else if(ty[s[i]]<ty[i])return;
    }
    for(int j=0;j<5;j++)ords[j]=j;
    stable_sort(ords,ords+5,[](int a,int b){return orb[ty[a]].size()>orb[ty[b]].size();});
    assignrows(0,0,0);
}

void summary(int b){
    printf("ROW %d %llu %llu %llu",b,(unsigned long long)total[b],
           (unsigned long long)pass1[b],(unsigned long long)pass2[b]);
    for(int r=0;r<=35;r++)if(hist[b][r])
        printf(" %d:%llu",r,(unsigned long long)hist[b][r]);
    puts("");fflush(stdout);
}

int main(int argc,char**argv){
    assert(argc==2);
    out.open(argv[1]);assert(out);
    setup();
    for(target=8;target<=17;target++){
        patterns(0,target);
        summary(target);
        if(35-target<=25)summary(35-target);
        out.flush();
        assert(out);
    }
}
'''

cc = next((p for name in ("c++", "g++", "clang++") if (p := shutil.which(name))), None)
if cc is None:
    print("No native compiler; exact Python pilot (not an exhaustive class screen):")
    trial = [tuple(range(b)) for b in range(8,26)]
    trial += [(0,1,3,8,13,15,21,j) for j in (2,4,5,6,7,9,10,11,12,14)]
    for s in trial:
        print(s, direct(sum(1 << i for i in s)))
else:
    work = Path(tempfile.mkdtemp(prefix="moment35-", dir=".")).resolve()
    exe, data = work/"screen", work/"survivors.txt"
    print("Replay directory:", work, flush=True)
    subprocess.run([cc, "-std=c++17", "-O3", "-march=native", "-x", "c++", "-", "-o", str(exe)],
                   input=src, text=True, check=True)
    print("ROW b total N1-pass both-pass histogram-of-largest-feasible-r", flush=True)
    proc = subprocess.Popen([str(exe), str(data)], stdout=subprocess.PIPE, text=True)
    checked = set()
    for line in proc.stdout:
        print(line.rstrip(), flush=True)
        s = line.split()
        if s and s[0] == "ROW":
            b = int(s[1])
            assert int(s[2]) == expected[b], (b, s, expected[b])
            checked.add(b)
    assert proc.wait() == 0 and checked == set(range(8,26))
    digest = hashlib.sha256()
    by_b = Counter()
    samples = {}
    with data.open("rb") as f:
        for line in f:
            digest.update(line)
            B, a, d, r = map(int, line.split())
            b = B.bit_count()
            by_b[b] += 1
            if b not in samples:
                assert direct(B) == (a,d,r)
                samples[b] = (B,a,d,r)
    print("Saved feasible classes:", sum(by_b.values()), "SHA256:", digest.hexdigest())
    print("First survivor per size (B bitmask, N1, N2, max r):", sorted(samples.items()))
```
