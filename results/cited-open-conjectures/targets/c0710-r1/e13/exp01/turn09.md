```python
from itertools import combinations, permutations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil, subprocess

# Classify all anchored folded-distance-five cliques, not just Paley
# submatrices. Translate one row to zero. Each other row then has a
# unique representative of weight five, and two such supports must
# intersect in exactly two points.
F = 2047
five = [x for x in range(2048) if x.bit_count() == 5]
def columns(rr):
    return tuple(sorted(sum(((x >> j) & 1) << i for i,x in enumerate(rr))
                        for j in range(11)))

seeds = {1: [()]}
for size in range(2, 9):
    seen = set()
    out = []
    m = size-1
    maps = []
    for pi in permutations(range(m)):
        mp = [0]*(1 << m)
        for i in range(1,1 << m):
            bit = i & -i
            mp[i] = mp[i-bit] | (1 << pi[bit.bit_length()-1])
        maps.append(mp)
    for rr in seeds[size-1]:
        for x in five:
            if not all((y & x).bit_count() == 2 for y in rr):
                continue
            r = rr+(x,)
            key = columns(r)
            if key in seen:
                continue
            out.append(r)
            for mp in maps:
                seen.add(tuple(sorted(mp[v] for v in key)))
    seeds[size] = out
    print("clique size", size, "rooted types", len(out),
          "column multisets for ordered nonzero rows", len(seen), flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint64_t;
struct E{U a[13]{},c[13]{};};
struct B{U a[13]{},b[13]{},c[13]{},d[13]{};};
E edge[1024]; B base,inc[1024];
U compatible[1024][16];
vector<int> seed,extra,answer;
long long visits,tests;
bool timeout_hit;
chrono::steady_clock::time_point deadline;

int norm(int v){return ((v&1)?(v^2047):v)>>1;}
void add(B &s,const E &e){
    for(int i=0;i<13;i++){
        s.b[i]|=s.a[i]&e.a[i];s.a[i]|=e.a[i];
        s.d[i]|=s.c[i]&e.c[i];s.c[i]|=e.c[i];
    }
}
void merge(B &s,const B &t){
    for(int i=0;i<13;i++){
        s.b[i]|=t.b[i]|(s.a[i]&t.a[i]);s.a[i]|=t.a[i];
        s.d[i]|=t.d[i]|(s.c[i]&t.c[i]);s.c[i]|=t.c[i];
    }
}
bool valid(const B &s){
    U u=0;for(int i=0;i<13;i++)u|=s.b[i]&s.d[i];return !u;
}
void setup(){
    int j=0;
    for(int s=0;s<2048;s++){
        int h=__builtin_popcount((unsigned)s);if(h!=4&&h!=5)continue;
        U bit=U(1)<<(j%64);int i=j/64,t=s^2047;
        if(h==4)base.b[i]|=bit;
        for(int x=0;x<1024;x++){
            int v=x<<1;
            if((v&s)==0 || (v&s)==s)edge[x].a[i]|=bit;
            if((v&t)==0 || (v&t)==t)edge[x].c[i]|=bit;
        }
        j++;
    }
}
bool extend(B &s,int x){
    merge(s,inc[x]);for(int y:extra)add(s,edge[x^y]);
    tests++; return valid(s);
}
using Set=array<U,16>;
void search(const B &s,Set cand,int need){
    if(timeout_hit || !answer.empty())return;
    if((++visits&1023)==0 && chrono::steady_clock::now()>=deadline){timeout_hit=true;return;}
    // Filter candidates against all currently selected pairs before branching.
    int n=0;
    for(int j=0;j<16;j++){
        U w=cand[j];
        while(w){
            int k=__builtin_ctzll(w),x=64*j+k;U bit=U(1)<<k;w-=bit;
            B t=s;
            if(!extend(t,x)){cand[j]-=bit;continue;}
            if(need==1){
                answer=seed;answer.insert(answer.end(),extra.begin(),extra.end());
                answer.push_back(x);return;
            }
            n++;
        }
    }
    if(n<need)return;
    for(int j=0;j<16;j++)while(cand[j]){
        if(n--<need || timeout_hit || !answer.empty())return;
        int k=__builtin_ctzll(cand[j]),x=64*j+k;cand[j]&=cand[j]-1;
        Set next{};int cnt=0;
        for(int z=j;z<16;z++){next[z]=cand[z]&compatible[x][z];cnt+=__builtin_popcountll(next[z]);}
        if(cnt<need-1)continue;
        B t=s;extend(t,x);extra.push_back(x);
        search(t,next,need-1);extra.pop_back();
    }
}
void job(int id,int seconds){
    B b=base;for(int i=0;i<(int)seed.size();i++)for(int j=0;j<i;j++)add(b,edge[seed[i]^seed[j]]);
    if(!valid(b)){printf("INVALID %d %zu\n",id,seed.size());return;}
    vector<int> allowed;
    for(int x=0;x<1024;x++){
        if(find(seed.begin(),seed.end(),x)!=seed.end())continue;
        inc[x]=B{};for(int y:seed)add(inc[x],edge[x^y]);
        B t=b;merge(t,inc[x]);if(valid(t))allowed.push_back(x);
    }
    for(auto &r:compatible)fill(r,r+16,0);
    for(int i=0;i<(int)allowed.size();i++){
        int x=allowed[i];B t=b;merge(t,inc[x]);
        for(int j=0;j<i;j++){
            int y=allowed[j];B u=t;merge(u,inc[y]);add(u,edge[x^y]);
            if(valid(u)){
                compatible[x][y/64]|=U(1)<<(y%64);
                compatible[y][x/64]|=U(1)<<(x%64);
            }
        }
    }
    Set cand{};for(int x:allowed)cand[x/64]|=U(1)<<(x%64);
    deadline=chrono::steady_clock::now()+chrono::milliseconds(seconds);
    visits=tests=0;timeout_hit=false;search(b,cand,13-seed.size());
    printf("JOB %d size %zu allowed %zu nodes %lld extension_tests %lld %s\n",
           id,seed.size(),allowed.size(),visits,tests,
           !answer.empty()?"WITNESS":timeout_hit?"cutoff":"exhausted");fflush(stdout);
}
int main(){
    setup();int id,n,ms,x;
    while(scanf("%d%d%d",&id,&n,&ms)==3){
        seed.clear();for(int i=0;i<n;i++){if(scanf("%d",&x)!=1)return 2;seed.push_back(norm(x));}
        job(id,ms);if(!answer.empty())break;
    }
    if(!answer.empty()){printf("ROWS");for(int x:answer)printf(" %d",x<<1);printf("\n");}
}
'''
cc = next((shutil.which(x) for x in ("g++","clang++","c++") if shutil.which(x)),None)
if cc:
    with TemporaryDirectory() as td:
        p = Path(td)
        (p/"s.cpp").write_text(src)
        subprocess.run([cc,"-O3","-march=native","-std=c++17",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
        for k,budget in [(8,45),(7,100),(6,60),(5,30)]:
            ms = max(50,int(1000*budget/len(seeds[k])))
            jobs = [" ".join(map(str,(i,k,ms,0,*rr))) for i,rr in enumerate(seeds[k])]
            out = subprocess.check_output([str(p/"s")],input="\n".join(jobs)+"\n",
                                          text=True,timeout=budget+15)
            lines = out.splitlines()
            tally = Counter(x.split()[-1] for x in lines if x.startswith("JOB"))
            print("rooted clique extension results",k,sorted(tally.items()),
                  "invalid seeds",sum(x.startswith("INVALID") for x in lines),
                  "total extension tests",sum(int(x.split()[-2]) for x in lines if x.startswith("JOB")),
                  flush=True)
            wins = [x for x in lines if x.startswith("ROWS ")]
            if wins:
                rows = list(map(int,wins[0].split()[1:]))
                hist=Counter()
                for s in range(0,2048,2):
                    def coll(t):
                        b=Counter(min(x&t,(~x)&t) for x in rows)
                        return sum(v*(v-1)//2 for v in b.values())
                    hist[min(coll(s),coll(F^s))]+=1
                assert len(rows)==len(set(rows))==13 and max(hist)<=1
                print("SIGN WITNESS:",rows,"independent histogram",sorted(hist.items()))
                break
else:
    print("No compiler for unrestricted extensions of clique seeds.")
```
