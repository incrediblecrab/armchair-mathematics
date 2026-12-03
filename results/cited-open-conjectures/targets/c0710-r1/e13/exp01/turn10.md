```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

F = 2047
def norm(x):
    return ((x ^ F) if x & 1 else x) >> 1
def dist(x,y):
    d = (x ^ y).bit_count()
    return min(d,11-d)
def columns(rr):
    return [sum(((x >> j) & 1) << i for i,x in enumerate(rr)) for j in range(11)]

five = [x for x in range(2048) if x.bit_count()==5]
seeds = {1:[()]}
for k in range(2,7):
    m = k-1
    maps = [[sum(((v>>i)&1)<<pi[i] for i in range(m)) for v in range(1<<m)]
            for pi in permutations(range(m))]
    seen, rrout = set(), []
    for r in seeds[k-1]:
        for x in five:
            if any((y&x).bit_count()!=2 for y in r): continue
            rr=r+(x,)
            key=tuple(sorted(columns(rr)))
            if key in seen: continue
            rrout.append(rr)
            seen.update(tuple(sorted(mp[v] for v in key)) for mp in maps)
    seeds[k]=rrout

def orbit_minima(r):
    # Isometries stabilizing the entire unordered seed, including ones
    # that move the zero row. Equal-pattern column swaps generate the kernel.
    full=(0,)+r
    src=defaultdict(list)
    for j,v in enumerate(columns(r)): src[v].append(j)
    gens=set()
    for js in src.values():
        for i,j in zip(js,js[1:]):
            pm=list(range(11))
            pm[i],pm[j]=pm[j],pm[i]
            gens.add((tuple(pm),0))
    for target in permutations(full):
        t=target[0]
        dest=[x^t for x in target[1:]]
        dest=[x if x.bit_count()==5 else F^x for x in dest]
        dst=defaultdict(list)
        for j,v in enumerate(columns(dest)): dst[v].append(j)
        if {v:len(js) for v,js in src.items()}!={v:len(js) for v,js in dst.items()}:
            continue
        pm=list(range(11))
        for v,js in src.items():
            for i,j in zip(js,dst[v]): pm[i]=j
        gens.add((tuple(pm),t))
    ds=list(range(1024))
    def root(x):
        while x!=ds[x]:
            ds[x]=ds[ds[x]]
            x=ds[x]
        return x
    for pm,t in gens:
        trans=[0]*1024
        for x in range(1,1024):
            bit=x&-x
            trans[x]=trans[x-bit]^(1<<pm[bit.bit_length()])
        move=[norm(y^t) for y in trans]
        assert {move[norm(y)] for y in full}==set(map(norm,full))
        for x,y in enumerate(move):
            a,b=root(x),root(y)
            if a!=b: ds[max(a,b)]=min(a,b)
    return [int(root(x)==x) for x in range(1024)]

src=r'''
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
using Set=array<U,16>;
E edge[1024]; B base,inc[1024];
Set adj[1024];int word[1024],rep[1024],k,limitclique;
vector<int> seed,extra,answer;
long long visits,tests;
bool timed;
chrono::steady_clock::time_point deadline;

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
int dist(int x,int y){
    int d=__builtin_popcount((unsigned)(x^y));return min(d,11-d);
}
// For each subset of the added rows which is already a clique,
// cache its size and its common neighbors inside the orthogonal seed.
struct Cq {int mask,ns;};
vector<Cq> qs[10];
int neighbors[1024], common[1024];
bool cqstep(int x,int lev,bool save){
    int nm=0;
    for(int i=0;i<lev;i++)if(dist(extra[i],x)==5)nm|=1<<i;
    int bit=1<<lev;
    if(save)qs[lev+1]=qs[lev];
    for(Cq t:qs[lev])if((t.mask&nm)==t.mask){
        int ns=t.ns&neighbors[x];
        if(__builtin_popcount((unsigned)t.mask)+1+__builtin_popcount((unsigned)ns)>limitclique)return false;
        if(save)qs[lev+1].push_back({t.mask|bit,ns});
    }
    return true;
}
void search(const B &s,Set cand,int need){
    if(timed||!answer.empty())return;
    if((++visits&511)==0 && chrono::steady_clock::now()>=deadline){timed=true;return;}
    int n=0,lev=extra.size();
    for(int j=0;j<16;j++){
        U w=cand[j];
        while(w){
            int h=__builtin_ctzll(w),idx=64*j+h,x=word[idx];U bit=U(1)<<h;w-=bit;
            B t=s;
            if(!extend(t,x)||!cqstep(x,lev,false)){cand[j]-=bit;continue;}
            if(need==1){
                answer=seed;answer.insert(answer.end(),extra.begin(),extra.end());
                answer.push_back(x);return;
            }
            n++;
        }
    }
    if(n<need)return;
    for(int j=0;j<16;j++)while(cand[j]){
        if(n--<need||timed||!answer.empty())return;
        int idx=64*j+__builtin_ctzll(cand[j]),x=word[idx];cand[j]&=cand[j]-1;
        if(lev==0&&!rep[x])continue;
        Set next{};int cnt=0;
        for(int z=j;z<16;z++){next[z]=cand[z]&adj[idx][z];cnt+=__builtin_popcountll(next[z]);}
        if(cnt<need-1)continue;
        B t=s;extend(t,x);
        if(!cqstep(x,lev,true))continue;
        extra.push_back(x);search(t,next,need-1);extra.pop_back();
    }
}
void job(int id,int ms){
    B b=base;for(int i=0;i<k;i++)for(int j=0;j<i;j++)add(b,edge[seed[i]^seed[j]]);
    if(!valid(b)){printf("INVALID %d %d\n",id,k);return;}
    vector<pair<array<int,7>,int>> order;
    for(int x=0;x<1024;x++){
        if(find(seed.begin(),seed.end(),x)!=seed.end())continue;
        inc[x]=B{};neighbors[x]=0;array<int,7> key{};
        for(int i=0;i<k;i++){
            int d=dist(x,seed[i]);
            key[d]--; if(d==5)neighbors[x]|=1<<i;
            add(inc[x],edge[x^seed[i]]);
        }
        if(__builtin_popcount((unsigned)neighbors[x])+1>limitclique)continue;
        B t=b;merge(t,inc[x]);if(valid(t)){key[6]=x;order.push_back({key,x});}
    }
    sort(order.begin(),order.end());
    int n=order.size();Set cand{};
    for(int i=0;i<n;i++){word[i]=order[i].second;adj[i]=Set{};cand[i/64]|=U(1)<<(i%64);}
    for(int i=0;i<n;i++){
        int x=word[i];B t=b;merge(t,inc[x]);
        for(int j=0;j<i;j++){
            int y=word[j];B u=t;merge(u,inc[y]);add(u,edge[x^y]);
            if(!valid(u))continue;
            if(dist(x,y)==5 && 2+__builtin_popcount((unsigned)(neighbors[x]&neighbors[y]))>limitclique)continue;
            adj[i][j/64]|=U(1)<<(j%64);adj[j][i/64]|=U(1)<<(i%64);
        }
    }
    deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);
    visits=tests=0;timed=false;qs[0]={{0,(1<<k)-1}};
    search(b,cand,13-k);
    printf("JOB %d clique %d candidates %d nodes %lld tests %lld %s\n",id,k,n,visits,tests,
           !answer.empty()?"WITNESS":timed?"cutoff":"exhausted");fflush(stdout);
}
int main(){
    setup();int id,ms,x;
    while(scanf("%d%d%d%d",&id,&k,&limitclique,&ms)==4){
        seed.clear();for(int i=0;i<k;i++){if(scanf("%d",&x)!=1)return 2;seed.push_back(x);}
        for(int &v:rep)if(scanf("%d",&v)!=1)return 2;
        job(id,ms);if(!answer.empty())break;
    }
    if(!answer.empty()){printf("ROWS");for(int x:answer)printf(" %d",x<<1);printf("\n");}
}
'''
cc=next((shutil.which(x) for x in ("g++","clang++","c++") if shutil.which(x)),None)
if cc:
    with TemporaryDirectory() as td:
        p=Path(td)
        (p/"s.cpp").write_text(src)
        subprocess.run([cc,"-O3","-march=native","-std=c++17",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
        for k,upper,budget in [(6,13,12),(5,5,85),(4,4,126)]:
            jobs=[]
            for i,r in enumerate(seeds[k]):
                reps=orbit_minima(r)
                jobs.append(" ".join(map(str,(i,k,upper,1000*budget//len(seeds[k]),0,*map(norm,r),*reps))))
            out=subprocess.check_output([str(p/"s")],input="\n".join(jobs)+"\n",text=True,timeout=budget+12)
            print(out,end="",flush=True)
            wins=[line for line in out.splitlines() if line.startswith("ROWS ")]
            if wins:
                rows=list(map(int,wins[0].split()[1:]))
                hist=Counter()
                for s in range(0,2048,2):
                    def coll(t):
                        b=Counter(min(x&t,(~x)&t) for x in rows)
                        return sum(v*(v-1)//2 for v in b.values())
                    hist[min(coll(s),coll(F^s))]+=1
                assert len(rows)==len(set(rows))==13 and max(hist)<=1
                print("Independent sign-witness histogram:",sorted(hist.items()))
                break
else:
    print("No native compiler; maximum-clique branches not tested.")
```
