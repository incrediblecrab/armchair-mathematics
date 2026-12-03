```python
from itertools import permutations
from collections import Counter, defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Finish the five outstanding cases of the single 270-case cover.
# Among all maximal-score quartets and fifth rows, choose the attachment
# (sum of four further edge weights) maximal. This tie-break is global.
cases = [(197,160,(0,453,963,1020)), (202,153,(0,117,1011,1020)),
         (221,104,(0,205,963,1020)), (243,48,(0,621,910,1008)),
         (244,48,(0,182,910,1008))]
F = 2047
def norm(x): return (x ^ F if x & 1 else x) >> 1
def light(x): return x if x.bit_count() <= 5 else F ^ x
def sig(rr):
    result = defaultdict(list)
    for j in range(11):
        result[tuple((x >> j) & 1 for x in rr)].append(j)
    return result
def minima(rr):
    phys = [x << 1 for x in rr]
    src = sig([light(x) for x in phys[1:]])
    generators = set()
    for js in src.values():
        for i,j in zip(js,js[1:]):
            p = list(range(11)); p[i],p[j] = p[j],p[i]
            generators.add((tuple(p),0))
    for targets in permutations(phys):
        t = targets[0]; dst = sig([light(x ^ t) for x in targets[1:]])
        if {v:len(z) for v,z in src.items()} != {v:len(z) for v,z in dst.items()}:
            continue
        p = list(range(11))
        for v,js in src.items():
            for i,j in zip(js,dst[v]): p[i]=j
        generators.add((tuple(p),t))
    parent = list(range(1024))
    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x=parent[x]
        return x
    for p,t in generators:
        table=[0]*1024
        for x in range(1,1024):
            bit=x&-x
            table[x]=table[x^bit] ^ (1<<p[bit.bit_length()])
        fun=[norm(y^t) for y in table]
        assert {fun[x] for x in rr} == set(rr)
        for x,y in enumerate(fun):
            a,b=root(x),root(y); parent[max(a,b)] = min(a,b)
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
E edge[1024]; B base,inc4[1024],inc5[1024]; Set adj[1024];
int row[13],weight[1024][1024],*ds[13],tri[13][13][13],word[1024],rep[1024];
int target,attach,lev,win;
struct Triple{int i,j,k;};
vector<Triple> equal4[13];
long long nodes,tests,started,finished,colors;
bool timed;
chrono::steady_clock::time_point deadline;

inline void add(B &s,const E &e){
    for(int i=0;i<13;i++){
        s.b[i]|=s.a[i]&e.a[i];s.a[i]|=e.a[i];
        s.d[i]|=s.c[i]&e.c[i];s.c[i]|=e.c[i];
    }
}
inline void merge(B &s,const B &t){
    for(int i=0;i<13;i++){
        s.b[i]|=t.b[i]|(s.a[i]&t.a[i]);s.a[i]|=t.a[i];
        s.d[i]|=t.d[i]|(s.c[i]&t.c[i]);s.c[i]|=t.c[i];
    }
}
inline bool valid(const B &s){
    U u=0;for(int i=0;i<13;i++)u|=s.b[i]&s.d[i];return !u;
}
void setup(){
    int j=0,wt[]={0,4096,512,64,1,8};
    for(int x=0;x<1024;x++)for(int y=0;y<1024;y++){
        int d=__builtin_popcount((unsigned)(x^y));weight[x][y]=wt[min(d,11-d)];
    }
    for(int s=0;s<2048;s++){
        int h=__builtin_popcount((unsigned)s);if(h!=4&&h!=5)continue;
        int i=j/64,t=s^2047;U bit=U(1)<<(j%64);
        if(h==4)base.b[i]|=bit;
        for(int x=0;x<1024;x++){
            int v=x<<1;
            if((v&s)==0 || (v&s)==s)edge[x].a[i]|=bit;
            if((v&t)==0 || (v&t)==t)edge[x].c[i]|=bit;
        }j++;
    }
}
bool push(int x){
    int l=lev;row[l]=x;ds[l]=weight[x];equal4[l].clear();
    for(int i=0;i<l;i++)for(int j=0;j<i;j++){
        tri[l][i][j]=target-ds[l][row[i]]-ds[l][row[j]]-ds[i][row[j]];
        for(int k=0;k<j;k++){
            if(ds[k][x]+ds[j][x]+ds[i][x]!=tri[i][j][k])continue;
            equal4[l].push_back({i,j,k});
            if(l>=4)for(int e=0;e<l;e++)if(e!=i && e!=j && e!=k){
                int y=row[e];
                if(ds[l][y]+ds[i][y]+ds[j][y]+ds[k][y]>attach)return false;
            }
        }
    }
    lev++;return true;
}
bool ranks(int x,int lo,bool fifth){
    for(int i=max(2,lo);i<lev;i++){
        int a=ds[i][x];
        for(int j=1;j<i;j++){
            int b=a+ds[j][x];
            for(int k=0;k<j;k++)if(b+ds[k][x]>tri[i][j][k])return false;
        }
        if(fifth)for(auto t:equal4[i])
            if(a+ds[t.i][x]+ds[t.j][x]+ds[t.k][x]>attach)return false;
    }
    return true;
}
int light(int x){int v=x<<1;return __builtin_popcount((unsigned)v)<=5?v:(v^2047);}
bool first6(int x){
    int v=light(x),occupied[16]{};
    for(int j=0;j<11;j++){
        int h=0;
        for(int i=1;i<=4;i++)h=h*2+(((row[i]<<1)>>j)&1);
        if(v&(1<<j)){if(occupied[h])return false;}else occupied[h]=1;
    }return true;
}
bool extend(B &s,int x){
    merge(s,inc5[x]);for(int i=5;i<lev;i++)add(s,edge[row[i]^x]);tests++;
    return valid(s);
}
bool enoughcolors(Set rem,int need,int words){
    for(int c=1;c<need;c++){
        Set available=rem;
        for(int j=0;j<words;j++)while(available[j]){
            int k=__builtin_ctzll(available[j]),idx=64*j+k;U bit=U(1)<<k;
            rem[j]^=bit;available[j]^=bit;
            for(int z=j;z<words;z++)available[z]&=~adj[idx][z];
        }
        U any=0;for(int j=0;j<words;j++)any|=rem[j];
        if(!any){colors++;return false;}
    }return true;
}
void search(const B &s,Set cand,int words){
    if(timed||win)return;
    if((++nodes&1023)==0 && chrono::steady_clock::now()>=deadline){timed=true;return;}
    int n=0,need=13-lev;
    for(int j=0;j<words;j++){
        U z=cand[j];
        while(z){
            int h=__builtin_ctzll(z),x=word[64*j+h];U bit=U(1)<<h;z-=bit;
            B t=s;
            if(!extend(t,x)||(lev>5&&!ranks(x,lev-1,true))){cand[j]-=bit;continue;}
            if(need==1){row[12]=x;win=1;return;}n++;
        }
    }
    if(n<need || (need>=3 && n<100 && !enoughcolors(cand,need,words)))return;
    for(int j=0;j<words;j++)while(cand[j]){
        if(n--<need||timed||win)return;
        int idx=64*j+__builtin_ctzll(cand[j]),x=word[idx];cand[j]&=cand[j]-1;
        if(lev==5&&!first6(x))continue;
        Set next{};int cnt=0;
        for(int k=j;k<words;k++){next[k]=cand[k]&adj[idx][k];cnt+=__builtin_popcountll(next[k]);}
        if(cnt<need-1)continue;
        B t=s;extend(t,x);if(!push(x))continue;search(t,next,words);lev--;
    }
}
void job(int id,int ms){
    B b=base;for(int i=0;i<4;i++)for(int j=0;j<i;j++)add(b,edge[row[i]^row[j]]);
    if(!valid(b)){printf("INVALID %d\n",id);return;}
    vector<int> allowed;
    int su[1024]{};
    for(int x=0;x<1024;x++){
        bool old=false;
        for(int i=0;i<4;i++){su[x]+=ds[i][x];old|=x==row[i];}
        if(old||!ranks(x,0,false))continue;
        inc4[x]=B{};for(int i=0;i<4;i++)add(inc4[x],edge[x^row[i]]);
        B t=b;merge(t,inc4[x]);if(valid(t))allowed.push_back(x);
    }
    vector<int> roots;
    for(int x:allowed)if(rep[x])roots.push_back(x);
    sort(roots.begin(),roots.end(),[&](int a,int b){return su[a]!=su[b]?su[a]>su[b]:a<b;});
    deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);
    nodes=tests=started=finished=colors=0;timed=false;
    for(int z:roots){
        if(chrono::steady_clock::now()>=deadline){timed=true;break;}
        started++;attach=su[z];if(!push(z)){finished++;continue;}
        B bz=b;merge(bz,inc4[z]);
        vector<pair<array<int,2>,int>> order;
        for(int x:allowed){
            if(x==z || su[x]>attach || !ranks(x,2,true))continue;
            inc5[x]=inc4[x];add(inc5[x],edge[x^z]);
            B t=bz;merge(t,inc5[x]);if(valid(t))order.push_back({{-su[x]-weight[z][x],light(x)},x});
        }
        sort(order.begin(),order.end());
        int n=order.size();Set cand{};
        for(int i=0;i<n;i++){word[i]=order[i].second;adj[i]=Set{};cand[i/64]|=U(1)<<(i%64);}
        for(int i=0;i<n;i++){
            int x=word[i];B t=bz;merge(t,inc5[x]);if(!push(x))continue;
            for(int j=0;j<i;j++){
                int y=word[j];if(!ranks(y,5,true))continue;
                B u=t;merge(u,inc5[y]);add(u,edge[x^y]);if(!valid(u))continue;
                adj[i][j/64]|=U(1)<<(j%64);adj[j][i/64]|=U(1)<<(i%64);
            }lev--;
        }
        search(bz,cand,(n+63)/64);lev--;if(win||timed)break;finished++;
    }
    printf("shape %d score %d candidates %zu fifth_orbits %zu finished %lld nodes %lld tests %lld coloring_prunes %lld %s\n",
           id,target,allowed.size(),roots.size(),finished,nodes,tests,colors,win?"WITNESS":timed?"cutoff":"exhausted");
    fflush(stdout);
}
int main(){
    setup();int id,ms,x;
    while(scanf("%d%d%d",&id,&target,&ms)==3){
        lev=0;for(int i=0;i<4;i++){if(scanf("%d",&x)!=1 || !push(x))return 2;}
        for(int &v:rep)if(scanf("%d",&v)!=1)return 2;
        job(id,ms);if(win)break;
    }
    if(win){printf("ROWS");for(int x:row)printf(" %d",x<<1);printf("\n");}
}
'''
with TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-march=native","-std=c++17",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    data=[" ".join(map(str,(i,s,47000,*rr,*minima(rr)))) for i,s,rr in cases]
    out=subprocess.check_output([str(p/"s")],input="\n".join(data)+"\n",text=True,timeout=255)
print(out,end="")
for line in out.splitlines():
    if line.startswith("ROWS "):
        rows=list(map(int,line.split()[1:]))
        h=Counter()
        for s in range(0,2048,2):
            def coll(t):
                bins=Counter(min(x&t,(~x)&t) for x in rows)
                return sum(n*(n-1)//2 for n in bins.values())
            h[min(coll(s),coll(F^s))]+=1
        print("rows:",rows,"independent histogram:",sorted(h.items()))
        assert len(rows)==len(set(rows))==13 and max(h)<=1
```
