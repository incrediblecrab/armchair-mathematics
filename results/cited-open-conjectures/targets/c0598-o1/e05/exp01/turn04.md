```python
from itertools import permutations, combinations
from collections import Counter
from pathlib import Path
import tempfile, shutil, subprocess, time

start = time.monotonic()
P = list(permutations(range(5)))
G = [p for p in P if sum(a>b for a,b in combinations(p,2))%2 == 0]
ix = {p:i for i,p in enumerate(G)}
def mul(p,q): return tuple(p[t] for t in q)
def inv(p): return tuple(p.index(t) for t in range(5))
M = [[ix[mul(p,q)] for q in G] for p in G]
I = [r.index(0) for r in M]
pairs = sorted({tuple(sorted({i,I[i]})) for i in range(1,60)}, key=lambda z:(len(z),z))
var = {v:j for j,z in enumerate(pairs) for v in z}
aut = [[var[ix[mul(mul(p,G[z[0]]),inv(p))]] for z in pairs] for p in P]
def image(m,a):
    r=0
    while m:
        b=m&-m; r |= 1<<a[b.bit_length()-1]; m-=b
    return r
reps=[]; seen=set()
for iv in range(1<<15):
    if iv not in seen:
        orbit={image(iv,a) for a in aut}
        seen.update(orbit); reps.append((iv,len(orbit)))
reps.sort(key=lambda t:(t[0].bit_count(),t[0]))
assert sum(o for _,o in reps)==32768
tri=sorted({min(tuple(sorted(M[I[g]][x] for x in (0,i,j))) for g in (0,i,j))
            for i,j in combinations(range(1,60),2)})
rows=[[sum(1<<M[v][g] for g in z) for v in range(60)] for z in pairs]
diff=[[0 if u==v else 1<<var[M[I[u]][v]] for v in range(60)] for u in range(60)]
wit=[[diff[a][r]|diff[b][r]|diff[c][r] for r in range(60) if r not in (a,b,c)]
     for a,b,c in tri]

subs={frozenset([0])}; stack=list(subs)
while stack:
    H=stack.pop()
    for x in range(1,60):
        if x in H: continue
        gens=tuple(H)+(x,); K=set(H); q=list(H)
        while q:
            u=q.pop()
            for s in gens:
                v=M[u][s]
                if v not in K: K.add(v); q.append(v)
        K=frozenset(K)
        if K not in subs: subs.add(K); stack.append(K)
proper=[h for h in subs if len(h)<60]
gen=[sum(1<<j for j,z in enumerate(pairs) if z[0] not in H)
     for H in proper if not any(H<K for K in proper)]
assert (len(reps),len(gen),len(tri),len(pairs))==(396,21,577,37)
def init(x):
    if isinstance(x,(list,tuple)): return "{"+",".join(map(init,x))+"}"
    return str(x)+("ULL" if x>=2**31 else "")

src=r'''
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <utility>
#include <vector>
using U=uint64_t;
#include "data.h"
constexpr U F=(1ULL<<60)-1, IV=(1ULL<<15)-1, L=(1ULL<<22)-1;
constexpr int NW=1<<16;
int bt(U x){return __builtin_ctzll(x);}
int pc(U x){return __builtin_popcountll(x);}
U live[NW],on[64],off[64],tab[3][256][60],base[60],A[60],N[60];
U shift[60][8][256],dilate[8][256],s[60][60],q[60][60],p[60][60],h[60][60];
std::vector<std::pair<U,U>> seeds;
int path[6];
// Search the endpoint-rooted path tree. During seeding, collect chord masks
// only for paths using every connection variable in 'support'.
template<bool seed> bool dfs(int depth,U avail,U used,U chords,U support,std::vector<U>* ds){
    int v=path[depth-1]; U z=A[v]&avail, rest=avail&~N[v];
    if(!seed && depth==5){
        if(!z)return false;
        path[5]=bt(z); return true;
    }
    for(;z;z&=z-1){
        int w=bt(z); path[depth]=w;
        U e=0,d=0;
        if(seed){
            e=used|dif[v][w];d=chords;
            for(int j=0;j<depth-1;++j)d|=dif[path[j]][w];
        }
        if(depth==5){if(e==support)ds->push_back(d);}
        else if(dfs<seed>(depth+1,rest,e,d,support,ds))return true;
    }
    return false;
}
void seedmask(U m){
    for(int v=0;v<60;++v){
        U z=0;for(U x=m;x;x&=x-1)z|=row[bt(x)][v];
        A[v]=z;N[v]=z|(1ULL<<v);
    }
    std::vector<U> ds;
    dfs<true>(1,F^1,0,0,m,&ds);
    std::sort(ds.begin(),ds.end());ds.erase(std::unique(ds.begin(),ds.end()),ds.end());
    auto cmp=[](U a,U b){
        if(pc(a>>15)!=pc(b>>15))return pc(a>>15)<pc(b>>15);
        if(pc(a)!=pc(b))return pc(a)<pc(b);
        return a<b;
    };
    unsigned cap=pc(m)==2?100:32;
    if(ds.size()>cap){std::nth_element(ds.begin(),ds.begin()+cap,ds.end(),cmp);ds.resize(cap);}
    for(U d:ds)seeds.emplace_back(m,d);
}
void cut(unsigned e,unsigned d){
    assert(!(e&d));
    U keep=~(on[e&63]&off[d&63]);
    unsigned p=e>>6,free=(NW-1)&~((e|d)>>6),x=free;
    for(;;){live[p|x]&=keep;if(!x)break;x=(x-1)&free;}
}
void fill(unsigned m){
    for(int v=0;v<60;++v){
        A[v]=base[v]|tab[0][m&255][v]|tab[1][(m>>8)&255][v]|tab[2][m>>16][v];
        N[v]=A[v]|(1ULL<<v);
    }
}
void domcut(int t,unsigned iv,int first){
    std::vector<unsigned> req,mins;
    for(U w:wit[t])if(!(w&iv))req.push_back(w>>15);
    std::sort(req.begin(),req.end(),[](unsigned a,unsigned b){return pc(a)!=pc(b)?pc(a)<pc(b):a<b;});
    for(unsigned w:req){
        bool redundant=false;
        for(unsigned v:mins)if((v&w)==v){redundant=true;break;}
        if(!redundant)mins.push_back(w);
    }
    std::vector<std::pair<unsigned,U>> terms;
    for(unsigned w:mins)terms.emplace_back(w>>6,off[w&63]);
    for(int j=first;j<NW;++j)if(live[j]){
        U ok=0,old=live[j];
        for(auto [hi,lo]:terms)if(!(hi&j)){ok|=lo;if(!(old&~ok))break;}
        live[j]=old&ok;
    }
}
U perm(U x,const U lut[8][256]){
    U r=0;for(int k=0;k<8;++k){r|=lut[k][x&255];x>>=8;}return r;
}
bool game(U full,int &rounds){
    for(int b=0;b<60;++b)for(int c=0;c<60;++c)s[b][c]=F&~(N[0]|N[b]|N[c]);
    for(int k=0;k<8;++k)for(int x=1;x<256;++x){
        int i=8*k+bt(x);dilate[k][x]=dilate[k][x&(x-1)]|(i<60?N[i]:0);
    }
    rounds=0;std::vector<int> counts,starts;
    for(;;){
        int cnt=0,ini=0;bool all=true;
        for(int b=0;b<60;++b)for(int c=0;c<60;++c){
            int weight=(!b&&!c)?60:(!b||!c||b==c)?20:10;
            cnt+=weight*pc(s[b][c]);ini+=weight*bool(s[b][c]);
            if(!s[b][c])all=false;
            q[b][c]=perm(s[b][c],dilate);
        }
        counts.push_back(cnt);starts.push_back(ini);
        // Intersect over moves of the two unanchored cops independently.
        for(int b=0;b<60;++b)for(int c=0;c<60;++c){
            U z=F;for(U x=N[c];x&&z;x&=x-1)z&=q[b][bt(x)];p[b][c]=z;
        }
        for(int b=0;b<60;++b)for(int c=0;c<60;++c){
            U z=F;for(U x=N[b];x&&z;x&=x-1)z&=p[bt(x)][c];h[b][c]=z;
        }
        bool change=false;
        for(int b=0;b<60;++b)for(int c=0;c<60;++c){
            U z=s[b][c];
            for(U x=N[0];x&&z;x&=x-1){
                int a=bt(x);
                z&=perm(h[mult[invs[a]][b]][mult[invs[a]][c]],shift[a]);
            }
            change|=(z!=s[b][c]);s[b][c]=z;
        }
        if(!change){
            if(all){
                printf("C %llu",(unsigned long long)full);
                for(unsigned j=0;j<counts.size();++j)printf(" %d:%d",counts[j],starts[j]);
                printf("\n");fflush(stdout);
            }
            return all;
        }
        ++rounds;
    }
}
U img(U x,const int a[37]){
    U z=0;for(;x;x&=x-1)z|=1ULL<<a[bt(x)];return z;
}
void scan(unsigned iv){
    std::fill(live,live+NW,~0ULL);std::fill(base,base+60,0);
    for(U x=iv;x;x&=x-1)for(int v=0;v<60;++v)base[v]|=row[bt(x)][v];
    for(U g:gen)if(!(g&iv))cut(0,g>>15);
    std::vector<U> cs;
    for(auto [e,d]:seeds)if(!(e&IV&~U(iv))&&!(d&iv))cs.push_back((e>>15)|((d>>15)<<22));
    std::sort(cs.begin(),cs.end());cs.erase(std::unique(cs.begin(),cs.end()),cs.end());
    if(!cs.empty() && cs[0]==0)std::fill(live,live+NW,0);
    else for(U c:cs)cut(c&L,c>>22);
    unsigned after=0,doms=0,paths=0,goods=0,games=0,wins=0,maxround=0;
    for(U x:live)after+=pc(x);
    std::vector<int> stabilizer;
    for(int a=0;a<120;++a)if(img(iv,aut[a])==iv)stabilizer.push_back(a);
    for(int j=0;j<NW;++j)while(live[j]){
        int lo=bt(live[j]);unsigned m=(unsigned(j)<<6)|lo;U full=(U(m)<<15)|iv;
        fill(m);int dom=-1;
        for(int k=0;k<577;++k)if((N[0]|N[tri[k][1]]|N[tri[k][2]])==F){dom=k;break;}
        if(dom>=0){++doms;domcut(dom,iv,j);}
        else if(dfs<false>(1,F^1,0,0,0,nullptr)){
            U e=0,d=0;
            for(int a=0;a<6;++a)for(int b=a+1;b<6;++b)(b==a+1?e:d)|=dif[path[a]][path[b]];
            assert((e&full)==e && !(d&full));++paths;cut(e>>15,d>>15);
        }else{
            ++goods;bool least=true;
            for(int a:stabilizer)if(img(full,aut[a])<full){least=false;break;}
            if(least){
                ++games;int rounds;wins+=game(full,rounds);maxround=std::max(maxround,unsigned(rounds));
                printf("G %llu %d %d\n",(unsigned long long)full,pc(A[0]),rounds);
            }
            live[j]&=live[j]-1;
        }
        assert(!(live[j]&(1ULL<<lo)));
    }
    printf("F %u %u %u %u %u %u %u %u\n",iv,after,doms,paths,goods,games,wins,maxround);
    fflush(stdout);
}
int main(){
    for(int a=0;a<64;++a)for(int i=0;i<64;++i){
        if((i&a)==a)on[a]|=1ULL<<i;if(!(i&a))off[a]|=1ULL<<i;
    }
    for(int k=0;k<3;++k)for(int m=1;m<(1<<std::min(8,22-8*k));++m)
        for(int v=0;v<60;++v)tab[k][m][v]=tab[k][m&(m-1)][v]|row[15+8*k+bt(m)][v];
    for(int a=0;a<60;++a)for(int k=0;k<8;++k)for(int x=1;x<256;++x){
        int i=8*k+bt(x);shift[a][k][x]=shift[a][k][x&(x-1)]|(i<60?1ULL<<mult[a][i]:0ULL);
    }
    for(int i=0;i<37;++i)for(int j=0;j<i;++j){
        U m=(1ULL<<i)|(1ULL<<j);seedmask(m);
        for(int k=0;k<j;++k)seedmask(m|(1ULL<<k));
    }
    printf("S %zu\n",seeds.size());fflush(stdout);
    unsigned iv;while(scanf("%u",&iv)==1)scan(iv);
}
'''
compiler=shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
print("compiler",compiler,"setup seconds",round(time.monotonic()-start,2),flush=True)
if compiler:
    with tempfile.TemporaryDirectory(prefix="cay60_") as folder:
        w=Path(folder)
        (w/"data.h").write_text("\n".join(f"const {t} {n}={init(x)};" for t,n,x in [
            ("U","row[37][60]",rows),("U","dif[60][60]",diff),("int","tri[577][3]",tri),
            ("U","wit[577][57]",wit),("U","gen[21]",gen),("int","mult[60][60]",M),
            ("int","invs[60]",I),("int","aut[120][37]",aut)]))
        (w/"main.cpp").write_text(src)
        comp=subprocess.run([compiler,"-O3","-std=c++17","main.cpp","-o","scan"],cwd=w,
                            capture_output=True,text=True)
        if comp.returncode: print(comp.stderr[:3000])
        else:
            try:
                p=subprocess.run([str(w/"scan")],cwd=w,input="".join(f"{m}\n" for m,o in reps),
                       text=True,capture_output=True,timeout=max(1,275-(time.monotonic()-start)))
                out=p.stdout
                print("process",p.returncode,p.stderr[:1000])
            except subprocess.TimeoutExpired as e:
                out=(e.stdout or b"").decode()
                print("time budget reached")
            lines=out.splitlines()
            fs=[list(map(int,l.split()[1:])) for l in lines if l.startswith("F ")]
            gs=[list(map(int,l.split()[1:])) for l in lines if l.startswith("G ")]
            print("seed/candidate records",[l for l in lines if l.startswith(("S ","C "))])
            print("completed fibers",len(fs),"of",len(reps),"last",fs[-1:] or None)
            assert all(f[0]==r[0] for f,r in zip(fs,reps))
            print("represented labeled connection sets",sum(o<<22 for m,o in reps[:len(fs)]))
            print("weighted connected P6-free no-dom-triple survivors",sum(f[4]*o for f,(m,o) in zip(fs,reps)))
            print("completed-fiber games, robber wins",sum(f[5] for f in fs),sum(f[6] for f in fs))
            print("games by (degree,strict fixed point iterations)",sorted(Counter((d,k) for m,d,k in gs).items()))
            print("first representative masks",[(hex(m),d,k) for m,d,k in gs[:15]])
            print("elapsed",round(time.monotonic()-start,2))
```
